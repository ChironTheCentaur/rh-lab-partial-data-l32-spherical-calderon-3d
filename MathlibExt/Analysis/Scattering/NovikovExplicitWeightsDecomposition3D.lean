/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D
public import MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D

/-!
# What η-free far-field weights give for the CGO datum, and what they leave (3D)

`NovikovFarFieldDiagonal3D.exists_contrastDependent_farFieldSums_tendsto_fourier_3D` and
`NovikovHerglotzDensity3D.exists_contrastDependent_farFieldSum_approx_cgoTransform_3D` quantify
their directions and weights **after** the contrast `η`. This file makes two points precise.

1. **The contrast-dependent form carries no more than uniqueness**
   (`exists_exact_farFieldSum_of_uniqueness`). For every passive bounded `η` and every `ξ` there is
   one pair of unit directions and one constant weight whose far-field sum equals
   `𝓕(1_X η)(ξ/2π)` **exactly**: if some far field is nonzero, divide by it; if all vanish, the
   contrast-dependent limit theorem itself forces the target to be `0`. So a statement of the form
   "for each `η` there are weights with far-field sums tending to `𝓕(1_X η)`" is not a
   reconstruction formula.

2. **η-free weights, and the exact gap they leave** (`explicitCGOFarFieldSum`,
   `tendsto_explicitCGOFarFieldSum_cgoTransform`,
   `physical_diffraction_tomography_explicitWeights_3D`).
   `explicitCGOFarFieldSum k ζ' ζ N A` is a function of the measured far-field pattern
   `A : ℝ³ → ℝ³ → ℂ` and of `(k, ζ', ζ, N)` only: the Jacobi–Anger directions and weights of
   `CGOPlaneWaveQuadrature3D`, with no contrast anywhere in its type. Applied to the far fields of
   a passive `η`, at `ζ' = -ζ₁(ξ, k, s)`, `ζ = ζ₂(ξ, k, s)`,
   `4π · explicitCGOFarFieldSum → t_η(ξ, k, s) - novikovCorrection` as `N → ∞`,
   where `novikovCorrection = k² ∫_X e^{-iζ₁·x} η U₀(V_s - e^{iζ₂·x})` and
   `V_s - e^{iζ₂·x} = Q_ζ(η U₀ V_s)` a.e. on `X` (`sub_cgoPlaneWaveL2_ae_novikovQ`).

## Scope

The explicit sums recover `t_η` **up to the Novikov correction term**, which is built from `η`
(through `V_s`). Nothing here shows that the correction is small or tends to `0` as `s → ∞`, and
nothing here is a reconstruction of `η` from measured far fields. Expressing the correction through
the data (Novikov's equation in the complex-direction far fields, "Tier B") is the open step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D

open MeasureTheory Filter Topology Metric Set Finset
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D

variable {X : Set R3}

/-! ### Section 1: the contrast-dependent form is uniqueness only -/

section Uniqueness

/-- The far field of the zero contrast vanishes. -/
theorem farFieldData_zero (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) :
    farFieldData k hX hR hXsub (0 : LInfR3 X) ω θ = 0 := by
  unfold farFieldData farFieldAmplitude3D
  have h0 : ((lInfToSupportedL2 hX hR hXsub (0 : LInfR3 X) : SupportedL2 X hX) : L2R 3) = 0 := by
    rw [map_zero]
    rfl
  have hint : (∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      (((lInfToSupportedL2 hX hR hXsub (0 : LInfR3 X) : SupportedL2 X hX) : L2R 3) y *
        totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub (0 : LInfR3 X)) θ y)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hz := Lp.coeFn_zero ℂ 2 (volume : Measure R3)
    rw [← h0] at hz
    filter_upwards [ae_restrict_of_ae hz] with y hy
    rw [hy]
    simp
  rw [hint, mul_zero]

/-- **The contrast-dependent far-field form is exact with one term.** For every passive bounded
`η` and every `ξ` there are unit directions and weights, **chosen knowing `η`** and independent of
`s`, whose far-field sum equals `𝓕(1_X η)(ξ/2π)` exactly. If some plane-wave far field of `η` is
nonzero, one term suffices; if all vanish, the contrast-dependent limit theorem forces the target to
be `0`. So the statement of
`NovikovFarFieldDiagonal3D.exists_contrastDependent_farFieldSums_tendsto_fourier_3D` carries no
reconstruction content beyond uniqueness. -/
theorem exists_exact_farFieldSum_of_uniqueness {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (η : LInfR3 X) (hp : IsPassive η) (ξ : R3) :
    ∃ (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ),
      farFieldSum k hX hR hXsub η T S d g =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) := by
  set F := FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) with hF
  by_cases hall : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → farFieldData k hX hR hXsub η ω θ = 0
  · -- all far fields vanish: every far-field sum is `0`, so the limit theorem gives `F = 0`
    obtain ⟨T, S, d, g, -, hlim⟩ :=
      exists_contrastDependent_farFieldSums_tendsto_fourier_3D hk hX hR hXsub hL hRL η hp ξ
    have hzero : ∀ s : ℝ, farFieldSum k hX hR hXsub η (T s) (S s) (d s) (g s) = 0 := by
      intro s
      unfold farFieldSum
      have hsum : ∑ i ∈ T s, ∑ j ∈ S s, d s i * g s j *
          farFieldData k hX hR hXsub η (-(i : R3)) (j : R3) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hi : ‖-(i : R3)‖ = 1 := by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp i.2
        have hj : ‖(j : R3)‖ = 1 := mem_sphere_zero_iff_norm.mp j.2
        rw [hall _ _ hi hj, mul_zero]
      rw [hsum, mul_zero]
    have hlim0 : Tendsto (fun s : ℝ => farFieldSum k hX hR hXsub η (T s) (S s) (d s) (g s))
        atTop (𝓝 0) := by
      simp only [hzero]
      exact tendsto_const_nhds
    have hF0 : F = 0 := tendsto_nhds_unique hlim hlim0
    refine ⟨∅, ∅, 0, 0, ?_⟩
    rw [hF0]
    simp [farFieldSum]
  · push Not at hall
    obtain ⟨ω, θ, hω, hθ, hA⟩ := hall
    have hk2 : ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (by positivity) (pow_pos hk 2)).ne'
    let i₀ : sphere (0 : R3) 1 := ⟨-ω, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact hω⟩
    let j₀ : sphere (0 : R3) 1 := ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩
    refine ⟨{i₀}, {j₀}, fun _ => F / (((4 * Real.pi / k ^ 2 : ℝ) : ℂ) *
      farFieldData k hX hR hXsub η ω θ), fun _ => 1, ?_⟩
    unfold farFieldSum
    simp only [Finset.sum_singleton, mul_one]
    have hii : -((i₀ : R3)) = ω := neg_neg ω
    rw [hii]
    field_simp
    rfl

end Uniqueness

/-! ### Section 2: η-free (explicit) weights and the exact Novikov gap -/

section Explicit

/-- **The η-free far-field formula.** For measured far-field data `A : ℝ³ → ℝ³ → ℂ`
(`A ω θ` = far field in direction `ω` of the plane wave in direction `θ`), the double sum
`∑_{i,j ≤ 2N} g'_i g_j A(-θ'_i; θ_j)` with the explicit Jacobi–Anger directions `θ_j = quadDir ζ`,
`θ'_i = quadDir ζ'` and weights `g_j = quadWeight … (cgoTau ζ k)`,
`g'_i = quadWeight … (cgoTau ζ' k)`.
It depends only on `(k, ζ', ζ, N)` and the data: no contrast appears in its type. -/
def explicitCGOFarFieldSum (k : ℝ) (ζ' ζ : ComplexVec3) (N : ℕ) (A : R3 → R3 → ℂ) : ℂ :=
  ∑ i ∈ range (2 * N + 1), ∑ j ∈ range (2 * N + 1),
    quadWeight (2 * N + 1) N (cgoTau ζ' k) i * quadWeight (2 * N + 1) N (cgoTau ζ k) j *
      A (-quadDir ζ' (2 * N + 1) i) (quadDir ζ (2 * N + 1) j)

/-- **The Novikov correction term** `k² ∫_X e^{-iζ₁·x} η U₀(V - e^{iζ₂·x})`: the part of the CGO
datum `t_η(ξ, k, s)` that the η-free plane-wave sums do not see. It is built from `η` through the
Novikov solution `V`. -/
def novikovCorrection (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ξ : R3) (s : ℝ) (V : L2X X) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
    (η x * physTotal k hX hR hXsub η (V - cgoPlaneWaveL2 (cgoVec2 ξ k s) hX hXsub) x)

theorem cgoVec1Neg_im_ne_zero (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    (cgoVec1Neg ξ k s).im ≠ 0 := by
  intro h
  have h' : cgoBeta ξ s • cgoFrame ξ 2 = 0 := by
    have : -(cgoBeta ξ s • cgoFrame ξ 2) = 0 := h
    exact neg_eq_zero.mp this
  rcases smul_eq_zero.mp h' with hb | he
  · exact (cgoBeta_pos ξ hs).ne' hb
  · have hn : ‖cgoFrame ξ 2‖ = 1 := (cgoFrame ξ).orthonormal.1 2
    rw [he, norm_zero] at hn
    exact zero_ne_one hn

theorem cgoVec2_im_ne_zero (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    (cgoVec2 ξ k s).im ≠ 0 := by
  intro h
  have h' : cgoBeta ξ s • cgoFrame ξ 2 = 0 := h
  rcases smul_eq_zero.mp h' with hb | he
  · exact (cgoBeta_pos ξ hs).ne' hb
  · have hn : ‖cgoFrame ξ 2‖ = 1 := (cgoFrame ξ).orthonormal.1 2
    rw [he, norm_zero] at hn
    exact zero_ne_one hn

/-- The gap `V - e^{iζ·x}` left by the plane-wave part is the Novikov term `Q_ζ(η U₀ V)`. -/
theorem sub_cgoPlaneWaveL2_ae_novikovQ {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (V : L2X X) (hV : NovikovEq k hX hR hXsub η ζ b hadm hL V) :
    ((V - cgoPlaneWaveL2 ζ hX hXsub : L2X X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      novikovQ k X η ζ b hadm hL (physTotal k hX hR hXsub η V) := by
  filter_upwards [Lp.coeFn_sub V (cgoPlaneWaveL2 ζ hX hXsub), hV,
    cgoPlaneWaveL2_ae ζ hX hXsub] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]
  ring

/-- **Exact decomposition of the CGO datum.** `t_η = k² ⟨e^{-iζ₁·}, η U₀ e^{iζ₂·}⟩ + correction`. -/
theorem cgoScatteringTransform_eq_planeWavePart_add_correction {k : ℝ} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
      V) :
    cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((k ^ 2 : ℝ) : ℂ) * (∫ y in X, cgoPlaneWaveL2 (cgoVec1Neg ξ k s) hX hXsub y *
          (η y * physTotal k hX hR hXsub η (cgoPlaneWaveL2 (cgoVec2 ξ k s) hX hXsub) y)) +
        novikovCorrection k hX hR hXsub η ξ s V := by
  set w := cgoPlaneWaveL2 (cgoVec1Neg ξ k s) hX hXsub
  set e := cgoPlaneWaveL2 (cgoVec2 ξ k s) hX hXsub
  have hswap : ∀ W : L2X X, (∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
      (η x * physTotal k hX hR hXsub η W x)) =
        ∫ y in X, w y * (η y * physTotal k hX hR hXsub η W y) := by
    intro W
    refine integral_congr_ae ?_
    filter_upwards [cgoPlaneWaveL2_ae (cgoVec1Neg ξ k s) hX hXsub] with x hx
    rw [hx]
  rw [cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ hs hL hRL hsbig V hV,
    novikovCorrection, hswap, hswap, ← mul_add,
    integral_pairing_eq_pairCLM k hX hR hXsub η hunit, integral_pairing_eq_pairCLM k hX hR hXsub η
      hunit, integral_pairing_eq_pairCLM k hX hR hXsub η hunit, ← map_add, ← map_add,
    add_sub_cancel]

/-- **η-free far-field sums converge to the CGO datum minus the Novikov correction.** For
`η ∈ L^∞(X)` with `1 - G₀ η` invertible, `k > 0`, `s` above the Novikov threshold and `V` the
Novikov solution, the explicit sums of the measured far fields satisfy
`4π · explicitCGOFarFieldSum k (-ζ₁) ζ₂ N A_η → t_η(ξ, k, s) - novikovCorrection` as `N → ∞`. -/
theorem tendsto_explicitCGOFarFieldSum_cgoTransform {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
      V) :
    Tendsto (fun N : ℕ => (4 * Real.pi : ℂ) * explicitCGOFarFieldSum k (cgoVec1Neg ξ k s)
        (cgoVec2 ξ k s) N (farFieldData k hX hR hXsub η)) atTop
      (𝓝 (cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        novikovCorrection k hX hR hXsub η ξ s V)) := by
  have hlim := (tendsto_explicitFarFieldSum hk hX hR hXsub η hunit (cdot_cgoVec2_self ξ k s)
    (cgoVec2_im_ne_zero ξ k hs) (cdot_cgoVec1Neg_self ξ k s)
    (cgoVec1Neg_im_ne_zero ξ k hs)).const_mul (4 * Real.pi : ℂ)
  rw [cgoScatteringTransform_eq_planeWavePart_add_correction hX hR hXsub η hunit ξ hs hL hRL
    hsbig V hV, add_sub_cancel_right]
  have hc : (4 * Real.pi : ℂ) * (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) = ((k ^ 2 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [← mul_assoc, hc] at hlim
  exact hlim

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D WITH η-FREE WEIGHTS, UP TO THE NOVIKOV TERM.** Passive
bounded `η ∈ L^∞(X)`, `k > 0`, box `L > 2R`, frequency `ξ`, and `V s` the Novikov solutions. The
weights and directions of `explicitCGOFarFieldSum` are fixed before `η` (they are functions of
`(k, ξ, s, N)` only). For every `s` above the threshold:

1. `4π · explicitCGOFarFieldSum k (-ζ₁(s)) ζ₂(s) N A_η → t_η(ξ, k, s) - novikovCorrection(s)`
   as `N → ∞` (the η-free part);
2. `novikovCorrection(s) = k² ∫_X e^{-iζ₁·x} η U₀(Q_ζ(η U₀ V_s))`, the remainder being
   `V_s - e^{iζ₂·x} = Q_ζ(η U₀ V_s)` a.e. on `X` (the η-dependent part);
3. `‖(k²)⁻¹ t_η(ξ, k, s) - 𝓕(1_X η)(ξ/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)`.

So `𝓕(1_X η)(ξ/2π) = lim_s (k²)⁻¹ (lim_N 4π · explicit far-field sum + novikovCorrection(s))`.
This is **not** a reconstruction from data: the correction is built from `η`, and nothing here
bounds it. Making it data-only is Novikov's Tier B. -/
theorem physical_diffraction_tomography_explicitWeights_3D {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (η : LInfR3 X) (hp : IsPassive η) (ξ : R3) (V : ℝ → L2X X)
    (hV : ∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
        (V s)) :
    ∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      Tendsto (fun N : ℕ => (4 * Real.pi : ℂ) * explicitCGOFarFieldSum k (cgoVec1Neg ξ k s)
          (cgoVec2 ξ k s) N (farFieldData k hX hR hXsub η)) atTop
        (𝓝 (cgoScatteringTransform hX hR hXsub k η ξ s hRL -
          novikovCorrection k hX hR hXsub η ξ s (V s))) ∧
      (((V s - cgoPlaneWaveL2 (cgoVec2 ξ k s) hX hXsub : L2X X) : R3 → ℂ)
        =ᵐ[(volume : Measure R3).restrict X]
          novikovQ k X η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
            (physTotal k hX hR hXsub η (V s))) ∧
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  intro s hs hsb
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine ⟨tendsto_explicitCGOFarFieldSum_cgoTransform hk hX hR hXsub η hunit ξ hs hL hRL hsb
      (V s) (hV s hs hsb),
    sub_cgoPlaneWaveL2_ae_novikovQ hX hR hXsub η (admissible_cgoVec2 ξ k hs) hL (V s)
      (hV s hs hsb), ?_⟩
  exact ((physical_diffraction_tomography_3D hk hX hR hXsub hRL).2.2.2.1 η ξ).2 s hs hsb

end Explicit

end MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
