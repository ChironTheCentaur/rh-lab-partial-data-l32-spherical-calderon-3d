/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.Unitary

/-!
# Exact Nonlinear 3D Generalized Optical Relation, Far-Field Operator Normality,
Herglotz Energy Conservation & Unitarity of the 3D Scattering Matrix (`Step 50`)

Track A Central Spine **Step 50**: upgrades Step 48's diagonal optical theorem and reciprocity
(`OpticalTheoremAndReciprocity3DND`) to the full **operator-theoretic scattering theory on
`L²(S²)`** for arbitrary non-resonant 3D contrasts `η` (**ZERO Born smallness!**):

## Main Results

1. **Exact Polarized Damped Plancherel Identity (`Section 1`):**
   - `dampedHelmholtz_polarized_dissipation_identity`: for EVERY `k > 0, γ > 0`, ANY TWO incident
     directions `θ₁, θ₂ : R3`, bounded measurable `X ⊆ closedBall 0 R`, EVERY `η`, and
     Lippmann–Schwinger solutions `u₁, u₂`:
     $$A_\infty(\theta_2; \theta_1) - \overline{A_\infty(\theta_1; \theta_2)}
       = \frac{i k^2}{2\pi} \int_X (\operatorname{Im} \eta(y))\,\overline{u_2(y)}\,u_1(y)\,dy
         + \frac{i k^4}{2\pi} \int_{\mathbb{R}^3} L_{k,\gamma}(\|\xi\|)\,
           \overline{\widehat{f_2}(\xi)}\,\widehat{f_1}(\xi)\,d\xi.$$

2. **Polarized Lorentzian Ewald Limit & Exact Nonlinear 3D Generalized Optical Relation
   (`Section 2`):**
   - `tendsto_lorentzian_fourier_polarized_of_tendsto_L1`: polarizes Step 48's `L¹`-stable
     Lorentzian Ewald-sphere limit across `f₁ ± f₂` and `f₁ ± i f₂`.
   - **`generalized_optical_relation_3D`** & **`generalized_optical_relation_lossless_3D`**:
     passing `γ → 0⁺` via Step 43's Limiting Absorption Principle, proves for EVERY `k > 0`,
     `θ₁, θ₂ : R3`, and EVERY arbitrarily strong non-resonant complex contrast `η`
     (**ZERO Born smallness!**):
     $$A_\infty(\theta_2; \theta_1) - \overline{A_\infty(\theta_1; \theta_2)}
       = \frac{i k^2}{2\pi} \int_X (\operatorname{Im} \eta(y))\,\overline{u_2(y)}\,u_1(y)\,dy
         + \frac{i k}{2\pi} \int_{S^2} \overline{A_\infty(\omega; \theta_2)}\,
           A_\infty(\omega; \theta_1)\,d\sigma(\omega).$$

3. **Far-Field Operator `F`, Nonlinear 3D Scattering Matrix `S`, & Herglotz Energy Identity
   (`Section 3`):**
   - Proves directional Lipschitz continuity of `θ ↦ incidentPlaneWave k θ X`, `θ ↦ u_θ`, and
     joint continuity + explicit uniform bound of `(θ, ω) ↦ A_∞(ω; θ)`.
   - Constructs the bounded **Far-Field Operator** `farFieldOp3D : L2S2 →L[ℂ] L2S2`,
     **Nonlinear 3D Scattering Matrix** `scatteringMatrix3D := 1 + (i k / (2 π)) • F`, and
     Banach-valued **Nonlinear Herglotz Wavefield** `herglotzWavefield3D : L2S2 →L[ℂ] LInfR3 X`
     solving the Lippmann–Schwinger equation with incident Herglotz wavefield `v_g`.
   - **`scatteringMatrix3D_herglotz_energy_identity`** & **`scatteringMatrix3D_norm_sq_eq`**:
     $$\langle S g, S h \rangle = \langle g, h \rangle
       - \frac{k^3}{4\pi^2} \int_X (\operatorname{Im} \eta(y))\,\overline{H_g(y)}\,H_h(y)\,dy,$$
     $$\|S g\|^2 = \|g\|^2
       - \frac{k^3}{4\pi^2} \int_X (\operatorname{Im} \eta(y))\,|H_g(y)|^2\,dy.$$

4. **Antipodal Time-Reversal Symmetry, Passive Contractivity, Full Two-Sided Lossless Unitarity,
   Far-Field Operator Normality, & Exact Spectral Circle Theorem (`Section 4`):**
   - `measurePreserving_antipodalS2` & `reciprocityInvolutionS2` (`(K g)(ω) = conj(g(-ω))`).
   - **`farFieldOp3D_adjoint_eq_reciprocity`** (`F† h = K (F (K h))`) &
     **`scatteringMatrix3D_adjoint_eq_reciprocity`** (`S† h = K (S (K h))`) via Step 48's exact
     nonlinear reciprocity `A_∞(ω; θ) = A_∞(-θ; -ω)` (**ZERO Fredholm alternative needed!**).
   - **`scatteringMatrix3D_contractive_of_passive`**: for EVERY passive medium (`0 ≤ Im η` a.e.),
     `‖S g‖ ≤ ‖g‖`, `‖S‖ ≤ 1`, `‖S† h‖ ≤ ‖h‖`, and `‖S†‖ ≤ 1`.
   - **`scatteringMatrix3D_mem_unitary_of_lossless`**: for EVERY lossless non-resonant 3D contrast
     (`Im η = 0` a.e., **ZERO Born smallness!**), proves BOTH `star S * S = 1` AND
     `S * star S = 1`, hence **`S ∈ unitary (L2S2 →L[ℂ] L2S2)`**!
   - **`farFieldOp3D_isStarNormal_of_lossless`**: proves exact normality **`IsStarNormal F`**
     (`star F * F = F * star F`)!
   - **`scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless`**: proves that every
     eigenvalue `λ` of `S` satisfies `‖λ‖ = 1` and every eigenvalue `μ` of `F` lies on the exact
     optical circle `‖μ - (2 π / k) * I‖ = 2 π / k` (with `0 ≤ μ.im`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

open scoped RealInnerProductSpace FourierTransform ComplexConjugate ENNReal NNReal Topology
  Pointwise
open MeasureTheory Filter Metric Set ContinuousLinearMap
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

noncomputable section

/-!
## Section 1: Exact Polarized Damped Plancherel Identity (`∀ k > 0, γ > 0`, ZERO Born Smallness!)
-/

section PolarizedDampedPlancherel

private theorem conj_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    starRingEnd ℂ (∫ a, f a ∂μ) = ∫ a, starRingEnd ℂ (f a) ∂μ :=
  (ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hf).symm

private theorem integrable_scatteredSourceFun_zero' {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (scatteredSourceFun 0 0 η u) volume ∧
      MemLp (scatteredSourceFun 0 0 η u) 2 volume := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  have heq : scatteredSourceFun 0 0 η u = X.indicator (fun y => (η : L2R 3) y * u y) := by
    ext y; unfold scatteredSourceFun planeWaveFun
    by_cases hy : y ∈ X <;> simp [hy]
  refine ⟨?_, ?_⟩
  · rw [heq, integrable_indicator_iff hX]; exact hρ
  · exact (Lp.memLp (scatteredSourceOp 0 0 hX η u)).ae_eq (scatteredSourceOp_coeFn 0 0 hX η u)

private theorem ae_norm_le_LInfR3' {X : Set R3} (v : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := μX)
  filter_upwards [h] with y hy
  have hfin : eLpNormEssSup (v : R3 → ℂ) μX ≠ ⊤ := by
    have hm := (Lp.memLp v).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
  have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) μX).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  rw [heq]
  have h2 := ENNReal.toReal_mono hfin hy
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

private theorem dampedHelmholtz_polarized_plancherel {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {f₁ f₂ g₁_raw g₂_raw : R3 → ℂ} (hf1_1 : Integrable f₁ volume) (hf2_1 : MemLp f₁ 2 volume)
    (hf1_2 : Integrable f₂ volume) (hf2_2 : MemLp f₂ 2 volume)
    (hg2_1 : MemLp g₁_raw 2 volume) (hg2_2 : MemLp g₂_raw 2 volume)
    (hg1L2_eq : hg2_1.toLp g₁_raw = dampedHelmholtzFourierOp3D hk hγ (hf2_1.toLp f₁))
    (hg2L2_eq : hg2_2.toLp g₂_raw = dampedHelmholtzFourierOp3D hk hγ (hf2_2.toLp f₂)) :
    Integrable (fun ξ : R3 =>
        ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) volume ∧
      inner ℂ (hf2_2.toLp f₂) (hg2_1.toLp g₁_raw) -
          inner ℂ (hg2_2.toLp g₂_raw) (hf2_1.toLp f₁) =
        (2 * Complex.I) * ∫ ξ : R3,
          ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ := by
  let f1L2 : L2R 3 := hf2_1.toLp f₁
  let f2L2 : L2R 3 := hf2_2.toLp f₂
  let g1L2 : L2R 3 := hg2_1.toLp g₁_raw
  let g2L2 : L2R 3 := hg2_2.toLp g₂_raw
  have h1_eq : inner ℂ f2L2 g1L2 =
      ∫ ξ : R3, inner ℂ ((𝓕 f2L2 : L2R 3) ξ) ((𝓕 g1L2 : L2R 3) ξ) := by
    rw [← Lp.inner_fourier_eq f2L2 g1L2, L2.inner_def]
  have h2_eq : inner ℂ g2L2 f1L2 =
      ∫ ξ : R3, inner ℂ ((𝓕 g2L2 : L2R 3) ξ) ((𝓕 f1L2 : L2R 3) ξ) := by
    rw [← Lp.inner_fourier_eq g2L2 f1L2, L2.inner_def]
  have hint1 : Integrable (fun ξ : R3 => inner ℂ ((𝓕 f2L2 : L2R 3) ξ) ((𝓕 g1L2 : L2R 3) ξ))
      volume := L2.integrable_inner _ _
  have hint2 : Integrable (fun ξ : R3 => inner ℂ ((𝓕 g2L2 : L2R 3) ξ) ((𝓕 f1L2 : L2R 3) ξ))
      volume := L2.integrable_inner _ _
  have hM1 := mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
    (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
    (by positivity : 0 ≤ (2 * k * γ)⁻¹)
    (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 f1L2)
  have hM2 := mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
    (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
    (by positivity : 0 ≤ (2 * k * γ)⁻¹)
    (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 f2L2)
  have hae_sub :
      (fun ξ : R3 => inner ℂ ((𝓕 f2L2 : L2R 3) ξ) ((𝓕 g1L2 : L2R 3) ξ) -
          inner ℂ ((𝓕 g2L2 : L2R 3) ξ) ((𝓕 f1L2 : L2R 3) ξ)) =ᵐ[volume]
        fun ξ : R3 => (2 * Complex.I) *
          (((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) := by
    filter_upwards [(fourier_ae_eq_L2_Rd hf1_1 hf2_1).symm,
      (fourier_ae_eq_L2_Rd hf1_2 hf2_2).symm, hM1, hM2] with ξ hFf1 hFf2 hM1ξ hM2ξ
    dsimp only [f1L2, f2L2] at hM1ξ hM2ξ ⊢
    have hFg1 : (𝓕 g1L2 : L2R 3) ξ = dampedHelmholtzSymbol k γ ξ * 𝓕 f₁ ξ := by
      dsimp only [g1L2]
      rw [hg1L2_eq, fourier_dampedHelmholtzFourierOp3D hk hγ (hf2_1.toLp f₁), hM1ξ, hFf1]
    have hFg2 : (𝓕 g2L2 : L2R 3) ξ = dampedHelmholtzSymbol k γ ξ * 𝓕 f₂ ξ := by
      dsimp only [g2L2]
      rw [hg2L2_eq, fourier_dampedHelmholtzFourierOp3D hk hγ (hf2_2.toLp f₂), hM2ξ, hFf2]
    rw [hFg1, hFg2, hFf1, hFf2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hsym_sub : dampedHelmholtzSymbol k γ ξ - starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) =
        (2 * Complex.I) * ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) := by
      rw [Complex.sub_conj, dampedHelmholtzSymbol_im_eq_lorentzian hk hγ ξ]; push_cast; ring
    calc (dampedHelmholtzSymbol k γ ξ * 𝓕 f₁ ξ) * starRingEnd ℂ (𝓕 f₂ ξ) -
            𝓕 f₁ ξ * (starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) * starRingEnd ℂ (𝓕 f₂ ξ))
        = (dampedHelmholtzSymbol k γ ξ - starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ)) *
            (starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) := by ring
      _ = (2 * Complex.I) * (((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
            starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) := by rw [hsym_sub]; ring
  have hint_2I : Integrable (fun ξ : R3 => (2 * Complex.I) *
      (((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ)) volume :=
    (hint1.sub hint2).congr hae_sub
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hint_main : Integrable (fun ξ : R3 =>
      ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) volume := by
    have h := hint_2I.const_mul (2 * Complex.I : ℂ)⁻¹
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ h2I_ne, one_mul]
  refine ⟨hint_main, ?_⟩
  rw [h1_eq, h2_eq, ← integral_sub hint1 hint2, integral_congr_ae hae_sub, integral_const_mul]

private theorem farFieldAmplitude3D_split_of_dampedLS {k γ : ℝ} (θ_b : R3)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u_a u_b : LInfR3 X) (g_b_raw : R3 → ℂ) (g_bL2 f_aL2 : L2R 3)
    (hu_b : u_b - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u_b = incidentPlaneWave k θ_b X)
    (hg_b_eq : ∀ x : R3, ((k ^ 2 : ℝ) : ℂ) * g_b_raw x = dampedAbsorptionVolumeRaw k γ k η u_b x)
    (hinner_ba : inner ℂ g_bL2 f_aL2 =
      ∫ y in X, starRingEnd ℂ (g_b_raw y) * ((η : L2R 3) y * u_a y)) :
    Integrable (fun y : R3 => starRingEnd ℂ (u_b y) * ((η : L2R 3) y * u_a y))
        ((volume : Measure R3).restrict X) ∧
      farFieldAmplitude3D k η u_a θ_b =
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          ((∫ y in X, starRingEnd ℂ (u_b y) * ((η : L2R 3) y * u_a y)) -
            ((k ^ 2 : ℝ) : ℂ) * inner ℂ g_bL2 f_aL2) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρa_int : Integrable (fun y : R3 => (η : L2R 3) y * u_a y) μX :=
    (integrable_eta_mul_u_X hXfin η u_a).1
  have hint_u : Integrable (fun y : R3 => starRingEnd ℂ (u_b y) * ((η : L2R 3) y * u_a y)) μX :=
    (hρa_int.norm.const_mul ‖u_b‖).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u_b)).mul
        hρa_int.aestronglyMeasurable)
      (by
        filter_upwards [ae_norm_le_LInfR3' u_b] with y hy
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hint_g : Integrable (fun y : R3 =>
      starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u_b y) * ((η : L2R 3) y * u_a y)) μX := by
    refine (hρa_int.norm.const_mul (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u_b‖)).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ k η u_b)).mul
        hρa_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (dampedAbsorptionVolumeRaw_norm_le k γ k hR hXsub η u_b hy) (norm_nonneg _)
  refine ⟨hint_u, ?_⟩
  unfold farFieldAmplitude3D
  congr 1
  have hterm2 : ((k ^ 2 : ℝ) : ℂ) * inner ℂ g_bL2 f_aL2 =
      ∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u_b y) *
        ((η : L2R 3) y * u_a y) := by
    rw [hinner_ba, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← hg_b_eq y, map_mul, Complex.conj_ofReal]; ring
  rw [hterm2, ← integral_sub hint_u hint_g]
  refine integral_congr_ae ?_
  have hsub := Lp.coeFn_sub u_b (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u_b)
  rw [hu_b] at hsub
  filter_upwards [incidentPlaneWave_coeFn k θ_b X, hsub,
    dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ k η u_b] with y hpw hls hraw
  have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ_b⟫ : ℂ))) =
      starRingEnd ℂ (planeWaveFun k θ_b y) := by
    unfold planeWaveFun
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hexp, ← hpw, hls, Pi.sub_apply, hraw, map_sub]; ring

/-- **EXACT POLARIZED DAMPED PLANCHEREL IDENTITY (`∀ k > 0, γ > 0, θ₁, θ₂ : R3`,
ZERO Born Smallness, Arbitrary Complex Contrast `η`!):**
for EVERY `k > 0, γ > 0`, ANY TWO incident directions `θ₁, θ₂ : R3`, bounded measurable
`X ⊆ closedBall 0 R`, EVERY `η : SupportedL2 X hX`, and Lippmann–Schwinger solutions
`u₁ - G_{k,γ,k} η u₁ = e^{i k ⟨·, θ₁⟩}` and `u₂ - G_{k,γ,k} η u₂ = e^{i k ⟨·, θ₂⟩}`:
`A_∞(θ₂; θ₁) - conj(A_∞(θ₁; θ₂)) = (i k² / (2 π)) (∫_X (Im η) conj(u₂) u₁) +
  (i k⁴ / (2 π)) (∫_{ℝ³} L_{k,γ}(‖ξ‖) conj(𝓕 f₂ ξ) 𝓕 f₁ ξ)`. -/
theorem dampedHelmholtz_polarized_dissipation_identity {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (θ₁ θ₂ : R3) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X)
    (hu₁ : u₁ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u₂ = incidentPlaneWave k θ₂ X) :
    let f₁ := scatteredSourceFun 0 0 η u₁
    let f₂ := scatteredSourceFun 0 0 η u₂
    Integrable (fun ξ : R3 =>
        ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) volume ∧
      farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
        Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y) +
          Complex.I * ((k ^ 4 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ ξ : R3, ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              starRingEnd ℂ (𝓕 f₂ ξ) * 𝓕 f₁ ξ) := by
  intro f₁ f₂
  set μX : Measure R3 := (volume : Measure R3).restrict X
  obtain ⟨hf1_1, hf2_1⟩ := integrable_scatteredSourceFun_zero' hXsub η u₁
  obtain ⟨hf1_2, hf2_2⟩ := integrable_scatteredSourceFun_zero' hXsub η u₂
  let g₁_raw : R3 → ℂ := fun x =>
    ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f₁ y
  let g₂_raw : R3 → ℂ := fun x =>
    ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f₂ y
  obtain ⟨_, hg2_1, hg_eq₁⟩ := dampedHelmholtzConv_memLp_and_eq_fourierOp hk hγ hf1_1 hf2_1
  obtain ⟨_, hg2_2, hg_eq₂⟩ := dampedHelmholtzConv_memLp_and_eq_fourierOp hk hγ hf1_2 hf2_2
  let f1L2 : L2R 3 := hf2_1.toLp f₁
  let f2L2 : L2R 3 := hf2_2.toLp f₂
  let g1L2 : L2R 3 := hg2_1.toLp g₁_raw
  let g2L2 : L2R 3 := hg2_2.toLp g₂_raw
  have hplanch := dampedHelmholtz_polarized_plancherel hk hγ hf1_1 hf2_1 hf1_2 hf2_2
    hg2_1 hg2_2 (hg_eq₁ hg2_1) (hg_eq₂ hg2_2)
  refine ⟨hplanch.1, ?_⟩
  have hg_raw_eq : ∀ (u : LInfR3 X) (x : R3),
      ((k ^ 2 : ℝ) : ℂ) *
        (∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
          scatteredSourceFun 0 0 η u y) =
        dampedAbsorptionVolumeRaw k γ k η u x := fun u x => by
    rw [dampedAbsorptionVolumeRaw_of_nonneg k hγ.le]
    unfold dampedHelmholtzVolumeRaw scatteredSourceFun planeWaveFun
    congr 1
    rw [← integral_indicator hX]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ X <;> simp [hy]
  have hinner21 : inner ℂ g2L2 f1L2 =
      ∫ y in X, starRingEnd ℂ (g₂_raw y) * ((η : L2R 3) y * u₁ y) := by
    rw [L2.inner_def, ← integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [hg2_2.coeFn_toLp, hf2_1.coeFn_toLp] with y hg_y hf_y
    rw [RCLike.inner_apply, hg_y, hf_y]
    change f₁ y * starRingEnd ℂ (g₂_raw y) =
      X.indicator (fun y => starRingEnd ℂ (g₂_raw y) * ((η : L2R 3) y * u₁ y)) y
    have hf_val : f₁ y = X.indicator (fun z => (η : L2R 3) z * u₁ z) y := by
      dsimp only [f₁]; unfold scatteredSourceFun planeWaveFun
      by_cases hy : y ∈ X <;> simp [hy]
    rw [hf_val]
    by_cases hy : y ∈ X <;> simp [hy, mul_comm]
  have hinner12 : inner ℂ g1L2 f2L2 =
      ∫ y in X, starRingEnd ℂ (g₁_raw y) * ((η : L2R 3) y * u₂ y) := by
    rw [L2.inner_def, ← integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [hg2_1.coeFn_toLp, hf2_2.coeFn_toLp] with y hg_y hf_y
    rw [RCLike.inner_apply, hg_y, hf_y]
    change f₂ y * starRingEnd ℂ (g₁_raw y) =
      X.indicator (fun y => starRingEnd ℂ (g₁_raw y) * ((η : L2R 3) y * u₂ y)) y
    have hf_val : f₂ y = X.indicator (fun z => (η : L2R 3) z * u₂ z) y := by
      dsimp only [f₂]; unfold scatteredSourceFun planeWaveFun
      by_cases hy : y ∈ X <;> simp [hy]
    rw [hf_val]
    by_cases hy : y ∈ X <;> simp [hy, mul_comm]
  obtain ⟨hint_u21, hA21⟩ := farFieldAmplitude3D_split_of_dampedLS θ₂ hR hXsub η
    u₁ u₂ g₂_raw g2L2 f1L2 hu₂ (hg_raw_eq u₂) hinner21
  obtain ⟨hint_u12, hA12⟩ := farFieldAmplitude3D_split_of_dampedLS θ₁ hR hXsub η
    u₂ u₁ g₁_raw g1L2 f2L2 hu₁ (hg_raw_eq u₁) hinner12
  -- Step 4: Take conjugate of `hA12`, subtract, and combine with `hplanch.2`
  have hconj_u12 : starRingEnd ℂ (∫ y in X, starRingEnd ℂ (u₁ y) * ((η : L2R 3) y * u₂ y)) =
      ∫ y in X, starRingEnd ℂ (u₂ y) * (starRingEnd ℂ ((η : L2R 3) y) * u₁ y) := by
    rw [conj_integral hint_u12]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hint_u21_conj : Integrable
      (fun y : R3 => starRingEnd ℂ (u₂ y) * (starRingEnd ℂ ((η : L2R 3) y) * u₁ y)) μX := by
    have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_u12
    refine h.congr (Eventually.of_forall fun y => ?_)
    change starRingEnd ℂ (starRingEnd ℂ (u₁ y) * ((η : L2R 3) y * u₂ y)) = _
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have habs_diff :
      (∫ y in X, starRingEnd ℂ (u₂ y) * ((η : L2R 3) y * u₁ y)) -
        starRingEnd ℂ (∫ y in X, starRingEnd ℂ (u₁ y) * ((η : L2R 3) y * u₂ y)) =
      (2 * Complex.I) * ∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y := by
    rw [hconj_u12, ← integral_sub hint_u21 hint_u21_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hsub_eta : (η : L2R 3) y - starRingEnd ℂ ((η : L2R 3) y) =
        (2 * Complex.I) * (((η : L2R 3) y).im : ℂ) := by
      rw [Complex.sub_conj]; push_cast; ring
    calc starRingEnd ℂ (u₂ y) * ((η : L2R 3) y * u₁ y) -
            starRingEnd ℂ (u₂ y) * (starRingEnd ℂ ((η : L2R 3) y) * u₁ y)
        = ((η : L2R 3) y - starRingEnd ℂ ((η : L2R 3) y)) * (starRingEnd ℂ (u₂ y) * u₁ y) := by
          ring
      _ = (2 * Complex.I) * ((((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y) := by
          rw [hsub_eta]; ring
  have hconj_inner : starRingEnd ℂ (inner ℂ g1L2 f2L2) = inner ℂ f2L2 g1L2 :=
    inner_conj_symm f2L2 g1L2
  rw [hA21, hA12, map_mul, Complex.conj_ofReal, map_sub, map_mul, Complex.conj_ofReal,
    hconj_inner]
  have hcombine :
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          ((∫ y in X, starRingEnd ℂ (u₂ y) * ((η : L2R 3) y * u₁ y)) -
            ((k ^ 2 : ℝ) : ℂ) * inner ℂ g2L2 f1L2) -
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          (starRingEnd ℂ (∫ y in X, starRingEnd ℂ (u₁ y) * ((η : L2R 3) y * u₂ y)) -
            ((k ^ 2 : ℝ) : ℂ) * inner ℂ f2L2 g1L2) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        (((∫ y in X, starRingEnd ℂ (u₂ y) * ((η : L2R 3) y * u₁ y)) -
            starRingEnd ℂ (∫ y in X, starRingEnd ℂ (u₁ y) * ((η : L2R 3) y * u₂ y))) +
          ((k ^ 2 : ℝ) : ℂ) * (inner ℂ f2L2 g1L2 - inner ℂ g2L2 f1L2)) := by
    ring
  rw [hcombine, habs_diff, hplanch.2]
  push_cast
  ring

end PolarizedDampedPlancherel

/-!
## Section 2: Polarized Lorentzian Ewald Limit & Exact Nonlinear 3D Generalized Optical Relation
-/

section GeneralizedOpticalRelation

/-- Exact 4-term complex polarization identity for `4 * conj(z) * w`. -/
theorem complex_polarization_conj_mul (z w : ℂ) :
    (4 : ℂ) * starRingEnd ℂ z * w =
      (((‖w + z‖ ^ 2 - ‖w - z‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((‖w + Complex.I * z‖ ^ 2 - ‖w - Complex.I * z‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : ∀ u : ℂ, ((‖u‖ : ℂ) ^ 2) = u * starRingEnd ℂ u := fun u => by
    have h := Complex.mul_conj u
    rw [Complex.normSq_eq_norm_sq] at h
    push_cast at h
    exact h.symm
  push_cast
  rw [hsq (w + z), hsq (w - z), hsq (w + Complex.I * z), hsq (w - Complex.I * z)]
  simp only [map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem norm_fourier_le_integral_norm' {f : R3 → ℂ} (ξ : R3) :
    ‖𝓕 f ξ‖ ≤ ∫ x : R3, ‖f x‖ := by
  rw [Real.fourier_eq]
  calc ‖∫ x : R3, Real.fourierChar (-⟪x, ξ⟫) • f x‖
      ≤ ∫ x : R3, ‖Real.fourierChar (-⟪x, ξ⟫) • f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : R3, ‖f x‖ := by simp_rw [Circle.norm_smul]

private lemma fourier_add_const_mul {g₁ g₂ : R3 → ℂ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) (c : ℂ) (ξ : R3) :
    𝓕 (fun x => g₁ x + c * g₂ x) ξ = 𝓕 g₁ ξ + c * 𝓕 g₂ ξ := by
  have hchar_cont : Continuous (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫)) :=
    Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
  have h1 : Integrable (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • g₁ x) volume :=
    hg₁.norm.mono' (hchar_cont.aestronglyMeasurable.smul hg₁.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Circle.norm_smul])
  have h2 : Integrable (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • (c * g₂ x)) volume :=
    (hg₂.const_mul c).norm.mono'
      (hchar_cont.aestronglyMeasurable.smul (hg₂.const_mul c).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Circle.norm_smul])
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hsplit : (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • (g₁ x + c * g₂ x)) =
      fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • g₁ x +
        Real.fourierChar (-⟪x, ξ⟫) • (c * g₂ x) :=
    funext fun x => smul_add _ _ _
  rw [hsplit, integral_add h1 h2]
  congr 1
  have hpull : (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • (c * g₂ x)) =
      fun x : R3 => c * (Real.fourierChar (-⟪x, ξ⟫) • g₂ x) := funext fun x => by
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull, integral_const_mul]

private lemma integrable_lorentzian_fourier_sq {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {g : R3 → ℂ} (hg : Integrable g volume) :
    Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 g ξ‖ ^ 2) volume := by
  have hF_cont : Continuous (fun ξ : R3 => 𝓕 g ξ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  obtain ⟨_, _, hL_unif⟩ := integrable_and_uniform_bound_lorentzian_R3 hk
  have hL_int : Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖) volume := by
    by_cases hγ1 : γ ≤ 1
    · exact (hL_unif hγ hγ1).1
    · -- Compare denominators: `(4π²r² - k² + 1)² ≤ 2 (4π²r² - k² + γ²)² + 2 (γ² - 1)²`
      -- and `(γ² - 1)² ≤ ((γ² - 1) / (2 k γ))² * (2 k γ)²`.
      have h1_int := (hL_unif zero_lt_one le_rfl).1
      set C_cmp : ℝ := (2 + 2 * ((γ ^ 2 - 1) / (2 * k * γ)) ^ 2 + (1 / γ) ^ 2) * γ
      have hC_nn : 0 ≤ C_cmp := by dsimp only [C_cmp]; positivity
      refine (h1_int.const_mul C_cmp).mono'
        ((continuous_lorentzianEwaldKernel hk hγ).comp continuous_norm).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (lorentzianEwaldKernel_nonneg hk hγ ‖ξ‖)]
      unfold lorentzianEwaldKernel
      have hd1_pos : 0 < (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + 1 ^ 2) ^ 2 + (2 * k * 1) ^ 2 := by
        positivity
      have hdγ_pos : 0 < (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2 := by
        positivity
      rw [mul_div_assoc', div_le_div_iff₀ hdγ_pos hd1_pos]
      set A : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2
      set B : ℝ := γ ^ 2 - 1
      have hA1 : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + 1 ^ 2 = A - B := by dsimp only [A, B]; ring
      rw [hA1]
      have hAB : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
      have hB_eq : B ^ 2 = ((γ ^ 2 - 1) / (2 * k * γ)) ^ 2 * (2 * k * γ) ^ 2 := by
        dsimp only [B]; field_simp
      have h2k_eq : (2 * k * 1) ^ 2 = (1 / γ) ^ 2 * (2 * k * γ) ^ 2 := by field_simp
      have hden_le : (A - B) ^ 2 + (2 * k * 1) ^ 2 ≤
          (2 + 2 * ((γ ^ 2 - 1) / (2 * k * γ)) ^ 2 + (1 / γ) ^ 2) *
            (A ^ 2 + (2 * k * γ) ^ 2) := by
        rw [h2k_eq]
        have h1 : 2 * A ^ 2 + 2 * B ^ 2 =
            2 * A ^ 2 + (2 * ((γ ^ 2 - 1) / (2 * k * γ)) ^ 2) * (2 * k * γ) ^ 2 := by
          rw [hB_eq]; ring
        nlinarith [sq_nonneg A, sq_nonneg (2 * k * γ), sq_nonneg ((γ ^ 2 - 1) / (2 * k * γ)),
          sq_nonneg (1 / γ)]
      have hmul := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ 2 * k * γ)
      calc 2 * k * γ * ((A - B) ^ 2 + (2 * k * 1) ^ 2)
          ≤ 2 * k * γ * ((2 + 2 * ((γ ^ 2 - 1) / (2 * k * γ)) ^ 2 + (1 / γ) ^ 2) *
              (A ^ 2 + (2 * k * γ) ^ 2)) := hmul
        _ = C_cmp * (2 * k * 1) * (A ^ 2 + (2 * k * γ) ^ 2) := by dsimp only [C_cmp]; ring
  set M : ℝ := ∫ x : R3, ‖g x‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine (hL_int.const_mul (M ^ 2)).mono'
    (((continuous_lorentzianEwaldKernel hk hγ).comp continuous_norm).mul
      (hF_cont.norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lorentzianEwaldKernel_nonneg hk hγ ‖ξ‖) (sq_nonneg _))]
  have hF_bd : ‖𝓕 g ξ‖ ≤ M := norm_fourier_le_integral_norm' ξ
  calc lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 g ξ‖ ^ 2
      ≤ lorentzianEwaldKernel k γ ‖ξ‖ * M ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (𝓕 g ξ)]) hF_bd)
          (lorentzianEwaldKernel_nonneg hk hγ ‖ξ‖)
    _ = M ^ 2 * lorentzianEwaldKernel k γ ‖ξ‖ := mul_comm _ _

/-- **Polarized L¹-Stable Lorentzian Ewald-Sphere Limit (`γ → 0⁺`):**
if `f₁ γ → f₁₀` and `f₂ γ → f₂₀` in `L¹(ℝ³, ℂ)` as `γ → 0⁺`, then
`∫ ξ : R3, L_{k,γ}(‖ξ‖) * conj(𝓕 (f₂ γ) ξ) * 𝓕 (f₁ γ) ξ →
  (k / (16 π²)) * ∫ ω : S², conj(𝓕 f₂₀ ((k/(2π)) • ω)) * 𝓕 f₁₀ ((k/(2π)) • ω) dσ(ω)`. -/
theorem tendsto_lorentzian_fourier_polarized_of_tendsto_L1 {k : ℝ} (hk : 0 < k)
    {f₁ f₂ : ℝ → R3 → ℂ} {f₁₀ f₂₀ : R3 → ℂ}
    (hf₁₀ : Integrable f₁₀ volume) (hf₂₀ : Integrable f₂₀ volume)
    (hf₁_ev : ∀ᶠ γ : ℝ in 𝓝[>] 0, Integrable (f₁ γ) volume)
    (hf₂_ev : ∀ᶠ γ : ℝ in 𝓝[>] 0, Integrable (f₂ γ) volume)
    (hL1_1 : Tendsto (fun γ : ℝ => ∫ x : R3, ‖f₁ γ x - f₁₀ x‖) (𝓝[>] 0) (𝓝 0))
    (hL1_2 : Tendsto (fun γ : ℝ => ∫ x : R3, ‖f₂ γ x - f₂₀ x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun γ : ℝ => ∫ ξ : R3,
        ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
          starRingEnd ℂ (𝓕 (f₂ γ) ξ) * 𝓕 (f₁ γ) ξ) (𝓝[>] 0)
      (𝓝 (((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (𝓕 f₂₀ ((k / (2 * Real.pi)) • (ω : R3))) *
            𝓕 f₁₀ ((k / (2 * Real.pi)) • (ω : R3))
          ∂((volume : Measure R3).toSphere))) := by
  -- Helper: L¹ convergence of `f₁ + c • f₂`
  have hcomb : ∀ c : ℂ,
      Tendsto (fun γ : ℝ => ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + c * f₂ γ x) ξ‖ ^ 2) (𝓝[>] 0)
        (𝓝 (k / (16 * Real.pi ^ 2) *
          ∫ ω : Metric.sphere (0 : R3) 1,
            ‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
            ∂((volume : Measure R3).toSphere))) := fun c => by
    refine tendsto_lorentzian_fourier_sq_of_tendsto_L1 hk (hf₁₀.add (hf₂₀.const_mul c)) ?_ ?_
    · filter_upwards [hf₁_ev, hf₂_ev] with γ h1 h2
      exact h1.add (h2.const_mul c)
    · have hdom : Tendsto (fun γ : ℝ =>
          (∫ x : R3, ‖f₁ γ x - f₁₀ x‖) + ‖c‖ * (∫ x : R3, ‖f₂ γ x - f₂₀ x‖)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero, add_zero] using hL1_1.add (hL1_2.const_mul ‖c‖)
      refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
        ?_ hdom
      filter_upwards [hf₁_ev, hf₂_ev] with γ h1 h2
      have h1s : Integrable (fun x : R3 => ‖f₁ γ x - f₁₀ x‖) volume := (h1.sub hf₁₀).norm
      have h2s : Integrable (fun x : R3 => ‖c‖ * ‖f₂ γ x - f₂₀ x‖) volume :=
        (h2.sub hf₂₀).norm.const_mul ‖c‖
      rw [← integral_const_mul, ← integral_add h1s h2s]
      refine integral_mono ((h1.add (h2.const_mul c)).sub (hf₁₀.add (hf₂₀.const_mul c))).norm
        (h1s.add h2s) fun x => ?_
      have heq : (f₁ γ x + c * f₂ γ x) - (f₁₀ x + c * f₂₀ x) =
          (f₁ γ x - f₁₀ x) + c * (f₂ γ x - f₂₀ x) := by ring
      rw [heq]
      calc ‖(f₁ γ x - f₁₀ x) + c * (f₂ γ x - f₂₀ x)‖
          ≤ ‖f₁ γ x - f₁₀ x‖ + ‖c * (f₂ γ x - f₂₀ x)‖ := norm_add_le _ _
        _ = ‖f₁ γ x - f₁₀ x‖ + ‖c‖ * ‖f₂ γ x - f₂₀ x‖ := by rw [norm_mul]
  -- Apply to `c ∈ {1, -1, I, -I}` and combine via `complex_polarization_conj_mul`
  have hL_p1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp (hcomb 1)
  have hL_m1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp (hcomb (-1))
  have hL_pI := (Complex.continuous_ofReal.continuousAt.tendsto).comp (hcomb Complex.I)
  have hL_mI := (Complex.continuous_ofReal.continuousAt.tendsto).comp (hcomb (-Complex.I))
  have hPol_lim := (((hL_p1.sub hL_m1).add ((hL_pI.sub hL_mI).const_mul Complex.I)).const_mul
    ((4 : ℂ)⁻¹))
  -- Rewrite the LHS integrand for `γ > 0` via polarization
  have hEq_ev :
      (fun γ : ℝ => (4 : ℂ)⁻¹ *
        (((∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (fun x => f₁ γ x + (1 : ℂ) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) -
            ((∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (fun x => f₁ γ x + (-1 : ℂ) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * (((∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (fun x => f₁ γ x + Complex.I * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) -
            ((∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (fun x => f₁ γ x + (-Complex.I) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ)))) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ => ∫ ξ : R3,
        ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
          starRingEnd ℂ (𝓕 (f₂ γ) ξ) * 𝓕 (f₁ γ) ξ) := by
    filter_upwards [self_mem_nhdsWithin, hf₁_ev, hf₂_ev] with γ hγ h1 h2
    have hγ_pos : 0 < γ := hγ
    have hint : ∀ c : ℂ, Integrable (fun ξ : R3 =>
        ((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + c * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ)) volume := fun c =>
      Complex.ofRealCLM.integrable_comp
        (integrable_lorentzian_fourier_sq hk hγ_pos (h1.add (h2.const_mul c)))
    have hofR : ∀ c : ℂ,
        ((∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + c * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : R3, ((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + c * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) := fun c =>
      (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (integrable_lorentzian_fourier_sq hk hγ_pos (h1.add (h2.const_mul c)))).symm
    have hsub1 : Integrable (fun ξ : R3 =>
        ((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + (1 : ℂ) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) -
        ((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + (-1 : ℂ) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
      (hint 1).sub (hint (-1))
    have hsubI : Integrable (fun ξ : R3 =>
        Complex.I * (((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + Complex.I * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ) -
        ((lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (fun x => f₁ γ x + (-Complex.I) * f₂ γ x) ξ‖ ^ 2 : ℝ) : ℂ))) volume :=
      ((hint Complex.I).sub (hint (-Complex.I))).const_mul Complex.I
    rw [hofR 1, hofR (-1), hofR Complex.I, hofR (-Complex.I),
      ← integral_sub (hint 1) (hint (-1)), ← integral_sub (hint Complex.I) (hint (-Complex.I)),
      ← integral_const_mul, ← integral_add hsub1 hsubI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hF1 := fourier_add_const_mul h1 h2 1 ξ
    have hFm1 := fourier_add_const_mul h1 h2 (-1) ξ
    have hFI := fourier_add_const_mul h1 h2 Complex.I ξ
    have hFmI := fourier_add_const_mul h1 h2 (-Complex.I) ξ
    rw [hF1, hFm1, hFI, hFmI]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    have hpol := complex_polarization_conj_mul (𝓕 (f₂ γ) ξ) (𝓕 (f₁ γ) ξ)
    push_cast
    calc (4 : ℂ)⁻¹ *
          ((((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              (((‖𝓕 (f₁ γ) ξ + 𝓕 (f₂ γ) ξ‖ : ℝ) : ℂ) ^ 2) -
            ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              (((‖𝓕 (f₁ γ) ξ - 𝓕 (f₂ γ) ξ‖ : ℝ) : ℂ) ^ 2)) +
          Complex.I *
            (((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              (((‖𝓕 (f₁ γ) ξ + Complex.I * 𝓕 (f₂ γ) ξ‖ : ℝ) : ℂ) ^ 2) -
            ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              (((‖𝓕 (f₁ γ) ξ - Complex.I * 𝓕 (f₂ γ) ξ‖ : ℝ) : ℂ) ^ 2)))
        = (4 : ℂ)⁻¹ * ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
            ((((‖𝓕 (f₁ γ) ξ + 𝓕 (f₂ γ) ξ‖ ^ 2 - ‖𝓕 (f₁ γ) ξ - 𝓕 (f₂ γ) ξ‖ ^ 2 : ℝ) : ℂ)) +
              Complex.I *
                (((‖𝓕 (f₁ γ) ξ + Complex.I * 𝓕 (f₂ γ) ξ‖ ^ 2 -
                  ‖𝓕 (f₁ γ) ξ - Complex.I * 𝓕 (f₂ γ) ξ‖ ^ 2 : ℝ) : ℂ))) := by
          push_cast; ring
      _ = (4 : ℂ)⁻¹ * ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
            ((4 : ℂ) * starRingEnd ℂ (𝓕 (f₂ γ) ξ) * 𝓕 (f₁ γ) ξ) := by rw [← hpol]
      _ = ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
            starRingEnd ℂ (𝓕 (f₂ γ) ξ) * 𝓕 (f₁ γ) ξ := by ring
  -- Rewrite the RHS limit via polarization on `S²`
  have hLim_eq :
      (4 : ℂ)⁻¹ *
        (((k / (16 * Real.pi ^ 2) *
              ∫ ω : Metric.sphere (0 : R3) 1,
                ‖𝓕 (fun x => f₁₀ x + (1 : ℂ) * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
                ∂((volume : Measure R3).toSphere) : ℝ) : ℂ) -
            ((k / (16 * Real.pi ^ 2) *
              ∫ ω : Metric.sphere (0 : R3) 1,
                ‖𝓕 (fun x => f₁₀ x + (-1 : ℂ) * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
                ∂((volume : Measure R3).toSphere) : ℝ) : ℂ) +
          Complex.I * (((k / (16 * Real.pi ^ 2) *
              ∫ ω : Metric.sphere (0 : R3) 1,
                ‖𝓕 (fun x => f₁₀ x + Complex.I * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
                ∂((volume : Measure R3).toSphere) : ℝ) : ℂ) -
            ((k / (16 * Real.pi ^ 2) *
              ∫ ω : Metric.sphere (0 : R3) 1,
                ‖𝓕 (fun x => f₁₀ x + (-Complex.I) * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
                ∂((volume : Measure R3).toSphere) : ℝ) : ℂ))) =
      ((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (𝓕 f₂₀ ((k / (2 * Real.pi)) • (ω : R3))) *
            𝓕 f₁₀ ((k / (2 * Real.pi)) • (ω : R3))
          ∂((volume : Measure R3).toSphere) := by
    have hint_sph : ∀ c : ℂ, Integrable (fun ω : Metric.sphere (0 : R3) 1 =>
        ‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2)
        ((volume : Measure R3).toSphere) := fun c => by
      have hg := hf₁₀.add (hf₂₀.const_mul c)
      have hFc : Continuous (fun ξ : R3 => 𝓕 (fun x => f₁₀ x + c * f₂₀ x) ξ) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hg
      have hcont : Continuous (fun ω : Metric.sphere (0 : R3) 1 =>
          ‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2) :=
        (hFc.comp (continuous_subtype_val.const_smul (k / (2 * Real.pi)))).norm.pow 2
      set M : ℝ := ∫ x : R3, ‖f₁₀ x + c * f₂₀ x‖
      refine (integrable_const (M ^ 2)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      set w : ℂ := 𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))
      have hbd : ‖w‖ ≤ M := norm_fourier_le_integral_norm' _
      exact sq_le_sq' (by linarith [norm_nonneg w]) hbd
    have hint_sphC : ∀ c : ℂ, Integrable (fun ω : Metric.sphere (0 : R3) 1 =>
        ((‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ))
        ((volume : Measure R3).toSphere) := fun c =>
      Complex.ofRealCLM.integrable_comp (hint_sph c)
    have hofR : ∀ c : ℂ,
        ((∫ ω : Metric.sphere (0 : R3) 1,
          ‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
          ∂((volume : Measure R3).toSphere) : ℝ) : ℂ) =
        ∫ ω : Metric.sphere (0 : R3) 1,
          ((‖𝓕 (fun x => f₁₀ x + c * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
          ∂((volume : Measure R3).toSphere) := fun c =>
      (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (hint_sph c)).symm
    simp only [Complex.ofReal_mul]
    rw [hofR 1, hofR (-1), hofR Complex.I, hofR (-Complex.I)]
    have hfac :
        (4 : ℂ)⁻¹ *
          (((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (1 : ℂ) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)) -
            ((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (-1 : ℂ) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)) +
            Complex.I * (((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + Complex.I * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)) -
            ((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (-Complex.I) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)))) =
        ((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
          ((4 : ℂ)⁻¹ *
            (((∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (1 : ℂ) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)) -
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (-1 : ℂ) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere))) +
            Complex.I *
              ((∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + Complex.I * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere)) -
              (∫ ω : Metric.sphere (0 : R3) 1,
                ((‖𝓕 (fun x => f₁₀ x + (-Complex.I) * f₂₀ x)
                  ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)
                ∂((volume : Measure R3).toSphere))))) := by ring
    rw [hfac]
    congr 1
    have hsub1_sph : Integrable (fun ω : Metric.sphere (0 : R3) 1 =>
        ((‖𝓕 (fun x => f₁₀ x + (1 : ℂ) * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ) -
        ((‖𝓕 (fun x => f₁₀ x + (-1 : ℂ) * f₂₀ x) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ))
        ((volume : Measure R3).toSphere) := (hint_sphC 1).sub (hint_sphC (-1))
    have hsubI_sph : Integrable (fun ω : Metric.sphere (0 : R3) 1 =>
        Complex.I *
          (((‖𝓕 (fun x => f₁₀ x + Complex.I * f₂₀ x)
              ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ) -
          ((‖𝓕 (fun x => f₁₀ x + (-Complex.I) * f₂₀ x)
              ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 : ℝ) : ℂ)))
        ((volume : Measure R3).toSphere) :=
      ((hint_sphC Complex.I).sub (hint_sphC (-Complex.I))).const_mul Complex.I
    rw [← integral_sub (hint_sphC 1) (hint_sphC (-1)),
      ← integral_sub (hint_sphC Complex.I) (hint_sphC (-Complex.I)),
      ← integral_const_mul, ← integral_add hsub1_sph hsubI_sph, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    set ξ : R3 := (k / (2 * Real.pi)) • (ω : R3)
    rw [fourier_add_const_mul hf₁₀ hf₂₀ 1 ξ, fourier_add_const_mul hf₁₀ hf₂₀ (-1) ξ,
      fourier_add_const_mul hf₁₀ hf₂₀ Complex.I ξ, fourier_add_const_mul hf₁₀ hf₂₀ (-Complex.I) ξ]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    have hpol := complex_polarization_conj_mul (𝓕 f₂₀ ξ) (𝓕 f₁₀ ξ)
    have hrw : (((‖𝓕 f₁₀ ξ + 𝓕 f₂₀ ξ‖ ^ 2 : ℝ) : ℂ) - ((‖𝓕 f₁₀ ξ - 𝓕 f₂₀ ξ‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((‖𝓕 f₁₀ ξ + Complex.I * 𝓕 f₂₀ ξ‖ ^ 2 : ℝ) : ℂ) -
          ((‖𝓕 f₁₀ ξ - Complex.I * 𝓕 f₂₀ ξ‖ ^ 2 : ℝ) : ℂ)) =
        (4 : ℂ) * starRingEnd ℂ (𝓕 f₂₀ ξ) * 𝓕 f₁₀ ξ := by
      rw [hpol]; push_cast; ring
    rw [hrw]; ring
  rw [hLim_eq] at hPol_lim
  exact hPol_lim.congr' hEq_ev

-- Opaque-`u_fam` helper lemmas to avoid unfolding `dampedAbsorptionHelmholtz3DSystem` in `isDefEq`
private theorem integral_norm_eta_mul_sub_le' {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    ∫ y in X, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ ≤
      Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hvol_lt : (volume : Measure R3) X < ⊤ :=
    (measure_mono hXsub).trans_lt measure_closedBall_lt_top
  have hXfin : (volume : Measure R3) X ≠ ⊤ := hvol_lt.ne
  have hprod_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * (u₁ y - u₂ y)) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul
      ((Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂))
  have hHolder : ∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hprod_mble.eNorm
    have hconst : (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.real_def, Real.sqrt_eq_rpow,
        one_div]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_toReal hXfin]
      dsimp only [μX]
      rw [Measure.restrict_apply_univ]
    have hηu_sq : (∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u₁ - u₂‖ := by
      have hae : (fun y : R3 => ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ)) =ᵐ[μX]
          fun y : R3 => ‖(η : L2R 3) y * (u₁ - u₂) y‖ₑ ^ (2 : ℝ) := by
        filter_upwards [Lp.coeFn_sub u₁ u₂] with y hy
        rw [hy, Pi.sub_apply]
      rw [lintegral_congr_ae hae]
      have hle_pt : ∀ᵐ y ∂μX,
          ‖(η : L2R 3) y * (u₁ - u₂) y‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ‖u₁ - u₂‖ ^ (2 : ℝ) * ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) := by
        filter_upwards [ae_norm_le_LInfR3' (u₁ - u₂)] with y hy
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        exact mul_le_mul'
          (ENNReal.rpow_le_rpow (by rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
            (norm_nonneg _)]) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      have hint_le : ∫⁻ y, ‖(η : L2R 3) y * (u₁ - u₂) y‖ₑ ^ (2 : ℝ) ∂μX ≤
          ENNReal.ofReal ‖u₁ - u₂‖ ^ (2 : ℝ) * ∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX := by
        calc _ ≤ ∫⁻ y, ENNReal.ofReal ‖u₁ - u₂‖ ^ (2 : ℝ) * ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX :=
              lintegral_mono_ae hle_pt
          _ = _ := lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
              (by norm_num : (0 : ℝ) ≤ 2) ENNReal.ofReal_ne_top)
      have hη_sq : (∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ‖η‖ := by
        have hres : ∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX ≤
            ∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂volume := by
          simpa only [μX, Measure.restrict_univ] using
            lintegral_mono_set (μ := (volume : Measure R3)) (subset_univ X)
        have hLp2 : (∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
            eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            (Lp.aestronglyMeasurable (η : L2R 3))]; simp
        have hnorm : ENNReal.ofReal ‖η‖ = eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume := by
          change ENNReal.ofReal ‖(η : L2R 3)‖ = _
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R 3)).eLpNorm_ne_top]
        rw [hnorm, ← hLp2]
        exact ENNReal.rpow_le_rpow hres (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (∫⁻ y, ‖(η : L2R 3) y * (u₁ - u₂) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal ‖u₁ - u₂‖ ^ (2 : ℝ) *
              ∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = (ENNReal.ofReal ‖u₁ - u₂‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal ‖u₁ - u₂‖ *
              (∫⁻ y, ‖(η : L2R 3) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ ENNReal.ofReal ‖u₁ - u₂‖ * ENNReal.ofReal ‖η‖ :=
            mul_le_mul' le_rfl hη_sq
        _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u₁ - u₂‖ := mul_comm _ _
    calc ∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX
        = ∫⁻ y, 1 * ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX := by simp
      _ ≤ (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u₁ - u₂‖) := by
          rw [hconst]; exact mul_le_mul' le_rfl hηu_sq
      _ = ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hprod_mble.norm]
  simp_rw [ofReal_norm]
  calc (∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX).toReal
      ≤ (ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖ :=
        ENNReal.toReal_ofReal (by positivity)

private theorem tendsto_farFieldAmplitude3D_of_tendsto' (k : ℝ) (ω : R3)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {u_fam : ℝ → LInfR3 X} {u : LInfR3 X}
    (hu_lim : Tendsto u_fam (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun γ : ℝ => farFieldAmplitude3D k η (u_fam γ) ω) (𝓝[>] 0)
      (𝓝 (farFieldAmplitude3D k η u ω)) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := k ^ 2 / (4 * Real.pi) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)
  have hdom : Tendsto (fun γ : ℝ => C * ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) := by
    have hnorm : Tendsto (fun γ : ℝ => ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
    simpa only [mul_zero] using hnorm.const_mul C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hdom
  unfold farFieldAmplitude3D
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_fn : ∀ v : LInfR3 X, Integrable (fun y : R3 =>
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * v y))
      ((volume : Measure R3).restrict X) := fun v => by
    have hρ := (integrable_eta_mul_u_X hXfin η v).1
    have hcont : Continuous (fun y : R3 =>
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))).neg)
    refine hρ.norm.mono' (hcont.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrw, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul]
  rw [← integral_sub (hint_fn (u_fam γ)) (hint_fn u)]
  have hsub_bd : ‖∫ y in X,
      (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u_fam γ y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u y))‖ ≤
      ∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hfac : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u_fam γ y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u y) =
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          ((η : L2R 3) y * (u_fam γ y - u y)) := by ring
    rw [hfac, norm_mul]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrw, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul]
  calc k ^ 2 / (4 * Real.pi) * ‖∫ y in X, _‖
      ≤ k ^ 2 / (4 * Real.pi) * (∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖) :=
        mul_le_mul_of_nonneg_left hsub_bd (by positivity)
    _ ≤ k ^ 2 / (4 * Real.pi) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_eta_mul_sub_le' hXsub η (u_fam γ) u)
          (by positivity)
    _ = C * ‖u_fam γ - u‖ := by dsimp only [C]; ring

private theorem tendsto_polarized_absorption_integral_of_tendsto
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {u₁_fam u₂_fam : ℝ → LInfR3 X} {u₁ u₂ : LInfR3 X}
    (hu₁_lim : Tendsto u₁_fam (𝓝[>] 0) (𝓝 u₁)) (hu₂_lim : Tendsto u₂_fam (𝓝[>] 0) (𝓝 u₂)) :
    Tendsto (fun γ : ℝ =>
        ∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * u₁_fam γ y) (𝓝[>] 0)
      (𝓝 (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y)) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hint_fn : ∀ v₁ v₂ : LInfR3 X,
      Integrable (fun y : R3 => (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (v₂ y) * v₁ y) μX := by
    intro v₁ v₂
    have hρ₁ := (integrable_eta_mul_u_X hXfin η v₁).1
    refine (hρ₁.norm.const_mul ‖v₂‖).mono'
      ((((Complex.ofRealCLM.continuous.comp Complex.continuous_im).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (η : L2R 3)).restrict).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v₂))).mul
        (Lp.aestronglyMeasurable v₁)) ?_
    filter_upwards [ae_norm_le_LInfR3' v₂] with y hy
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have him_le : |((η : L2R 3) y).im| ≤ ‖(η : L2R 3) y‖ := Complex.abs_im_le_norm _
    calc |((η : L2R 3) y).im| * ‖v₂ y‖ * ‖v₁ y‖
        ≤ ‖(η : L2R 3) y‖ * ‖v₂‖ * ‖v₁ y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul him_le hy (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖v₂‖ * ‖(η : L2R 3) y * v₁ y‖ := by rw [norm_mul]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1_zero : Tendsto (fun γ : ℝ => ‖u₁_fam γ - u₁‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu₁_lim
  have h2_zero : Tendsto (fun γ : ℝ => ‖u₂_fam γ - u₂‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu₂_lim
  have h2_norm : Tendsto (fun γ : ℝ => ‖u₂_fam γ‖) (𝓝[>] 0) (𝓝 ‖u₂‖) :=
    hu₂_lim.norm
  have hdom : Tendsto (fun γ : ℝ =>
      Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
        (‖u₂_fam γ‖ * ‖u₁_fam γ - u₁‖ + ‖u₁‖ * ‖u₂_fam γ - u₂‖)) (𝓝[>] 0) (𝓝 0) := by
    have hA : Tendsto (fun γ : ℝ => ‖u₂_fam γ‖ * ‖u₁_fam γ - u₁‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using h2_norm.mul h1_zero
    have hB : Tendsto (fun γ : ℝ => ‖u₁‖ * ‖u₂_fam γ - u₂‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using h2_zero.const_mul ‖u₁‖
    simpa only [add_zero, mul_zero] using
      (hA.add hB).const_mul (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hdom
  rw [← integral_sub (hint_fn (u₁_fam γ) (u₂_fam γ)) (hint_fn u₁ u₂)]
  have h1_int : Integrable (fun y : R3 => ‖(η : L2R 3) y * (u₁_fam γ y - u₁ y)‖) μX :=
    ((integrable_eta_mul_u_X hXfin η (u₁_fam γ)).1.sub
      (integrable_eta_mul_u_X hXfin η u₁).1).norm.congr
      (Eventually.of_forall fun y => by simp [mul_sub])
  have h2_int : Integrable (fun y : R3 => ‖(η : L2R 3) y * (u₂_fam γ y - u₂ y)‖) μX :=
    ((integrable_eta_mul_u_X hXfin η (u₂_fam γ)).1.sub
      (integrable_eta_mul_u_X hXfin η u₂).1).norm.congr
      (Eventually.of_forall fun y => by simp [mul_sub])
  have hpt : ∀ᵐ y ∂μX,
      ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * u₁_fam γ y -
          (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y‖ ≤
        ‖u₂_fam γ‖ * ‖(η : L2R 3) y * (u₁_fam γ y - u₁ y)‖ +
          ‖u₁‖ * ‖(η : L2R 3) y * (u₂_fam γ y - u₂ y)‖ := by
    filter_upwards [ae_norm_le_LInfR3' (u₂_fam γ), ae_norm_le_LInfR3' u₁] with y h2y h1y
    have hsplit : (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * u₁_fam γ y -
          (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y =
        (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * (u₁_fam γ y - u₁ y) +
          (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y - u₂ y) * u₁ y := by
      rw [map_sub]; ring
    rw [hsplit]
    have him_le : |((η : L2R 3) y).im| ≤ ‖(η : L2R 3) y‖ := Complex.abs_im_le_norm _
    calc ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * (u₁_fam γ y - u₁ y) +
            (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y - u₂ y) * u₁ y‖
        ≤ ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * (u₁_fam γ y - u₁ y)‖ +
            ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y - u₂ y) * u₁ y‖ :=
          norm_add_le _ _
      _ = |((η : L2R 3) y).im| * ‖u₂_fam γ y‖ * ‖u₁_fam γ y - u₁ y‖ +
            |((η : L2R 3) y).im| * ‖u₂_fam γ y - u₂ y‖ * ‖u₁ y‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      _ ≤ ‖(η : L2R 3) y‖ * ‖u₂_fam γ‖ * ‖u₁_fam γ y - u₁ y‖ +
            ‖(η : L2R 3) y‖ * ‖u₂_fam γ y - u₂ y‖ * ‖u₁‖ := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul him_le h2y (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          · exact mul_le_mul
              (mul_le_mul_of_nonneg_right him_le (norm_nonneg _)) h1y (norm_nonneg _)
              (by positivity)
      _ = ‖u₂_fam γ‖ * ‖(η : L2R 3) y * (u₁_fam γ y - u₁ y)‖ +
            ‖u₁‖ * ‖(η : L2R 3) y * (u₂_fam γ y - u₂ y)‖ := by
          simp only [norm_mul]; ring
  calc ‖∫ y in X, _‖
      ≤ ∫ y in X, ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * u₁_fam γ y -
          (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, (‖u₂_fam γ‖ * ‖(η : L2R 3) y * (u₁_fam γ y - u₁ y)‖ +
          ‖u₁‖ * ‖(η : L2R 3) y * (u₂_fam γ y - u₂ y)‖) :=
        integral_mono_ae ((hint_fn (u₁_fam γ) (u₂_fam γ)).sub (hint_fn u₁ u₂)).norm
          ((h1_int.const_mul _).add (h2_int.const_mul _)) hpt
    _ = ‖u₂_fam γ‖ * (∫ y in X, ‖(η : L2R 3) y * (u₁_fam γ y - u₁ y)‖) +
          ‖u₁‖ * (∫ y in X, ‖(η : L2R 3) y * (u₂_fam γ y - u₂ y)‖) := by
        rw [integral_add (h1_int.const_mul _) (h2_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ ‖u₂_fam γ‖ * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁_fam γ - u₁‖) +
          ‖u₁‖ * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₂_fam γ - u₂‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (integral_norm_eta_mul_sub_le' hXsub η (u₁_fam γ) u₁)
            (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (integral_norm_eta_mul_sub_le' hXsub η (u₂_fam γ) u₂)
            (norm_nonneg _))
    _ = Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
          (‖u₂_fam γ‖ * ‖u₁_fam γ - u₁‖ + ‖u₁‖ * ‖u₂_fam γ - u₂‖) := by ring

private theorem tendsto_polarized_rad_term_of_tendsto {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {u₁_fam u₂_fam : ℝ → LInfR3 X} {u₁ u₂ : LInfR3 X}
    (hu₁_lim : Tendsto u₁_fam (𝓝[>] 0) (𝓝 u₁)) (hu₂_lim : Tendsto u₂_fam (𝓝[>] 0) (𝓝 u₂)) :
    Tendsto (fun γ : ℝ =>
        Complex.I * ((k ^ 4 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ ξ : R3, ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
            starRingEnd ℂ (𝓕 (scatteredSourceFun 0 0 η (u₂_fam γ)) ξ) *
            𝓕 (scatteredSourceFun 0 0 η (u₁_fam γ)) ξ)) (𝓝[>] 0)
      (𝓝 (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
            farFieldAmplitude3D k η u₁ (ω : R3)
          ∂((volume : Measure R3).toSphere)))) := by
  have hL1_gen : ∀ {u_fam : ℝ → LInfR3 X} {u : LInfR3 X},
      Tendsto u_fam (𝓝[>] 0) (𝓝 u) →
      Tendsto (fun γ : ℝ => ∫ x : R3,
        ‖scatteredSourceFun 0 0 η (u_fam γ) x - scatteredSourceFun 0 0 η u x‖)
        (𝓝[>] 0) (𝓝 0) := by
    intro u_fam u hu_lim
    have hdom : Tendsto (fun γ : ℝ =>
        Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) := by
      have hnorm : Tendsto (fun γ : ℝ => ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
      simpa only [mul_zero] using
        hnorm.const_mul (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun γ => ?_) hdom
    have heq : ∫ x : R3, ‖scatteredSourceFun 0 0 η (u_fam γ) x - scatteredSourceFun 0 0 η u x‖ =
        ∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖ := by
      rw [← integral_indicator hX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      unfold scatteredSourceFun planeWaveFun
      by_cases hy : y ∈ X
      · simp [hy, mul_sub]
      · simp [hy]
    rw [heq]
    exact integral_norm_eta_mul_sub_le' hXsub η (u_fam γ) u
  have hlim_raw := (tendsto_lorentzian_fourier_polarized_of_tendsto_L1 hk
    (integrable_scatteredSourceFun_zero' hXsub η u₁).1
    (integrable_scatteredSourceFun_zero' hXsub η u₂).1
    (Eventually.of_forall fun γ => (integrable_scatteredSourceFun_zero' hXsub η (u₁_fam γ)).1)
    (Eventually.of_forall fun γ => (integrable_scatteredSourceFun_zero' hXsub η (u₂_fam γ)).1)
    (hL1_gen hu₁_lim) (hL1_gen hu₂_lim)).const_mul
    (Complex.I * ((k ^ 4 / (2 * Real.pi) : ℝ) : ℂ))
  have hval_eq :
      Complex.I * ((k ^ 4 / (2 * Real.pi) : ℝ) : ℂ) *
        (((k / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
          ∫ ω : Metric.sphere (0 : R3) 1,
            starRingEnd ℂ (𝓕 (scatteredSourceFun 0 0 η u₂) ((k / (2 * Real.pi)) • (ω : R3))) *
              𝓕 (scatteredSourceFun 0 0 η u₁) ((k / (2 * Real.pi)) • (ω : R3))
            ∂((volume : Measure R3).toSphere)) =
      Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
            farFieldAmplitude3D k η u₁ (ω : R3)
          ∂((volume : Measure R3).toSphere)) := by
    have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
        starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
          farFieldAmplitude3D k η u₁ (ω : R3) =
        ((k ^ 4 / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (𝓕 (scatteredSourceFun 0 0 η u₂) ((k / (2 * Real.pi)) • (ω : R3))) *
            𝓕 (scatteredSourceFun 0 0 η u₁) ((k / (2 * Real.pi)) • (ω : R3))) := fun ω => by
      rw [farFieldAmplitude3D_eq_fourier_zero k (ω : R3) η u₂,
        farFieldAmplitude3D_eq_fourier_zero k (ω : R3) η u₁, map_mul, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul]
    push_cast; ring
  rwa [hval_eq] at hlim_raw

private theorem exists_limiting_absorption_planeWave_3D (k : ℝ) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {u : LInfR3 X} (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    ∃ (γ₀ : ℝ) (u_fam : ℝ → LInfR3 X), 0 < γ₀ ∧
      Tendsto u_fam (𝓝[>] 0) (𝓝 u) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        u_fam γ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η (u_fam γ) =
          incidentPlaneWave k θ X := by
  let S := dampedAbsorptionHelmholtz3DSystem k θ hX (Fin.elim0 : Fin 0 → Set R3)
    (fun j => Fin.elim0 j) hR hXsub
  have hG0 : (S 0).G = helmholtzVolumeBilin k hX hR hXsub :=
    dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz k hX hR hXsub
  have hunit0 : IsUnit (1 - (S 0).G η) := by rwa [hG0]
  obtain ⟨γ₀, hγ₀_pos, hunit_Icc, hu_lim_Ici, _⟩ :=
    tendsto_limiting_absorption_beyondBorn_3D k θ hX (Fin.elim0 : Fin 0 → Set R3)
      (fun j => Fin.elim0 j) hR hXsub hunit0
  have hu_eq : u = resolventTotalField (S 0) η := by
    refine resolventTotalField_unique (S 0) hunit0 ?_
    change u = incidentPlaneWave k θ X + (S 0).G η u
    rw [hG0]
    exact eq_add_of_sub_eq hu
  refine ⟨γ₀, fun γ => resolventTotalField (S γ) η, hγ₀_pos, ?_, ?_⟩
  · rw [hu_eq]
    exact hu_lim_Ici.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  · intro γ hγ_pos hγ_le
    exact sub_eq_of_eq_add
      (resolventTotalField_lippmannSchwinger (S γ) (hunit_Icc γ ⟨hγ_pos.le, hγ_le⟩))

/-- **EXACT NONLINEAR 3D GENERALIZED OPTICAL RELATION (`∀ k > 0, θ₁, θ₂ : R3`,
ZERO Born Smallness!):**
for EVERY wavenumber `k > 0`, ANY TWO incident directions `θ₁, θ₂ : R3`, bounded measurable
`X ⊆ closedBall 0 R`, EVERY arbitrarily strong non-resonant complex contrast
`η : SupportedL2 X hX` (`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`), and Lippmann–Schwinger
solutions `u₁, u₂ : LInfR3 X` (`u_j - G_{k,0} η u_j = e^{i k ⟨·, θ_j⟩}`):
$$A_\infty(\theta_2;\, \theta_1) - \overline{A_\infty(\theta_1;\, \theta_2)}
  = \frac{i k^2}{2\pi} \int_X (\operatorname{Im} \eta(y))\,\overline{u_2(y)}\,u_1(y)\,dy
    + \frac{i k}{2\pi} \int_{S^2} \overline{A_\infty(\omega;\, \theta_2)}\,
      A_\infty(\omega;\, \theta_1)\,d\sigma(\omega).$$ -/
theorem generalized_optical_relation_3D {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y) +
        Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ ω : Metric.sphere (0 : R3) 1,
            starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
              farFieldAmplitude3D k η u₁ (ω : R3)
            ∂((volume : Measure R3).toSphere)) := by
  obtain ⟨γ₁, u₁_fam, hγ₁_pos, hu₁_lim, hu₁_ls⟩ :=
    exists_limiting_absorption_planeWave_3D k θ₁ hX hR hXsub hunit hu₁
  obtain ⟨γ₂, u₂_fam, hγ₂_pos, hu₂_lim, hu₂_ls⟩ :=
    exists_limiting_absorption_planeWave_3D k θ₂ hX hR hXsub hunit hu₂
  have hLHS_lim : Tendsto (fun γ : ℝ =>
      farFieldAmplitude3D k η (u₁_fam γ) θ₂ -
        starRingEnd ℂ (farFieldAmplitude3D k η (u₂_fam γ) θ₁)) (𝓝[>] 0)
      (𝓝 (farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁))) :=
    (tendsto_farFieldAmplitude3D_of_tendsto' k θ₂ hXsub η hu₁_lim).sub
      (Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_farFieldAmplitude3D_of_tendsto' k θ₁ hXsub η hu₂_lim))
  have hAbs_lim := (tendsto_polarized_absorption_integral_of_tendsto hXsub η hu₁_lim
    hu₂_lim).const_mul (Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ))
  have hRad_lim := tendsto_polarized_rad_term_of_tendsto hk hX hXsub η hu₁_lim hu₂_lim
  have hRHS_lim := hAbs_lim.add hRad_lim
  have hEq_ev :
      (fun γ : ℝ => farFieldAmplitude3D k η (u₁_fam γ) θ₂ -
          starRingEnd ℂ (farFieldAmplitude3D k η (u₂_fam γ) θ₁)) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ =>
        Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂_fam γ y) * u₁_fam γ y) +
          Complex.I * ((k ^ 4 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ ξ : R3, ((lorentzianEwaldKernel k γ ‖ξ‖ : ℝ) : ℂ) *
              starRingEnd ℂ (𝓕 (scatteredSourceFun 0 0 η (u₂_fam γ)) ξ) *
              𝓕 (scatteredSourceFun 0 0 η (u₁_fam γ)) ξ)) := by
    have hlt : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < min γ₁ γ₂ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hγ₁_pos hγ₂_pos))
    filter_upwards [self_mem_nhdsWithin, hlt] with γ hγ hγlt
    have hγ_pos : 0 < γ := hγ
    exact (dampedHelmholtz_polarized_dissipation_identity hk hγ_pos θ₁ θ₂ hR hXsub η
      (u₁_fam γ) (u₂_fam γ)
      (hu₁_ls γ hγ_pos (lt_of_lt_of_le hγlt (min_le_left _ _)).le)
      (hu₂_ls γ hγ_pos (lt_of_lt_of_le hγlt (min_le_right _ _)).le)).2
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hEq_ev.symm)

/-- **Lossless Nonlinear 3D Generalized Optical Relation (`Im η = 0` a.e., ZERO Born Smallness!):**
$$A_\infty(\theta_2;\, \theta_1) - \overline{A_\infty(\theta_1;\, \theta_2)}
  = \frac{i k}{2\pi} \int_{S^2} \overline{A_\infty(\omega;\, \theta_2)}\,
    A_\infty(\omega;\, \theta_1)\,d\sigma(\omega).$$ -/
theorem generalized_optical_relation_lossless_3D {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
            farFieldAmplitude3D k η u₁ (ω : R3)
          ∂((volume : Measure R3).toSphere)) := by
  have h := generalized_optical_relation_3D hk θ₁ θ₂ hX hR hXsub hunit hu₁ hu₂
  have hzero : ∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hreal] with y hy
    simp [hy]
  rw [hzero, mul_zero, zero_add] at h
  exact h

end GeneralizedOpticalRelation

/-!
## Section 3: Directional Regularity, Far-Field Operator `F`, Scattering Matrix `S`,
& Exact Herglotz Energy Identity on `L²(S²)`
-/

section FarFieldOperatorAndScatteringMatrix

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : R3) 1

/-- Standard spherical surface measure `dσ` on `S² ⊂ ℝ³` (`vol(S²) = 4 π`). -/
noncomputable abbrev σS2 : Measure S2 := (volume : Measure R3).toSphere

/-- The Hilbert space `L²(S², ℂ; dσ)` of square-integrable far-field patterns on `S²`. -/
abbrev L2S2 := Lp ℂ 2 σS2

/-- Explicit directional Lipschitz bound on the 3D incident plane wave on `X ⊆ closedBall 0 R`. -/
theorem norm_planeWaveFun_sub_dir_le (k : ℝ) (θ₁ θ₂ : R3) {R : ℝ} {x : R3} (hx : ‖x‖ ≤ R) :
    ‖planeWaveFun k θ₁ x - planeWaveFun k θ₂ x‖ ≤ |k| * R * ‖θ₁ - θ₂‖ := by
  unfold planeWaveFun
  have harg1 : Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ) = Complex.I * ((k * ⟪x, θ₁⟫ : ℝ) : ℂ) := by
    push_cast; ring
  have harg2 : Complex.I * (k : ℂ) * (⟪x, θ₂⟫ : ℂ) = Complex.I * ((k * ⟪x, θ₂⟫ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg1, harg2]
  have h1 := norm_exp_I_mul_sub_le (k * ⟪x, θ₁⟫) (k * ⟪x, θ₂⟫)
  have hcs : |⟪x, θ₁ - θ₂⟫| ≤ R * ‖θ₁ - θ₂‖ :=
    (abs_real_inner_le_norm x (θ₁ - θ₂)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  calc ‖Complex.exp (Complex.I * ((k * ⟪x, θ₁⟫ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k * ⟪x, θ₂⟫ : ℝ) : ℂ))‖
      ≤ |k * ⟪x, θ₁⟫ - k * ⟪x, θ₂⟫| := h1
    _ = |k| * |⟪x, θ₁ - θ₂⟫| := by rw [← mul_sub, ← inner_sub_right, abs_mul]
    _ ≤ |k| * (R * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |k| * R * ‖θ₁ - θ₂‖ := by ring

/-- Explicit directional Lipschitz bound on `incidentPlaneWave` in `L^∞(X)`. -/
theorem norm_incidentPlaneWave_sub_dir_le (k : ℝ) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖incidentPlaneWave k θ₁ X - incidentPlaneWave k θ₂ X‖ ≤ |k| * R * ‖θ₁ - θ₂‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x ∂μX,
      ‖((incidentPlaneWave k θ₁ X - incidentPlaneWave k θ₂ X : LInfR3 X) : R3 → ℂ) x‖ ≤
        |k| * R * ‖θ₁ - θ₂‖ := by
    filter_upwards [Lp.coeFn_sub (incidentPlaneWave k θ₁ X) (incidentPlaneWave k θ₂ X),
      incidentPlaneWave_coeFn k θ₁ X, incidentPlaneWave_coeFn k θ₂ X, ae_restrict_mem hX]
      with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
    exact norm_planeWaveFun_sub_dir_le k θ₁ θ₂ hxR
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup _ μX).toReal
      ≤ (ENNReal.ofReal (|k| * R * ‖θ₁ - θ₂‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = |k| * R * ‖θ₁ - θ₂‖ := ENNReal.toReal_ofReal (by positivity)

/-- Continuity of `θ ↦ incidentPlaneWave k θ X : R3 → LInfR3 X`. -/
theorem continuous_incidentPlaneWave_dir (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    Continuous (fun θ : R3 => incidentPlaneWave k θ X) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (|k| * R + 1), div_pos hε (by positivity), fun θ hθ => ?_⟩
  rw [dist_eq_norm] at hθ ⊢
  calc ‖incidentPlaneWave k θ X - incidentPlaneWave k θ₀ X‖
      ≤ |k| * R * ‖θ - θ₀‖ := norm_incidentPlaneWave_sub_dir_le k θ θ₀ hX hR hXsub
    _ ≤ (|k| * R + 1) * ‖θ - θ₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (|k| * R + 1) * (ε / (|k| * R + 1)) :=
        mul_lt_mul_of_pos_left hθ (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Nonlinear total field `u_θ = (1 - G_{k,0} η)⁻¹ e^{i k ⟨·, θ⟩}` in `L^∞(X)` for incident
direction `θ : R3`. -/
noncomputable def planeWaveTotalField3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (θ : R3) : LInfR3 X :=
  Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η) (incidentPlaneWave k θ X)

/-- `planeWaveTotalField3D` satisfies the undamped 3D Lippmann–Schwinger equation whenever
`1 - G_{k,0} η` is invertible. -/
theorem planeWaveTotalField3D_lippmannSchwinger (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (θ : R3) :
    planeWaveTotalField3D k hX hR hXsub η θ -
      helmholtzVolumeBilin k hX hR hXsub η (planeWaveTotalField3D k hX hR hXsub η θ) =
      incidentPlaneWave k θ X := by
  unfold planeWaveTotalField3D
  have hmul : (1 - helmholtzVolumeBilin k hX hR hXsub η) *
      Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η) = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η)
      (Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η) (incidentPlaneWave k θ X)) =
      incidentPlaneWave k θ X := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
  rwa [sub_apply] at h1

theorem norm_planeWaveTotalField3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (θ : R3) :
    ‖planeWaveTotalField3D k hX hR hXsub η θ‖ ≤
      ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ := by
  unfold planeWaveTotalField3D
  calc ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η) (incidentPlaneWave k θ X)‖
      ≤ ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ *
          ‖incidentPlaneWave k θ X‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_incidentPlaneWave_le_one k θ X) (norm_nonneg _)
    _ = ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ := mul_one _

theorem continuous_planeWaveTotalField3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    Continuous (fun θ : R3 => planeWaveTotalField3D k hX hR hXsub η θ) :=
  (Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)).continuous.comp
    (continuous_incidentPlaneWave_dir k hX hR hXsub)

/-- Full nonlinear 3D far-field kernel `A_∞(ω; θ)` as a function of `(ω, θ) : R3 × R3`:
observation direction `ω`, incident direction `θ`. -/
noncomputable def farFieldKernel3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (ω θ : R3) : ℂ :=
  farFieldAmplitude3D k η (planeWaveTotalField3D k hX hR hXsub η θ) ω

/-- Explicit uniform upper bound on `‖farFieldKernel3D k hX hR hXsub η ω θ‖` for ALL `ω, θ : R3`. -/
noncomputable def farFieldKernelBound3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
    ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖

theorem farFieldKernelBound3D_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    0 ≤ farFieldKernelBound3D k hX hR hXsub η := by
  unfold farFieldKernelBound3D; positivity

theorem norm_farFieldAmplitude3D_le (k : ℝ) (ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    ‖farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖ := by
  unfold farFieldAmplitude3D
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((η : L2R 3) y * u y)‖ ≤ ∫ y in X, ‖(η : L2R 3) y * (u y - (0 : LInfR3 X) y)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)] with y hy0
    rw [hy0, Pi.zero_apply, sub_zero, norm_mul]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrw, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul]
  have h2 := integral_norm_eta_mul_sub_le' hXsub η u 0
  rw [sub_zero] at h2
  calc k ^ 2 / (4 * Real.pi) * ‖∫ y in X, _‖
      ≤ k ^ 2 / (4 * Real.pi) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖ := by ring

theorem norm_farFieldKernel3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (ω θ : R3) :
    ‖farFieldKernel3D k hX hR hXsub η ω θ‖ ≤ farFieldKernelBound3D k hX hR hXsub η := by
  unfold farFieldKernel3D farFieldKernelBound3D
  exact (norm_farFieldAmplitude3D_le k ω hXsub η _).trans
    (mul_le_mul_of_nonneg_left (norm_planeWaveTotalField3D_le k hX hR hXsub η θ) (by positivity))

/-- Joint continuity of `(ω, θ) ↦ farFieldKernel3D k hX hR hXsub η ω θ` on `R3 × R3`. -/
theorem continuous_farFieldKernel3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    Continuous (fun p : R3 × R3 => farFieldKernel3D k hX hR hXsub η p.1 p.2) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  set C_ω : ℝ := k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
    ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * |k| * R
  set C_θ : ℝ := k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
    ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * |k| * R
  have hdiff_ω : ∀ ω₁ ω₂ θ : R3,
      ‖farFieldKernel3D k hX hR hXsub η ω₁ θ - farFieldKernel3D k hX hR hXsub η ω₂ θ‖ ≤
        C_ω * ‖ω₁ - ω₂‖ := fun ω₁ ω₂ θ => by
    set u := planeWaveTotalField3D k hX hR hXsub η θ
    unfold farFieldKernel3D farFieldAmplitude3D
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_fn : ∀ ω : R3, Integrable (fun y : R3 =>
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u y))
        ((volume : Measure R3).restrict X) := fun ω => by
      have hρ := (integrable_eta_mul_u_X hXfin η u).1
      have hcont : Continuous (fun y : R3 =>
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).neg)
      refine hρ.norm.mono' (hcont.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
        have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) =
            ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrw, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, one_mul]
    rw [← integral_sub (hint_fn ω₁) (hint_fn ω₂)]
    have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
        ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) * ((η : L2R 3) y * u y) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ))) * ((η : L2R 3) y * u y)‖ ≤
          (|k| * R * ‖ω₁ - ω₂‖) * ‖(η : L2R 3) y * (u y - (0 : LInfR3 X) y)‖ := by
      filter_upwards [ae_restrict_mem hX, Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)]
        with y hy hy0
      rw [hy0, Pi.zero_apply, sub_zero, ← sub_mul, norm_mul]
      have hxR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
      have hexp_diff :
          ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) -
              Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ)))‖ ≤
            |k| * R * ‖ω₁ - ω₂‖ := by
        have h1 := norm_planeWaveFun_sub_dir_le (-k) ω₁ ω₂ hxR
        unfold planeWaveFun at h1
        have hr1 : Complex.I * ((-k : ℝ) : ℂ) * (⟪y, ω₁⟫ : ℂ) =
            -(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ)) := by push_cast; ring
        have hr2 : Complex.I * ((-k : ℝ) : ℂ) * (⟪y, ω₂⟫ : ℂ) =
            -(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ)) := by push_cast; ring
        rw [hr1, hr2, abs_neg] at h1
        exact h1
      exact mul_le_mul_of_nonneg_right hexp_diff (norm_nonneg _)
    have hint_dom : Integrable (fun y : R3 =>
        (|k| * R * ‖ω₁ - ω₂‖) * ‖(η : L2R 3) y * (u y - (0 : LInfR3 X) y)‖)
        ((volume : Measure R3).restrict X) := by
      refine ((integrable_eta_mul_u_X hXfin η u).1.norm.const_mul (|k| * R * ‖ω₁ - ω₂‖)).congr ?_
      filter_upwards [Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)] with y hy0
      rw [hy0, Pi.zero_apply, sub_zero]
    have hbd1 : ‖∫ y in X,
          (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) * ((η : L2R 3) y * u y) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ))) * ((η : L2R 3) y * u y))‖ ≤
        (|k| * R * ‖ω₁ - ω₂‖) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖) := by
      calc ‖∫ y in X,
              (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) * ((η : L2R 3) y * u y) -
                Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ))) * ((η : L2R 3) y * u y))‖
          ≤ ∫ y in X,
              ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) * ((η : L2R 3) y * u y) -
                Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ))) * ((η : L2R 3) y * u y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in X, (|k| * R * ‖ω₁ - ω₂‖) * ‖(η : L2R 3) y * (u y - (0 : LInfR3 X) y)‖ :=
            integral_mono_ae ((hint_fn ω₁).sub (hint_fn ω₂)).norm hint_dom hpt
        _ = (|k| * R * ‖ω₁ - ω₂‖) * ∫ y in X, ‖(η : L2R 3) y * (u y - (0 : LInfR3 X) y)‖ :=
            integral_const_mul _ _
        _ ≤ (|k| * R * ‖ω₁ - ω₂‖) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖) := by
            have h := integral_norm_eta_mul_sub_le' hXsub η u 0
            rw [sub_zero] at h
            exact mul_le_mul_of_nonneg_left h (by positivity)
    have hu_le := norm_planeWaveTotalField3D_le k hX hR hXsub η θ
    calc k ^ 2 / (4 * Real.pi) * ‖∫ y in X,
            (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₁⟫ : ℂ))) * ((η : L2R 3) y * u y) -
              Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₂⟫ : ℂ))) * ((η : L2R 3) y * u y))‖
        ≤ k ^ 2 / (4 * Real.pi) *
            ((|k| * R * ‖ω₁ - ω₂‖) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left hbd1 (by positivity)
      _ ≤ k ^ 2 / (4 * Real.pi) *
            ((|k| * R * ‖ω₁ - ω₂‖) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
              ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_le (by positivity)) (by positivity)) (by positivity)
      _ = C_ω * ‖ω₁ - ω₂‖ := by dsimp only [C_ω]; ring
  have hdiff_θ : ∀ ω θ₁ θ₂ : R3,
      ‖farFieldKernel3D k hX hR hXsub η ω θ₁ - farFieldKernel3D k hX hR hXsub η ω θ₂‖ ≤
        C_θ * ‖θ₁ - θ₂‖ := fun ω θ₁ θ₂ => by
    unfold farFieldKernel3D
    have hsub : farFieldAmplitude3D k η (planeWaveTotalField3D k hX hR hXsub η θ₁) ω -
        farFieldAmplitude3D k η (planeWaveTotalField3D k hX hR hXsub η θ₂) ω =
        farFieldAmplitude3D k η
          (planeWaveTotalField3D k hX hR hXsub η θ₁ -
            planeWaveTotalField3D k hX hR hXsub η θ₂) ω := by
      unfold farFieldAmplitude3D
      rw [← mul_sub]
      congr 1
      have hint_fn : ∀ v : LInfR3 X, Integrable (fun y : R3 =>
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * v y))
          ((volume : Measure R3).restrict X) := fun v => by
        have hρ := (integrable_eta_mul_u_X hXfin η v).1
        have hcont : Continuous (fun y : R3 =>
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))).neg)
        refine hρ.norm.mono' (hcont.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [norm_mul]
        have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
          have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) =
              ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrw, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, one_mul]
      rw [← integral_sub (hint_fn _) (hint_fn _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (planeWaveTotalField3D k hX hR hXsub η θ₁)
        (planeWaveTotalField3D k hX hR hXsub η θ₂)] with y hy
      rw [hy, Pi.sub_apply]; ring
    rw [hsub]
    have h1 := norm_farFieldAmplitude3D_le k ω hXsub η
      (planeWaveTotalField3D k hX hR hXsub η θ₁ - planeWaveTotalField3D k hX hR hXsub η θ₂)
    have hu_diff : ‖planeWaveTotalField3D k hX hR hXsub η θ₁ -
        planeWaveTotalField3D k hX hR hXsub η θ₂‖ ≤
        ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * (|k| * R * ‖θ₁ - θ₂‖) := by
      unfold planeWaveTotalField3D
      rw [← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_incidentPlaneWave_sub_dir_le k θ₁ θ₂ hX hR hXsub)
          (norm_nonneg _))
    calc ‖farFieldAmplitude3D k η
            (planeWaveTotalField3D k hX hR hXsub η θ₁ -
              planeWaveTotalField3D k hX hR hXsub η θ₂) ω‖
        ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
            ‖planeWaveTotalField3D k hX hR hXsub η θ₁ -
              planeWaveTotalField3D k hX hR hXsub η θ₂‖ := h1
      _ ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
            (‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ *
              (|k| * R * ‖θ₁ - θ₂‖)) :=
          mul_le_mul_of_nonneg_left hu_diff (by positivity)
      _ = C_θ * ‖θ₁ - θ₂‖ := by dsimp only [C_θ]; ring
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := C_ω + C_θ + 1
  have hL_pos : 0 < L := by dsimp only [L, C_ω, C_θ]; positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun p hp => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖p.1 - p₀.1‖ < ε / L := lt_of_le_of_lt (norm_fst_le (p - p₀)) hp
  have h2 : ‖p.2 - p₀.2‖ < ε / L := lt_of_le_of_lt (norm_snd_le (p - p₀)) hp
  calc ‖farFieldKernel3D k hX hR hXsub η p.1 p.2 - farFieldKernel3D k hX hR hXsub η p₀.1 p₀.2‖
      ≤ ‖farFieldKernel3D k hX hR hXsub η p.1 p.2 - farFieldKernel3D k hX hR hXsub η p₀.1 p.2‖ +
          ‖farFieldKernel3D k hX hR hXsub η p₀.1 p.2 -
            farFieldKernel3D k hX hR hXsub η p₀.1 p₀.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_ω * ‖p.1 - p₀.1‖ + C_θ * ‖p.2 - p₀.2‖ :=
        add_le_add (hdiff_ω p.1 p₀.1 p.2) (hdiff_θ p₀.1 p.2 p₀.2)
    _ ≤ C_ω * (ε / L) + C_θ * (ε / L) :=
        add_le_add (mul_le_mul_of_nonneg_left h1.le (by dsimp only [C_ω]; positivity))
          (mul_le_mul_of_nonneg_left h2.le (by dsimp only [C_θ]; positivity))
    _ = (C_ω + C_θ) * (ε / L) := by ring
    _ < L * (ε / L) := mul_lt_mul_of_pos_right (by dsimp only [L]; linarith) (div_pos hε hL_pos)
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Cauchy–Schwarz `L¹(S²) ≤ √(vol S²) · ‖g‖_{L²(S²)}` bound for `g ∈ L2S2`. -/
theorem integral_norm_le_sqrt_vol_mul_norm_L2S2 (g : L2S2) :
    ∫ θ : S2, ‖g θ‖ ∂σS2 ≤ Real.sqrt (σS2.real Set.univ) * ‖g‖ := by
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq σS2 Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (Lp.aestronglyMeasurable g).eNorm
  have hfin : σS2 Set.univ ≠ ⊤ := measure_ne_top σS2 Set.univ
  have hconst : (∫⁻ _ : S2, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂σS2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (σS2.real Set.univ)) := by
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.real_def, Real.sqrt_eq_rpow,
      one_div]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_toReal hfin]
  have hLp2 : (∫⁻ θ : S2, ‖g θ‖ₑ ^ (2 : ℝ) ∂σS2) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖g‖ := by
    have h1 : (∫⁻ θ : S2, ‖g θ‖ₑ ^ (2 : ℝ) ∂σS2) ^ (1 / 2 : ℝ) = eLpNorm (g : S2 → ℂ) 2 σS2 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable g)]; simp
    rw [h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top]
  have hle : ∫⁻ θ : S2, ‖g θ‖ₑ ∂σS2 ≤ ENNReal.ofReal (Real.sqrt (σS2.real Set.univ) * ‖g‖) := by
    calc ∫⁻ θ : S2, ‖g θ‖ₑ ∂σS2
        = ∫⁻ θ : S2, 1 * ‖g θ‖ₑ ∂σS2 := by simp
      _ ≤ (∫⁻ _ : S2, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂σS2) ^ (1 / 2 : ℝ) *
            (∫⁻ θ : S2, ‖g θ‖ₑ ^ (2 : ℝ) ∂σS2) ^ (1 / 2 : ℝ) := hHolder
      _ = ENNReal.ofReal (Real.sqrt (σS2.real Set.univ)) * ENNReal.ofReal ‖g‖ := by
          rw [hconst, hLp2]
      _ = ENNReal.ofReal (Real.sqrt (σS2.real Set.univ) * ‖g‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    (Lp.aestronglyMeasurable g).norm]
  simp_rw [ofReal_norm]
  calc (∫⁻ θ : S2, ‖g θ‖ₑ ∂σS2).toReal
      ≤ (ENNReal.ofReal (Real.sqrt (σS2.real Set.univ) * ‖g‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = Real.sqrt (σS2.real Set.univ) * ‖g‖ := ENNReal.toReal_ofReal (by positivity)

private theorem integrable_contKernel_mul_L2S2 {K : S2 → S2 → ℂ}
    (hK : Continuous (fun p : S2 × S2 => K p.1 p.2)) {M : ℝ} (hM : ∀ ω θ, ‖K ω θ‖ ≤ M)
    (g : L2S2) (ω : S2) :
    Integrable (fun θ : S2 => K ω θ * g θ) σS2 := by
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  have hK_cont : Continuous (fun θ : S2 => K ω θ) :=
    hK.comp ((continuous_const (y := ω)).prodMk continuous_id)
  refine (hg1.norm.const_mul M).mono'
    (hK_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun θ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ω θ) (norm_nonneg _)

private theorem continuous_contKernelOp_L2S2 {K : S2 → S2 → ℂ}
    (hK : Continuous (fun p : S2 × S2 => K p.1 p.2)) {M : ℝ} (hM : ∀ ω θ, ‖K ω θ‖ ≤ M)
    (g : L2S2) :
    Continuous (fun ω : S2 => ∫ θ : S2, K ω θ * g θ ∂σS2) := by
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun θ : S2 => M * ‖g θ‖)
    (fun ω => (integrable_contKernel_mul_L2S2 hK hM g ω).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun θ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ω θ) (norm_nonneg _))
    (hg1.norm.const_mul M)
    (Eventually.of_forall fun θ =>
      (hK.comp (continuous_id.prodMk (continuous_const (y := θ)))).mul continuous_const)

private theorem norm_contKernelOp_L2S2_le {K : S2 → S2 → ℂ}
    (hK : Continuous (fun p : S2 × S2 => K p.1 p.2)) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ ω θ, ‖K ω θ‖ ≤ M) (g : L2S2) (ω : S2) :
    ‖∫ θ : S2, K ω θ * g θ ∂σS2‖ ≤ M * Real.sqrt (σS2.real Set.univ) * ‖g‖ := by
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  calc ‖∫ θ : S2, K ω θ * g θ ∂σS2‖
      ≤ ∫ θ : S2, ‖K ω θ * g θ‖ ∂σS2 := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : S2, M * ‖g θ‖ ∂σS2 :=
        integral_mono (integrable_contKernel_mul_L2S2 hK hM g ω).norm
          (hg1.norm.const_mul M) fun θ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ω θ) (norm_nonneg _)
    _ = M * ∫ θ : S2, ‖g θ‖ ∂σS2 := integral_const_mul _ _
    _ ≤ M * (Real.sqrt (σS2.real Set.univ) * ‖g‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_vol_mul_norm_L2S2 g) hM_nn
    _ = M * Real.sqrt (σS2.real Set.univ) * ‖g‖ := by ring

/-- Pointwise far-field integral operator `(F g)(ω) = ∫_{S²} A_∞(ω; θ) g(θ) dσ(θ)`. -/
noncomputable def farFieldOpRaw3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) (ω : S2) : ℂ :=
  ∫ θ : S2, farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3) * g θ ∂σS2

private theorem continuous_comp_S2 {K : R3 → R3 → ℂ}
    (hK : Continuous (fun p : R3 × R3 => K p.1 p.2)) :
    Continuous (fun p : S2 × S2 => K (p.1 : R3) (p.2 : R3)) :=
  hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

private theorem continuous_farFieldKernel3D_S2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    Continuous (fun p : S2 × S2 => farFieldKernel3D k hX hR hXsub η (p.1 : R3) (p.2 : R3)) :=
  continuous_comp_S2 (continuous_farFieldKernel3D k hX hR hXsub η)

private theorem integrable_farFieldKernel_mul_L2S2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) (ω : S2) :
    Integrable (fun θ : S2 => farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3) * g θ) σS2 :=
  integrable_contKernel_mul_L2S2 (continuous_farFieldKernel3D_S2 k hX hR hXsub η)
    (fun ω' θ' => norm_farFieldKernel3D_le k hX hR hXsub η (ω' : R3) (θ' : R3)) g ω

theorem continuous_farFieldOpRaw3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) :
    Continuous (farFieldOpRaw3D k hX hR hXsub η g) :=
  continuous_contKernelOp_L2S2 (continuous_farFieldKernel3D_S2 k hX hR hXsub η)
    (fun ω' θ' => norm_farFieldKernel3D_le k hX hR hXsub η (ω' : R3) (θ' : R3)) g

theorem norm_farFieldOpRaw3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) (ω : S2) :
    ‖farFieldOpRaw3D k hX hR hXsub η g ω‖ ≤
      farFieldKernelBound3D k hX hR hXsub η * Real.sqrt (σS2.real Set.univ) * ‖g‖ :=
  norm_contKernelOp_L2S2_le (continuous_farFieldKernel3D_S2 k hX hR hXsub η)
    (farFieldKernelBound3D_nonneg k hX hR hXsub η)
    (fun ω' θ' => norm_farFieldKernel3D_le k hX hR hXsub η (ω' : R3) (θ' : R3)) g ω

theorem memLp_farFieldOpRaw3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) :
    MemLp (farFieldOpRaw3D k hX hR hXsub η g) 2 σS2 :=
  MemLp.of_bound (continuous_farFieldOpRaw3D k hX hR hXsub η g).aestronglyMeasurable
    (farFieldKernelBound3D k hX hR hXsub η * Real.sqrt (σS2.real Set.univ) * ‖g‖)
    (Eventually.of_forall fun ω => norm_farFieldOpRaw3D_le k hX hR hXsub η g ω)

/-- **The Nonlinear 3D Far-Field Operator `F : L²(S²) →L[ℂ] L²(S²)`:**
`(F g)(ω) = ∫_{S²} A_∞(ω; θ) g(θ) dσ(θ)`. -/
noncomputable def farFieldOp3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : L2S2 →L[ℂ] L2S2 :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_farFieldOpRaw3D k hX hR hXsub η g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(memLp_farFieldOpRaw3D k hX hR hXsub η (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_farFieldOpRaw3D k hX hR hXsub η g₁).toLp _)
            ((memLp_farFieldOpRaw3D k hX hR hXsub η g₂).toLp _),
          (memLp_farFieldOpRaw3D k hX hR hXsub η g₁).coeFn_toLp,
          (memLp_farFieldOpRaw3D k hX hR hXsub η g₂).coeFn_toLp] with ω h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        unfold farFieldOpRaw3D
        rw [← integral_add (integrable_farFieldKernel_mul_L2S2 k hX hR hXsub η g₁ ω)
          (integrable_farFieldKernel_mul_L2S2 k hX hR hXsub η g₂ ω)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with θ hθ
        rw [hθ, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(memLp_farFieldOpRaw3D k hX hR hXsub η (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_farFieldOpRaw3D k hX hR hXsub η g).toLp _),
          (memLp_farFieldOpRaw3D k hX hR hXsub η g).coeFn_toLp] with ω hcg hsm hg
        rw [hcg, RingHom.id_apply, hsm, Pi.smul_apply, hg, smul_eq_mul]
        unfold farFieldOpRaw3D
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with θ hθ
        rw [hθ, Pi.smul_apply, smul_eq_mul]; ring }
    (farFieldKernelBound3D k hX hR hXsub η * σS2.real Set.univ)
    (fun g => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h2 : eLpNorm (farFieldOpRaw3D k hX hR hXsub η g) 2 σS2 ≤
          σS2 Set.univ ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (farFieldKernelBound3D k hX hR hXsub η *
              Real.sqrt (σS2.real Set.univ) * ‖g‖) := by
        have hraw := eLpNorm_le_of_ae_bound (p := 2) (μ := σS2)
          (continuous_farFieldOpRaw3D k hX hR hXsub η g).aestronglyMeasurable
          (Eventually.of_forall fun ω => norm_farFieldOpRaw3D_le k hX hR hXsub η g ω)
        simpa only [ENNReal.toReal_ofNat, one_div] using hraw
      have hvol_sqrt : (σS2 Set.univ ^ (1 / 2 : ℝ)).toReal = Real.sqrt (σS2.real Set.univ) := by
        rw [Measure.real_def, Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow, one_div]
      rw [Lp.norm_toLp]
      calc (eLpNorm (farFieldOpRaw3D k hX hR hXsub η g) 2 σS2).toReal
          ≤ (σS2 Set.univ ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (farFieldKernelBound3D k hX hR hXsub η *
                Real.sqrt (σS2.real Set.univ) * ‖g‖)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top σS2 _))
              ENNReal.ofReal_ne_top) h2
        _ = Real.sqrt (σS2.real Set.univ) *
              (farFieldKernelBound3D k hX hR hXsub η * Real.sqrt (σS2.real Set.univ) * ‖g‖) := by
            rw [ENNReal.toReal_mul, hvol_sqrt, ENNReal.toReal_ofReal (by
              have := farFieldKernelBound3D_nonneg k hX hR hXsub η; positivity)]
        _ = farFieldKernelBound3D k hX hR hXsub η *
              (Real.sqrt (σS2.real Set.univ) * Real.sqrt (σS2.real Set.univ)) * ‖g‖ := by ring
        _ = farFieldKernelBound3D k hX hR hXsub η * σS2.real Set.univ * ‖g‖ := by
            rw [Real.mul_self_sqrt (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)])

theorem farFieldOp3D_apply_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g : L2S2) :
    (farFieldOp3D k hX hR hXsub η g : S2 → ℂ) =ᵐ[σS2] farFieldOpRaw3D k hX hR hXsub η g :=
  (memLp_farFieldOpRaw3D k hX hR hXsub η g).coeFn_toLp

theorem norm_farFieldOp3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    ‖farFieldOp3D k hX hR hXsub η‖ ≤
      farFieldKernelBound3D k hX hR hXsub η * σS2.real Set.univ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (farFieldKernelBound3D_nonneg k hX hR hXsub η) ENNReal.toReal_nonneg) _

private theorem integrable_L2S2_smul_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : S2 → E} (hF : Continuous F) {M : ℝ}
    (hM : ∀ θ : S2, ‖F θ‖ ≤ M) (g : L2S2) :
    Integrable (fun θ : S2 => g θ • F θ) σS2 := by
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  refine (hg1.norm.const_mul M).mono'
    ((Lp.aestronglyMeasurable g).smul hF.aestronglyMeasurable)
    (Eventually.of_forall fun θ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM θ) (norm_nonneg _)

/-- **The Nonlinear 3D Scattering Matrix `S : L²(S²) →L[ℂ] L²(S²)`:**
$$S = I + \frac{i k}{2\pi} F.$$ -/
noncomputable def scatteringMatrix3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : L2S2 →L[ℂ] L2S2 :=
  (1 : L2S2 →L[ℂ] L2S2) +
    (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) • farFieldOp3D k hX hR hXsub η

/-- **The Nonlinear Herglotz Total Wavefield `H_g ∈ L^∞(X)`:**
defined directly as the Banach-space Bochner integral
$$H_g := \int_{\theta \in S^2} g(\theta) \cdot u_\theta \, d\sigma(\theta) \in L^\infty(X),$$
where `u_θ = (1 - G_{k,0} η)⁻¹ e^{i k ⟨·, θ⟩}` is the nonlinear total field for incident
direction `θ`. -/
noncomputable def herglotzWavefield3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : L2S2 →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        ∫ θ : S2, g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3) ∂σS2
      map_add' := fun g₁ g₂ => by
        have hint : ∀ g : L2S2, Integrable
            (fun θ : S2 => g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3)) σS2 := fun g =>
          integrable_L2S2_smul_continuous
            ((continuous_planeWaveTotalField3D k hX hR hXsub η).comp continuous_subtype_val)
            (fun θ => norm_planeWaveTotalField3D_le k hX hR hXsub η (θ : R3)) g
        rw [← integral_add (hint g₁) (hint g₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with θ hθ
        rw [hθ, Pi.add_apply, add_smul]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with θ hθ
        rw [hθ, Pi.smul_apply, smul_eq_mul, mul_smul] }
    (‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * Real.sqrt (σS2.real Set.univ))
    (fun g => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
      have hint : Integrable
          (fun θ : S2 => g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3)) σS2 :=
        integrable_L2S2_smul_continuous
          ((continuous_planeWaveTotalField3D k hX hR hXsub η).comp continuous_subtype_val)
          (fun θ => norm_planeWaveTotalField3D_le k hX hR hXsub η (θ : R3)) g
      calc ‖∫ θ : S2, g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3) ∂σS2‖
          ≤ ∫ θ : S2, ‖g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3)‖ ∂σS2 :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ θ : S2, ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * ‖g θ‖ ∂σS2 :=
            integral_mono hint.norm (hg1.norm.const_mul _) fun θ => by
              rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right (norm_planeWaveTotalField3D_le k hX hR hXsub η _)
                (norm_nonneg _)
        _ = ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ * ∫ θ : S2, ‖g θ‖ ∂σS2 :=
            integral_const_mul _ _
        _ ≤ ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ *
              (Real.sqrt (σS2.real Set.univ) * ‖g‖) :=
            mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_vol_mul_norm_L2S2 g) (norm_nonneg _)
        _ = ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ *
              Real.sqrt (σS2.real Set.univ) * ‖g‖ := by ring)

/-- The nonlinear Herglotz total wavefield `H_g` solves the undamped 3D Lippmann–Schwinger
equation `H_g - G_{k,0} η H_g = v_g`, where `v_g = ∫_{S²} g(θ) e^{i k ⟨·, θ⟩} dσ(θ)` is the
incident Herglotz wave function. -/
theorem herglotzWavefield3D_lippmannSchwinger (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g : L2S2) :
    herglotzWavefield3D k hX hR hXsub η g -
        helmholtzVolumeBilin k hX hR hXsub η (herglotzWavefield3D k hX hR hXsub η g) =
      ∫ θ : S2, g θ • incidentPlaneWave k (θ : R3) X ∂σS2 := by
  have hint : Integrable
      (fun θ : S2 => g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3)) σS2 :=
    integrable_L2S2_smul_continuous
      ((continuous_planeWaveTotalField3D k hX hR hXsub η).comp continuous_subtype_val)
      (fun θ => norm_planeWaveTotalField3D_le k hX hR hXsub η (θ : R3)) g
  set A : LInfR3 X →L[ℂ] LInfR3 X := 1 - helmholtzVolumeBilin k hX hR hXsub η
  have h1 : A (herglotzWavefield3D k hX hR hXsub η g) =
      herglotzWavefield3D k hX hR hXsub η g -
        helmholtzVolumeBilin k hX hR hXsub η (herglotzWavefield3D k hX hR hXsub η g) := by
    dsimp only [A]; rw [sub_apply]; rfl
  rw [← h1]
  change A (∫ θ : S2, g θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3) ∂σS2) = _
  rw [← ContinuousLinearMap.integral_comp_comm A hint]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [map_smul]
  congr 1
  dsimp only [A]; rw [sub_apply]
  exact planeWaveTotalField3D_lippmannSchwinger k hX hR hXsub hunit (θ : R3)

/-- Sesquilinear absorption pairing `B_abs(u, v) = ∫_X (Im η(y)) conj(u y) v y dy` on `L^∞(X)`. -/
private noncomputable def absorptionPairing3D {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u v : LInfR3 X) : ℂ :=
  ∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u y) * v y

private theorem integrable_absorptionPairing3D {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u v : LInfR3 X) :
    Integrable (fun y : R3 => (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u y) * v y)
      ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η v).1
  refine (hρ.norm.const_mul ‖u‖).mono'
    ((((Complex.ofRealCLM.continuous.comp Complex.continuous_im).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (η : L2R 3)).restrict).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))).mul
      (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [ae_norm_le_LInfR3' u] with y hy
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  have him_le : |((η : L2R 3) y).im| ≤ ‖(η : L2R 3) y‖ := Complex.abs_im_le_norm _
  calc |((η : L2R 3) y).im| * ‖u y‖ * ‖v y‖
      ≤ ‖(η : L2R 3) y‖ * ‖u‖ * ‖v y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul him_le hy (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u‖ * ‖(η : L2R 3) y * v y‖ := by rw [norm_mul]; ring

private theorem norm_absorptionPairing3D_le {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u v : LInfR3 X) :
    ‖absorptionPairing3D η u v‖ ≤ Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖ * ‖v‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  unfold absorptionPairing3D
  have hint_dom : Integrable (fun y : R3 => ‖u‖ * ‖(η : L2R 3) y * (v y - (0 : LInfR3 X) y)‖)
      ((volume : Measure R3).restrict X) := by
    refine ((integrable_eta_mul_u_X hXfin η v).1.norm.const_mul ‖u‖).congr ?_
    filter_upwards [Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)] with y hy0
    rw [hy0, Pi.zero_apply, sub_zero]
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u y) * v y‖ ≤
        ‖u‖ * ‖(η : L2R 3) y * (v y - (0 : LInfR3 X) y)‖ := by
    filter_upwards [ae_norm_le_LInfR3' u,
      Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)] with y hy hy0
    rw [hy0, Pi.zero_apply, sub_zero, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj]
    have him_le : |((η : L2R 3) y).im| ≤ ‖(η : L2R 3) y‖ := Complex.abs_im_le_norm _
    calc |((η : L2R 3) y).im| * ‖u y‖ * ‖v y‖
        ≤ ‖(η : L2R 3) y‖ * ‖u‖ * ‖v y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul him_le hy (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖u‖ * ‖(η : L2R 3) y * v y‖ := by rw [norm_mul]; ring
  calc ‖∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u y) * v y‖
      ≤ ∫ y in X, ‖(((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u y) * v y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, ‖u‖ * ‖(η : L2R 3) y * (v y - (0 : LInfR3 X) y)‖ :=
        integral_mono_ae (integrable_absorptionPairing3D hXsub η u v).norm hint_dom hpt
    _ = ‖u‖ * ∫ y in X, ‖(η : L2R 3) y * (v y - (0 : LInfR3 X) y)‖ := integral_const_mul _ _
    _ ≤ ‖u‖ * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖v‖) := by
        have h := integral_norm_eta_mul_sub_le' hXsub η v 0
        rw [sub_zero] at h
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖ * ‖v‖ := by ring

/-- Functional-analytic expansion of `absorptionPairing3D η (H_g) (H_h)` as an iterated sphere
integral via `ContinuousLinearMap.integral_comp_comm` (ZERO joint `(y, θ)` measurability!). -/
private theorem absorptionPairing3D_herglotz (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (g h : L2S2) :
    absorptionPairing3D η (herglotzWavefield3D k hX hR hXsub η g)
        (herglotzWavefield3D k hX hR hXsub η h) =
      ∫ θ₂ : S2, ∫ θ₁ : S2,
        starRingEnd ℂ (g θ₂) * h θ₁ *
          absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
            (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3)) ∂σS2 ∂σS2 := by
  have hint_herg : ∀ f : L2S2, Integrable
      (fun θ : S2 => f θ • planeWaveTotalField3D k hX hR hXsub η (θ : R3)) σS2 := fun f =>
    integrable_L2S2_smul_continuous
      ((continuous_planeWaveTotalField3D k hX hR hXsub η).comp continuous_subtype_val)
      (fun θ => norm_planeWaveTotalField3D_le k hX hR hXsub η (θ : R3)) f
  -- Right linear functional `L_right u : LInfR3 X →L[ℂ] ℂ`
  let L_right : LInfR3 X → (LInfR3 X →L[ℂ] ℂ) := fun u =>
    LinearMap.mkContinuous
      { toFun := fun v => absorptionPairing3D η u v
        map_add' := fun v₁ v₂ => by
          unfold absorptionPairing3D
          rw [← integral_add (integrable_absorptionPairing3D hXsub η u v₁)
            (integrable_absorptionPairing3D hXsub η u v₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add v₁ v₂] with y hy
          rw [hy, Pi.add_apply]; ring
        map_smul' := fun c v => by
          unfold absorptionPairing3D
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c v] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
      (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖)
      (fun v => norm_absorptionPairing3D_le hXsub η u v)
  -- Left conjugate-linear (`ℝ`-CLM) functional `L_left v : LInfR3 X →L[ℝ] ℂ`
  let L_left : LInfR3 X → (LInfR3 X →L[ℝ] ℂ) := fun v =>
    LinearMap.mkContinuous
      { toFun := fun u => absorptionPairing3D η u v
        map_add' := fun u₁ u₂ => by
          unfold absorptionPairing3D
          rw [← integral_add (integrable_absorptionPairing3D hXsub η u₁ v)
            (integrable_absorptionPairing3D hXsub η u₂ v)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
          rw [hy, Pi.add_apply, map_add]; ring
        map_smul' := fun r u => by
          unfold absorptionPairing3D
          rw [RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul r u] with y hy
          rw [hy, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring }
      (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖v‖)
      (fun u => by
        change ‖absorptionPairing3D η u v‖ ≤ _
        have h := norm_absorptionPairing3D_le hXsub η u v
        linarith only [h])
  have hL_left_smul : ∀ (v u : LInfR3 X) (c : ℂ),
      L_left v (c • u) = starRingEnd ℂ c * L_left v u := fun v u c => by
    change absorptionPairing3D η (c • u) v = starRingEnd ℂ c * absorptionPairing3D η u v
    unfold absorptionPairing3D
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  -- Step 1: Pull `L_left (H_h)` inside `H_g = ∫ θ₂, g θ₂ • u_{θ₂}`!
  have hstep1 : absorptionPairing3D η (herglotzWavefield3D k hX hR hXsub η g)
        (herglotzWavefield3D k hX hR hXsub η h) =
      ∫ θ₂ : S2, starRingEnd ℂ (g θ₂) *
        absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
          (herglotzWavefield3D k hX hR hXsub η h) ∂σS2 := by
    change L_left (herglotzWavefield3D k hX hR hXsub η h)
      (∫ θ₂ : S2, g θ₂ • planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3) ∂σS2) = _
    rw [← ContinuousLinearMap.integral_comp_comm
      (L_left (herglotzWavefield3D k hX hR hXsub η h)) (hint_herg g)]
    refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
    exact hL_left_smul _ _ _
  -- Step 2: Inside each `θ₂`, pull `L_right (u_{θ₂})` inside `H_h = ∫ θ₁, h θ₁ • u_{θ₁}`!
  rw [hstep1]
  refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
  have hstep2 : absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
        (herglotzWavefield3D k hX hR hXsub η h) =
      ∫ θ₁ : S2, h θ₁ *
        absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
          (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3)) ∂σS2 := by
    change L_right (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
      (∫ θ₁ : S2, h θ₁ • planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3) ∂σS2) = _
    rw [← ContinuousLinearMap.integral_comp_comm
      (L_right (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))) (hint_herg h)]
    refine integral_congr_ae (Eventually.of_forall fun θ₁ => ?_)
    dsimp only
    rw [map_smul, smul_eq_mul]; rfl
  dsimp only
  rw [hstep2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)

/-- Opaque-kernel Fubini identity for `L²(S²)` integral operators: proves exact iterated sphere
integral formulas for `⟪g, F h⟫`, `⟪F g, h⟫`, and `⟪F g, F h⟫` together with their integrability,
without unfolding `farFieldKernel3D` inside `isDefEq`. -/
private theorem contKernelOp_energy_combine {K : S2 → S2 → ℂ}
    (hK : Continuous (fun p : S2 × S2 => K p.1 p.2)) {M_A : ℝ} (hM_nn : 0 ≤ M_A)
    (hM : ∀ ω θ, ‖K ω θ‖ ≤ M_A) {F : L2S2 →L[ℂ] L2S2}
    (hF : ∀ g : L2S2, (F g : S2 → ℂ) =ᵐ[σS2] fun ω => ∫ θ : S2, K ω θ * g θ ∂σS2)
    (c d : ℂ) (g h : L2S2) (B : S2 → S2 → ℂ)
    (hrel : ∀ θ₂ θ₁ : S2,
      c * (K θ₂ θ₁ - starRingEnd ℂ (K θ₁ θ₂)) +
        d * (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2) = B θ₂ θ₁) :
    c * (inner ℂ g (F h) - inner ℂ (F g) h) + d * inner ℂ (F g) (F h) =
      ∫ θ₂ : S2, ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * B θ₂ θ₁ ∂σS2 ∂σS2 := by
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  have hh1 : Integrable (h : S2 → ℂ) σS2 := (Lp.memLp h).integrable (by norm_num)
  -- (1) `inner ℂ g (F h)`
  have hgF : inner ℂ g (F h) =
      ∫ θ₂ : S2, ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁ ∂σS2 ∂σS2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF h] with θ₂ hF2
    rw [hF2, RCLike.inner_apply, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
  -- (2) `inner ℂ (F g) h` via Fubini
  have hFg : inner ℂ (F g) h =
      ∫ θ₂ : S2, ∫ θ₁ : S2,
        starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂) ∂σS2 ∂σS2 := by
    rw [L2.inner_def]
    have hae1 : (fun θ₁ : S2 => inner ℂ ((F g : S2 → ℂ) θ₁) (h θ₁)) =ᵐ[σS2]
        fun θ₁ : S2 => ∫ θ₂ : S2,
          starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂) ∂σS2 := by
      filter_upwards [hF g] with θ₁ hF1
      rw [hF1, RCLike.inner_apply, conj_integral (integrable_contKernel_mul_L2S2 hK hM g θ₁),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ₂ => by dsimp only; rw [map_mul]; ring)
    rw [integral_congr_ae hae1]
    have hint_prod : Integrable (Function.uncurry fun θ₁ θ₂ : S2 =>
        starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂)) (σS2.prod σS2) := by
      have hdom : Integrable (fun p : S2 × S2 => M_A * (‖h p.1‖ * ‖g p.2‖)) (σS2.prod σS2) :=
        (hh1.norm.mul_prod hg1.norm).const_mul M_A
      have hmble : AEStronglyMeasurable (fun p : S2 × S2 =>
          starRingEnd ℂ (g p.2) * h p.1 * starRingEnd ℂ (K p.1 p.2)) (σS2.prod σS2) :=
        (((Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable g)).comp_snd).mul
          ((Lp.aestronglyMeasurable h).comp_fst)).mul
          (Complex.conjCLE.continuous.comp hK).aestronglyMeasurable
      refine hdom.mono' hmble (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      calc ‖g p.2‖ * ‖h p.1‖ * ‖K p.1 p.2‖
          ≤ ‖g p.2‖ * ‖h p.1‖ * M_A := mul_le_mul_of_nonneg_left (hM p.1 p.2) (by positivity)
        _ = M_A * (‖h p.1‖ * ‖g p.2‖) := by ring
    exact integral_integral_swap hint_prod
  -- (3) `inner ℂ (F g) (F h)` via two Fubini swaps
  have hFF : inner ℂ (F g) (F h) =
      ∫ θ₂ : S2, ∫ θ₁ : S2,
        starRingEnd ℂ (g θ₂) * h θ₁ *
          (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2) ∂σS2 ∂σS2 := by
    rw [L2.inner_def]
    have hae_ω : (fun ω : S2 => inner ℂ ((F g : S2 → ℂ) ω) ((F h : S2 → ℂ) ω)) =ᵐ[σS2]
        fun ω : S2 => ∫ θ₂ : S2, ∫ θ₁ : S2,
          starRingEnd ℂ (g θ₂) * h θ₁ * (starRingEnd ℂ (K ω θ₂) * K ω θ₁) ∂σS2 ∂σS2 := by
      filter_upwards [hF g, hF h] with ω hFgω hFhω
      rw [hFgω, hFhω, RCLike.inner_apply,
        conj_integral (integrable_contKernel_mul_L2S2 hK hM g ω), mul_comm, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; rw [map_mul]; ring)
    rw [integral_congr_ae hae_ω]
    have hint_ω_θ₂ : Integrable (Function.uncurry fun ω θ₂ : S2 =>
        ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * (starRingEnd ℂ (K ω θ₂) * K ω θ₁) ∂σS2)
        (σS2.prod σS2) := by
      have hdom : Integrable (fun p : S2 × S2 =>
          (M_A ^ 2 * Real.sqrt (σS2.real Set.univ) * ‖h‖) * (1 * ‖g p.2‖)) (σS2.prod σS2) :=
        ((integrable_const (1 : ℝ)).mul_prod hg1.norm).const_mul _
      have heq_f : (fun p : S2 × S2 =>
          ∫ θ₁ : S2, starRingEnd ℂ (g p.2) * h θ₁ * (starRingEnd ℂ (K p.1 p.2) * K p.1 θ₁) ∂σS2) =
          fun p : S2 × S2 =>
            (starRingEnd ℂ (g p.2) * starRingEnd ℂ (K p.1 p.2)) *
              (∫ θ₁ : S2, K p.1 θ₁ * h θ₁ ∂σS2) := funext fun p => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
      have hmble : AEStronglyMeasurable (Function.uncurry fun ω θ₂ : S2 =>
          ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * (starRingEnd ℂ (K ω θ₂) * K ω θ₁) ∂σS2)
          (σS2.prod σS2) := by
        have hmble' : AEStronglyMeasurable (fun p : S2 × S2 =>
            ∫ θ₁ : S2, starRingEnd ℂ (g p.2) * h θ₁ *
              (starRingEnd ℂ (K p.1 p.2) * K p.1 θ₁) ∂σS2) (σS2.prod σS2) := by
          rw [heq_f]
          exact (((Complex.conjCLE.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable g)).comp_snd).mul
            (Complex.conjCLE.continuous.comp hK).aestronglyMeasurable).mul
            ((continuous_contKernelOp_L2S2 hK hM h).comp continuous_fst).aestronglyMeasurable
        exact hmble'
      refine hdom.mono' hmble (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [congrFun heq_f p, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      calc ‖g p.2‖ * ‖K p.1 p.2‖ * ‖∫ θ₁ : S2, K p.1 θ₁ * h θ₁ ∂σS2‖
          ≤ ‖g p.2‖ * M_A * (M_A * Real.sqrt (σS2.real Set.univ) * ‖h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hM p.1 p.2) (norm_nonneg _))
              (norm_contKernelOp_L2S2_le hK hM_nn hM h p.1) (norm_nonneg _) (by positivity)
        _ = (M_A ^ 2 * Real.sqrt (σS2.real Set.univ) * ‖h‖) * (1 * ‖g p.2‖) := by ring
    rw [integral_integral_swap hint_ω_θ₂]
    refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
    dsimp only
    have hint_ω_θ₁ : Integrable (Function.uncurry fun ω θ₁ : S2 =>
        starRingEnd ℂ (g θ₂) * h θ₁ * (starRingEnd ℂ (K ω θ₂) * K ω θ₁)) (σS2.prod σS2) := by
      have hdom : Integrable (fun p : S2 × S2 =>
          (‖g θ₂‖ * M_A ^ 2) * (1 * ‖h p.2‖)) (σS2.prod σS2) :=
        ((integrable_const (1 : ℝ)).mul_prod hh1.norm).const_mul _
      have hK1 : Continuous (fun p : S2 × S2 => starRingEnd ℂ (K p.1 θ₂)) :=
        Complex.conjCLE.continuous.comp
          (hK.comp (continuous_fst.prodMk (continuous_const (y := θ₂))))
      have hmble : AEStronglyMeasurable (Function.uncurry fun ω θ₁ : S2 =>
          starRingEnd ℂ (g θ₂) * h θ₁ * (starRingEnd ℂ (K ω θ₂) * K ω θ₁)) (σS2.prod σS2) :=
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable h).comp_snd).mul
          (hK1.aestronglyMeasurable.mul hK.aestronglyMeasurable)
      refine hdom.mono' hmble (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      calc ‖g θ₂‖ * ‖h p.2‖ * (‖K p.1 θ₂‖ * ‖K p.1 p.2‖)
          ≤ ‖g θ₂‖ * ‖h p.2‖ * (M_A * M_A) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hM p.1 θ₂) (hM p.1 p.2) (norm_nonneg _) hM_nn)
              (by positivity)
        _ = (‖g θ₂‖ * M_A ^ 2) * (1 * ‖h p.2‖) := by ring
    rw [integral_integral_swap hint_ω_θ₁]
    refine integral_congr_ae (Eventually.of_forall fun θ₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
  -- (4) Integrability of the three outer integrands and point-by-point combination
  have hint_gF_out : Integrable (fun θ₂ : S2 =>
      ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁ ∂σS2) σS2 := by
    have hae : (fun θ₂ : S2 => ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁ ∂σS2) =ᵐ[σS2]
        fun θ₂ : S2 => inner ℂ (g θ₂) ((F h : S2 → ℂ) θ₂) := by
      filter_upwards [hF h] with θ₂ hF2
      rw [hF2, RCLike.inner_apply, mul_comm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
    exact (L2.integrable_inner g (F h)).congr hae.symm
  have hK_adj_cont : Continuous (fun p : S2 × S2 => starRingEnd ℂ (K p.2 p.1)) :=
    Complex.conjCLE.continuous.comp (hK.comp continuous_swap)
  have hM_adj : ∀ ω θ : S2, ‖starRingEnd ℂ (K θ ω)‖ ≤ M_A := fun ω θ => by
    rw [Complex.norm_conj]; exact hM θ ω
  have hint_Fg_out : Integrable (fun θ₂ : S2 =>
      ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂) ∂σS2) σS2 := by
    have hcont_int : Continuous (fun θ₂ : S2 => ∫ θ₁ : S2, starRingEnd ℂ (K θ₁ θ₂) * h θ₁ ∂σS2) :=
      continuous_contKernelOp_L2S2 hK_adj_cont hM_adj h
    have heq : (fun θ₂ : S2 => ∫ θ₁ : S2,
          starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂) ∂σS2) =
        fun θ₂ : S2 => starRingEnd ℂ (g θ₂) * ∫ θ₁ : S2, starRingEnd ℂ (K θ₁ θ₂) * h θ₁ ∂σS2 :=
      funext fun θ₂ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
    rw [heq]
    refine (hg1.norm.const_mul (M_A * Real.sqrt (σS2.real Set.univ) * ‖h‖)).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)).mul hcont_int.aestronglyMeasurable)
      (Eventually.of_forall fun θ₂ => ?_)
    rw [norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_contKernelOp_L2S2_le hK_adj_cont hM_nn hM_adj h θ₂) (norm_nonneg _)
  have hK_gram_cont : Continuous (fun p : S2 × S2 =>
      ∫ ω : S2, starRingEnd ℂ (K ω p.1) * K ω p.2 ∂σS2) :=
    MeasureTheory.continuous_of_dominated (bound := fun _ : S2 => M_A ^ 2)
      (fun p => ((Complex.conjCLE.continuous.comp
        (hK.comp (continuous_id.prodMk (continuous_const (y := p.1))))).mul
        (hK.comp (continuous_id.prodMk (continuous_const (y := p.2))))).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun ω => by
        rw [norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul (hM ω p.1) (hM ω p.2) (norm_nonneg _) hM_nn)
      (integrable_const (M_A ^ 2))
      (Eventually.of_forall fun ω =>
        (Complex.conjCLE.continuous.comp
          (hK.comp ((continuous_const (y := ω)).prodMk continuous_fst))).mul
          (hK.comp ((continuous_const (y := ω)).prodMk continuous_snd)))
  have hK_gram_bd : ∀ θ₂ θ₁ : S2,
      ‖∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2‖ ≤ M_A ^ 2 * σS2.real Set.univ := by
    intro θ₂ θ₁
    have hcont_ω : Continuous (fun ω : S2 => starRingEnd ℂ (K ω θ₂) * K ω θ₁) :=
      (Complex.conjCLE.continuous.comp
        (hK.comp (continuous_id.prodMk (continuous_const (y := θ₂))))).mul
        (hK.comp (continuous_id.prodMk (continuous_const (y := θ₁))))
    calc ‖∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2‖
        ≤ ∫ ω : S2, ‖starRingEnd ℂ (K ω θ₂) * K ω θ₁‖ ∂σS2 := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : S2, M_A ^ 2 ∂σS2 :=
          integral_mono ((integrable_const (M_A ^ 2)).mono' hcont_ω.norm.aestronglyMeasurable
            (Eventually.of_forall fun ω => by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_conj, sq]
              exact mul_le_mul (hM ω θ₂) (hM ω θ₁) (norm_nonneg _) hM_nn))
            (integrable_const _) fun ω => by
              rw [norm_mul, Complex.norm_conj, sq]
              exact mul_le_mul (hM ω θ₂) (hM ω θ₁) (norm_nonneg _) hM_nn
      _ = σS2.real Set.univ * M_A ^ 2 := by simp [Measure.real_def]
      _ = M_A ^ 2 * σS2.real Set.univ := mul_comm _ _
  have hint_FF_out : Integrable (fun θ₂ : S2 =>
      ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ *
        (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2) ∂σS2) σS2 := by
    have hcont_int := continuous_contKernelOp_L2S2 hK_gram_cont hK_gram_bd h
    have heq : (fun θ₂ : S2 => ∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ *
          (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2) ∂σS2) =
        fun θ₂ : S2 => starRingEnd ℂ (g θ₂) *
          ∫ θ₁ : S2, (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2) * h θ₁ ∂σS2 :=
      funext fun θ₂ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
    rw [heq]
    refine (hg1.norm.const_mul
      ((M_A ^ 2 * σS2.real Set.univ) * Real.sqrt (σS2.real Set.univ) * ‖h‖)).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)).mul hcont_int.aestronglyMeasurable)
      (Eventually.of_forall fun θ₂ => ?_)
    rw [norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_contKernelOp_L2S2_le hK_gram_cont (by positivity) hK_gram_bd h θ₂) (norm_nonneg _)
  -- Combine outer and inner integrals
  have hsub_out : Integrable (fun θ₂ : S2 =>
      c * ((∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁ ∂σS2) -
        (∫ θ₁ : S2, starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂) ∂σS2))) σS2 :=
    (hint_gF_out.sub hint_Fg_out).const_mul c
  rw [hgF, hFg, hFF, ← integral_sub hint_gF_out hint_Fg_out, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hsub_out (hint_FF_out.const_mul d)]
  refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
  dsimp only
  have hint1 : Integrable (fun θ₁ : S2 => starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁) σS2 := by
    have h1 := (integrable_contKernel_mul_L2S2 hK hM h θ₂).const_mul (starRingEnd ℂ (g θ₂))
    refine h1.congr (Eventually.of_forall fun θ₁ => by dsimp only; ring)
  have hint2 : Integrable (fun θ₁ : S2 =>
      starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂)) σS2 := by
    have h1 := (integrable_contKernel_mul_L2S2 hK_adj_cont hM_adj h θ₂).const_mul
      (starRingEnd ℂ (g θ₂))
    refine h1.congr (Eventually.of_forall fun θ₁ => by dsimp only; ring)
  have hint3 : Integrable (fun θ₁ : S2 =>
      starRingEnd ℂ (g θ₂) * h θ₁ * (∫ ω : S2, starRingEnd ℂ (K ω θ₂) * K ω θ₁ ∂σS2)) σS2 := by
    have h1 := (integrable_contKernel_mul_L2S2 hK_gram_cont hK_gram_bd h θ₂).const_mul
      (starRingEnd ℂ (g θ₂))
    refine h1.congr (Eventually.of_forall fun θ₁ => by dsimp only; ring)
  have hsub_in : Integrable (fun θ₁ : S2 =>
      c * (starRingEnd ℂ (g θ₂) * h θ₁ * K θ₂ θ₁ -
        starRingEnd ℂ (g θ₂) * h θ₁ * starRingEnd ℂ (K θ₁ θ₂))) σS2 :=
    (hint1.sub hint2).const_mul c
  rw [← integral_sub hint1 hint2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hsub_in (hint3.const_mul d)]
  refine integral_congr_ae (Eventually.of_forall fun θ₁ => ?_)
  dsimp only
  rw [← hrel θ₂ θ₁]; ring

/-- **EXACT NONLINEAR 3D HERGLOTZ ENERGY IDENTITY (`∀ k > 0, g, h ∈ L²(S²)`,
ZERO Born Smallness, Arbitrary Complex Contrast `η`!):**
for EVERY `k > 0`, bounded measurable `X ⊆ closedBall 0 R`, EVERY arbitrarily strong non-resonant
complex contrast `η` (`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`), and ALL
`g, h ∈ L²(S²)`:
$$\langle S g, S h \rangle = \langle g, h \rangle
  - \frac{k^3}{4\pi^2} \int_X (\operatorname{Im} \eta(y))\,\overline{H_g(y)}\,H_h(y)\,dy.$$ -/
theorem scatteringMatrix3D_herglotz_energy_identity {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    let Hh := herglotzWavefield3D k hX hR hXsub η h
    inner ℂ (S g) (S h) =
      inner ℂ g h -
        ((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (Hg y) * Hh y) := by
  intro S Hg Hh
  set F := farFieldOp3D k hX hR hXsub η
  set c : ℂ := Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)
  have hS_expand : inner ℂ (S g) (S h) =
      inner ℂ g h + (c * (inner ℂ g (F h) - inner ℂ (F g) h) +
        ((k ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * inner ℂ (F g) (F h)) := by
    have hSg : S g = g + c • F g := rfl
    have hSh : S h = h + c • F h := rfl
    rw [hSg, hSh, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right]
    have hconj_c : starRingEnd ℂ c = -c := by
      dsimp only [c]; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    have hcc' : -c * c = ((k ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      dsimp only [c]; push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(k / (2 * Real.pi) : ℂ) ^ 2) * hI2
    rw [hconj_c]
    linear_combination inner ℂ (F g) (F h) * hcc'
  have hcomb := contKernelOp_energy_combine (continuous_farFieldKernel3D_S2 k hX hR hXsub η)
    (farFieldKernelBound3D_nonneg k hX hR hXsub η)
    (fun ω θ => norm_farFieldKernel3D_le k hX hR hXsub η (ω : R3) (θ : R3))
    (farFieldOp3D_apply_coeFn k hX hR hXsub η) c ((k ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) g h
    (fun θ₂ θ₁ => -((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
        (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3)))
    (fun θ₂ θ₁ => by
      have hopt := generalized_optical_relation_3D hk (θ₁ : R3) (θ₂ : R3) hX hR hXsub hunit
        (planeWaveTotalField3D_lippmannSchwinger k hX hR hXsub hunit (θ₁ : R3))
        (planeWaveTotalField3D_lippmannSchwinger k hX hR hXsub hunit (θ₂ : R3))
      change farFieldKernel3D k hX hR hXsub η (θ₂ : R3) (θ₁ : R3) -
          starRingEnd ℂ (farFieldKernel3D k hX hR hXsub η (θ₁ : R3) (θ₂ : R3)) =
        Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
            absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
              (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3)) +
          Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ ω : S2,
              starRingEnd ℂ (farFieldKernel3D k hX hR hXsub η (ω : R3) (θ₂ : R3)) *
                farFieldKernel3D k hX hR hXsub η (ω : R3) (θ₁ : R3) ∂σS2) at hopt
      rw [hopt]
      dsimp only [c]
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      set B := absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
        (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3))
      set W := ∫ ω : S2,
        starRingEnd ℂ (farFieldKernel3D k hX hR hXsub η (ω : R3) (θ₂ : R3)) *
          farFieldKernel3D k hX hR hXsub η (ω : R3) (θ₁ : R3) ∂σS2
      linear_combination
        (((k : ℂ) / (2 * (Real.pi : ℂ))) *
          ((k : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) * B + (k : ℂ) / (2 * (Real.pi : ℂ)) * W)) * hI2)
  have hpull :
      (∫ θ₂ : S2, ∫ θ₁ : S2,
        starRingEnd ℂ (g θ₂) * h θ₁ *
          (-((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
            absorptionPairing3D η (planeWaveTotalField3D k hX hR hXsub η (θ₂ : R3))
              (planeWaveTotalField3D k hX hR hXsub η (θ₁ : R3))) ∂σS2 ∂σS2) =
      -((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * absorptionPairing3D η Hg Hh := by
    rw [absorptionPairing3D_herglotz k hX hR hXsub η g h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ₁ => by dsimp only; ring)
  rw [hS_expand, hcomb, hpull]
  unfold absorptionPairing3D
  ring

/-- **EXACT NONLINEAR 3D SCATTERING-MATRIX NORM IDENTITY (`∀ g ∈ L²(S²)`):**
$$\|S g\|^2 = \|g\|^2 - \frac{k^3}{4\pi^2} \int_X (\operatorname{Im} \eta(y))\,|H_g(y)|^2\,dy.$$ -/
theorem scatteringMatrix3D_norm_sq_eq {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    ‖S g‖ ^ 2 = ‖g‖ ^ 2 -
      k ^ 3 / (4 * Real.pi ^ 2) * (∫ y in X, ((η : L2R 3) y).im * ‖Hg y‖ ^ 2) := by
  intro S Hg
  have h := scatteringMatrix3D_herglotz_energy_identity hk hX hR hXsub hunit g g
  dsimp only at h
  have hL : inner ℂ (S g) (S g) = ((‖S g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hR1 : inner ℂ g g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hhint : Integrable (fun y : R3 => ((η : L2R 3) y).im * ‖Hg y‖ ^ 2)
      ((volume : Measure R3).restrict X) := by
    have hC := integrable_absorptionPairing3D hXsub η Hg Hg
    refine (Complex.reCLM.integrable_comp hC).congr (Eventually.of_forall fun y => ?_)
    change ((((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (Hg y) * Hg y).re = _
    have hcm : starRingEnd ℂ (Hg y) * Hg y = (((‖Hg y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [mul_assoc, hcm, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR2 : ∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (Hg y) * Hg y =
      (((∫ y in X, ((η : L2R 3) y).im * ‖Hg y‖ ^ 2 : ℝ) : ℂ)) := by
    change _ = Complex.ofRealCLM (∫ y in X, ((η : L2R 3) y).im * ‖Hg y‖ ^ 2)
    rw [← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hhint]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    change _ = ((((η : L2R 3) y).im * ‖Hg y‖ ^ 2 : ℝ) : ℂ)
    have hcm : starRingEnd ℂ (Hg y) * Hg y = (((‖Hg y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [mul_assoc, hcm, ← Complex.ofReal_mul]
  rw [hL, hR1, hR2, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h
  exact Complex.ofReal_injective h

end FarFieldOperatorAndScatteringMatrix

/-!
## Section 4: Antipodal Time-Reversal Symmetry, Passive Contractivity, Full Two-Sided Lossless
Unitarity (`S ∈ unitary`), Far-Field Operator Normality (`IsStarNormal F`), & Spectral Circle
-/

section UnitarityNormalityAndContractivity

/-- The antipodal map `ω ↦ -ω` on the unit sphere `S² ⊂ ℝ³`. -/
def antipodalS2 (ω : S2) : S2 :=
  ⟨-(ω : R3), by simp⟩

@[simp] theorem antipodalS2_coe (ω : S2) : (antipodalS2 ω : R3) = -(ω : R3) := rfl

@[simp] theorem antipodalS2_involutive (ω : S2) : antipodalS2 (antipodalS2 ω) = ω := by
  ext; simp

theorem continuous_antipodalS2 : Continuous antipodalS2 :=
  Continuous.subtype_mk continuous_subtype_val.neg _

/-- The spherical surface measure `σS2 = volume.toSphere` is antipodally invariant! -/
theorem measurePreserving_antipodalS2 : MeasurePreserving antipodalS2 σS2 σS2 := by
  refine ⟨continuous_antipodalS2.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_antipodalS2.measurable hs]
  have hpre_mble : MeasurableSet (antipodalS2 ⁻¹' s) := continuous_antipodalS2.measurable hs
  rw [Measure.toSphere_apply' volume hpre_mble, Measure.toSphere_apply' volume hs]
  congr 1
  have himg : ((↑) : S2 → R3) '' (antipodalS2 ⁻¹' s) = Neg.neg '' (((↑) : S2 → R3) '' s) := by
    ext x
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨-(ω : R3), ⟨antipodalS2 ω, hω, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨ω, hω, rfl⟩, rfl⟩
      refine ⟨antipodalS2 ω, ?_, rfl⟩
      simpa only [mem_preimage, antipodalS2_involutive] using hω
  have hsmul : Set.Ioo (0 : ℝ) 1 • (Neg.neg '' (((↑) : S2 → R3) '' s)) =
      Neg.neg ⁻¹' (Set.Ioo (0 : ℝ) 1 • (((↑) : S2 → R3) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨r, hr, z, hz, ?_⟩
      simp [smul_neg]
    · rintro ⟨r, hr, z, hz, hrz⟩
      refine ⟨r, hr, -z, ⟨z, hz, rfl⟩, ?_⟩
      rw [smul_neg, hrz, neg_neg]
  rw [himg, hsmul]
  exact Measure.measure_preimage_neg (volume : Measure R3) _

/-- Complex conjugation as a continuous conjugate-linear map `ℂ →SL[starRingEnd ℂ] ℂ`. -/
def conjSLM : ℂ →SL[starRingEnd ℂ] ℂ :=
  { toFun := starRingEnd ℂ
    map_add' := map_add (starRingEnd ℂ)
    map_smul' := map_mul (starRingEnd ℂ)
    cont := Complex.continuous_conj }

@[simp] theorem conjSLM_apply (z : ℂ) : conjSLM z = starRingEnd ℂ z := rfl

theorem norm_conjSLM_le_one : ‖conjSLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp [conjSLM]

/-- **Antipodal Time-Reversal / Reciprocity Involution `K : L²(S²) →SL[starRingEnd ℂ] L²(S²)`:**
`(K g)(ω) = conj(g(-ω))`. -/
noncomputable def reciprocityInvolutionS2 : L2S2 →SL[starRingEnd ℂ] L2S2 :=
  (conjSLM.compLpL 2 σS2).comp
    (Lp.compMeasurePreservingₗᵢ ℂ antipodalS2 measurePreserving_antipodalS2).toContinuousLinearMap

theorem reciprocityInvolutionS2_coeFn (g : L2S2) :
    ∀ᵐ ω ∂σS2, (reciprocityInvolutionS2 g : S2 → ℂ) ω = starRingEnd ℂ (g (antipodalS2 ω)) := by
  unfold reciprocityInvolutionS2
  rw [ContinuousLinearMap.comp_apply]
  set Jg : L2S2 :=
    (Lp.compMeasurePreservingₗᵢ ℂ antipodalS2 measurePreserving_antipodalS2).toContinuousLinearMap g
  have h1 := conjSLM.coeFn_compLpL (p := 2) (μ := σS2) Jg
  have h2 : (Jg : S2 → ℂ) =ᵐ[σS2] g ∘ antipodalS2 :=
    Lp.coeFn_compMeasurePreserving g measurePreserving_antipodalS2
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, conjSLM_apply, hω2, Function.comp_apply]

theorem reciprocityInvolutionS2_involutive (g : L2S2) :
    reciprocityInvolutionS2 (reciprocityInvolutionS2 g) = g := by
  apply Lp.ext
  have h1 := reciprocityInvolutionS2_coeFn (reciprocityInvolutionS2 g)
  have h2 := measurePreserving_antipodalS2.quasiMeasurePreserving.ae_eq_comp
    (reciprocityInvolutionS2_coeFn g)
  filter_upwards [h1, h2] with ω hω1 hω2
  simp only [Function.comp_apply] at hω2
  rw [hω1, hω2, antipodalS2_involutive, RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem norm_reciprocityInvolutionS2 (g : L2S2) : ‖reciprocityInvolutionS2 g‖ = ‖g‖ := by
  have hle : ∀ f : L2S2, ‖reciprocityInvolutionS2 f‖ ≤ ‖f‖ := fun f => by
    unfold reciprocityInvolutionS2
    rw [ContinuousLinearMap.comp_apply]
    set Jf : L2S2 :=
      (Lp.compMeasurePreservingₗᵢ ℂ antipodalS2 measurePreserving_antipodalS2).toContinuousLinearMap
        f
    have hJf : ‖Jf‖ = ‖f‖ := Lp.norm_compMeasurePreserving f measurePreserving_antipodalS2
    calc ‖conjSLM.compLpL 2 σS2 Jf‖
        ≤ ‖conjSLM‖ * ‖Jf‖ := ContinuousLinearMap.norm_compLp_le conjSLM Jf
      _ ≤ 1 * ‖f‖ := by
          rw [hJf]
          exact mul_le_mul_of_nonneg_right norm_conjSLM_le_one (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  refine le_antisymm (hle g) ?_
  calc ‖g‖ = ‖reciprocityInvolutionS2 (reciprocityInvolutionS2 g)‖ := by
        rw [reciprocityInvolutionS2_involutive]
    _ ≤ ‖reciprocityInvolutionS2 g‖ := hle (reciprocityInvolutionS2 g)

private theorem contKernelOp_adjoint_eq_reciprocity {K : S2 → S2 → ℂ}
    (hK : Continuous (fun p : S2 × S2 => K p.1 p.2)) {M_A : ℝ}
    (hM : ∀ ω θ, ‖K ω θ‖ ≤ M_A) {F : L2S2 →L[ℂ] L2S2}
    (hF : ∀ g : L2S2, (F g : S2 → ℂ) =ᵐ[σS2] fun ω => ∫ θ : S2, K ω θ * g θ ∂σS2)
    (hrec : ∀ ω θ : S2, K ω θ = K (antipodalS2 θ) (antipodalS2 ω)) (h : L2S2) :
    (ContinuousLinearMap.adjoint F) h =
      reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h)) := by
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hg1 : Integrable (g : S2 → ℂ) σS2 := (Lp.memLp g).integrable (by norm_num)
  have hh1 : Integrable (h : S2 → ℂ) σS2 := (Lp.memLp h).integrable (by norm_num)
  have hLHS : inner ℂ (F g) h =
      ∫ θ : S2, starRingEnd ℂ (g θ) * (∫ ω : S2, starRingEnd ℂ (K ω θ) * h ω ∂σS2) ∂σS2 := by
    rw [L2.inner_def]
    have hae1 : (fun ω : S2 => inner ℂ ((F g : S2 → ℂ) ω) (h ω)) =ᵐ[σS2]
        fun ω : S2 => ∫ θ : S2, starRingEnd ℂ (g θ) * (starRingEnd ℂ (K ω θ) * h ω) ∂σS2 := by
      filter_upwards [hF g] with ω hFω
      rw [hFω, RCLike.inner_apply, conj_integral (integrable_contKernel_mul_L2S2 hK hM g ω),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => by dsimp only; rw [map_mul]; ring)
    rw [integral_congr_ae hae1]
    have hint_prod : Integrable (Function.uncurry fun ω θ : S2 =>
        starRingEnd ℂ (g θ) * (starRingEnd ℂ (K ω θ) * h ω)) (σS2.prod σS2) := by
      have hdom : Integrable (fun p : S2 × S2 => M_A * (‖h p.1‖ * ‖g p.2‖)) (σS2.prod σS2) :=
        (hh1.norm.mul_prod hg1.norm).const_mul M_A
      have hmble : AEStronglyMeasurable (fun p : S2 × S2 =>
          starRingEnd ℂ (g p.2) * (starRingEnd ℂ (K p.1 p.2) * h p.1)) (σS2.prod σS2) :=
        ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable g)).comp_snd).mul
          ((Complex.conjCLE.continuous.comp hK).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable h).comp_fst)
      refine hdom.mono' hmble (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      calc ‖g p.2‖ * (‖K p.1 p.2‖ * ‖h p.1‖)
          ≤ ‖g p.2‖ * (M_A * ‖h p.1‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hM p.1 p.2) (norm_nonneg _)) (norm_nonneg _)
        _ = M_A * (‖h p.1‖ * ‖g p.2‖) := by ring
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun θ => integral_const_mul _ _)
  have hRHS : inner ℂ g (reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h))) =
      ∫ θ : S2, starRingEnd ℂ (g θ) * (∫ ω : S2, starRingEnd ℂ (K ω θ) * h ω ∂σS2) ∂σS2 := by
    rw [L2.inner_def]
    let eAnt : S2 ≃ᵐ S2 :=
      { toFun := antipodalS2
        invFun := antipodalS2
        left_inv := antipodalS2_involutive
        right_inv := antipodalS2_involutive
        measurable_toFun := continuous_antipodalS2.measurable
        measurable_invFun := continuous_antipodalS2.measurable }
    have hK_F_Kh : (reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h)) : S2 → ℂ) =ᵐ[σS2]
        fun θ : S2 => ∫ ω : S2, starRingEnd ℂ (K ω θ) * h ω ∂σS2 := by
      have h1 := reciprocityInvolutionS2_coeFn (F (reciprocityInvolutionS2 h))
      have h2 := measurePreserving_antipodalS2.quasiMeasurePreserving.ae_eq_comp
        (hF (reciprocityInvolutionS2 h))
      filter_upwards [h1, h2] with θ hθ1 hθ2
      simp only [Function.comp_apply] at hθ2
      rw [hθ1, hθ2,
        conj_integral (integrable_contKernel_mul_L2S2 hK hM (reciprocityInvolutionS2 h)
          (antipodalS2 θ))]
      have hae_in : (fun ω : S2 =>
          starRingEnd ℂ (K (antipodalS2 θ) ω * (reciprocityInvolutionS2 h : S2 → ℂ) ω)) =ᵐ[σS2]
          fun ω : S2 => starRingEnd ℂ (K (antipodalS2 θ) ω) * h (antipodalS2 ω) := by
        filter_upwards [reciprocityInvolutionS2_coeFn h] with ω hω
        rw [hω, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [integral_congr_ae hae_in]
      have hmp_eAnt : MeasurePreserving eAnt σS2 σS2 := measurePreserving_antipodalS2
      have hchg := hmp_eAnt.integral_comp'
        (g := fun ω : S2 => starRingEnd ℂ (K (antipodalS2 θ) (antipodalS2 ω)) * h ω)
      have heAnt : ∀ ω : S2, eAnt ω = antipodalS2 ω := fun _ => rfl
      have hcomp_eq : (fun ω : S2 =>
          starRingEnd ℂ (K (antipodalS2 θ) (antipodalS2 (eAnt ω))) * h (eAnt ω)) =
          fun ω : S2 => starRingEnd ℂ (K (antipodalS2 θ) ω) * h (antipodalS2 ω) :=
        funext fun ω => by rw [heAnt, antipodalS2_involutive]
      rw [← hcomp_eq, hchg]
      refine integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hrec ω θ])
    refine integral_congr_ae ?_
    filter_upwards [hK_F_Kh] with θ hθ
    rw [RCLike.inner_apply, hθ, mul_comm]
  rw [hLHS, hRHS]

/-- **EXACT RECIPROCITY ADJOINT IDENTITY FOR THE NONLINEAR 3D FAR-FIELD OPERATOR (`F† = K F K`):**
for EVERY `k : ℝ`, bounded measurable `X ⊆ closedBall 0 R`, EVERY arbitrarily strong non-resonant
complex contrast `η` (**ZERO Born smallness! ZERO realness needed!**), and EVERY `h ∈ L²(S²)`:
$$F^\dagger h = K (F (K h)).$$ -/
theorem farFieldOp3D_adjoint_eq_reciprocity (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (h : L2S2) :
    let F := farFieldOp3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint F) h =
      reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h)) :=
  contKernelOp_adjoint_eq_reciprocity (continuous_farFieldKernel3D_S2 k hX hR hXsub η)
    (fun ω θ => norm_farFieldKernel3D_le k hX hR hXsub η (ω : R3) (θ : R3))
    (farFieldOp3D_apply_coeFn k hX hR hXsub η)
    (fun ω θ => by
      unfold farFieldKernel3D planeWaveTotalField3D
      rw [antipodalS2_coe, antipodalS2_coe]
      exact farFieldAmplitude3D_reciprocity k (θ : R3) (ω : R3) hR hXsub η hunit) h

private theorem adjoint_one_add_smul_eq_reciprocity (F : L2S2 →L[ℂ] L2S2) (c : ℂ) (h : L2S2)
    (hF_adj : (ContinuousLinearMap.adjoint F) h =
      reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h))) :
    (ContinuousLinearMap.adjoint ((1 : L2S2 →L[ℂ] L2S2) + c • F)) h =
      reciprocityInvolutionS2
        (((1 : L2S2 →L[ℂ] L2S2) + c • F) (reciprocityInvolutionS2 h)) := by
  have hS_adj : ContinuousLinearMap.adjoint ((1 : L2S2 →L[ℂ] L2S2) + c • F) =
      (1 : L2S2 →L[ℂ] L2S2) + (starRingEnd ℂ c) • ContinuousLinearMap.adjoint F := by
    rw [map_add, map_smulₛₗ, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  rw [hS_adj, add_apply, one_apply_eq_self, smul_apply, hF_adj,
    add_apply, one_apply_eq_self, smul_apply, map_add, map_smulₛₗ,
    reciprocityInvolutionS2_involutive]

/-- **EXACT RECIPROCITY ADJOINT IDENTITY FOR THE NONLINEAR 3D SCATTERING MATRIX (`S† = K S K`):**
for EVERY `k : ℝ`, bounded measurable `X ⊆ closedBall 0 R`, EVERY arbitrarily strong non-resonant
complex contrast `η` (**ZERO Born smallness! ZERO realness needed!**), and EVERY `h ∈ L²(S²)`:
$$S^\dagger h = K (S (K h)).$$ -/
theorem scatteringMatrix3D_adjoint_eq_reciprocity (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint S) h =
      reciprocityInvolutionS2 (S (reciprocityInvolutionS2 h)) :=
  adjoint_one_add_smul_eq_reciprocity (farFieldOp3D k hX hR hXsub η)
    (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) h
    (farFieldOp3D_adjoint_eq_reciprocity k hX hR hXsub hunit h)

/-- **PASSIVE CONTRACTIVITY OF THE NONLINEAR 3D SCATTERING MATRIX (`Im η ≥ 0` a.e.,
ZERO Born Smallness!):**
for EVERY `k > 0`, bounded measurable `X ⊆ closedBall 0 R`, and EVERY passive non-resonant contrast
`η` (`0 ≤ (η y).im` a.e. on `X`), BOTH `S` and `S†` are contractions on `L²(S²)`:
`‖S g‖ ≤ ‖g‖`, `‖S‖ ≤ 1`, `‖S† h‖ ≤ ‖h‖`, and `‖S†‖ ≤ 1`! -/
theorem scatteringMatrix3D_contractive_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (∀ g : L2S2, ‖S g‖ ≤ ‖g‖) ∧ ‖S‖ ≤ 1 ∧
      (∀ h : L2S2, ‖(ContinuousLinearMap.adjoint S) h‖ ≤ ‖h‖) ∧
      ‖ContinuousLinearMap.adjoint S‖ ≤ 1 := by
  intro S
  have hSg : ∀ g : L2S2, ‖S g‖ ≤ ‖g‖ := fun g => by
    have hsq := scatteringMatrix3D_norm_sq_eq hk hX hR hXsub hunit g
    dsimp only at hsq
    have hint_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im *
        ‖herglotzWavefield3D k hX hR hXsub η g y‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpassive] with y hy
      exact mul_nonneg hy (sq_nonneg _)
    have hle_sq : ‖S g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have hterm_nn : 0 ≤ k ^ 3 / (4 * Real.pi ^ 2) *
          (∫ y in X, ((η : L2R 3) y).im * ‖herglotzWavefield3D k hX hR hXsub η g y‖ ^ 2) :=
        mul_nonneg (by positivity) hint_nn
      linarith only [hsq, hterm_nn]
    nlinarith [norm_nonneg (S g), norm_nonneg g]
  have hS_norm : ‖S‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound S zero_le_one fun g => by rw [one_mul]; exact hSg g
  have hSadj : ∀ h : L2S2, ‖(ContinuousLinearMap.adjoint S) h‖ ≤ ‖h‖ := fun h => by
    rw [scatteringMatrix3D_adjoint_eq_reciprocity k hX hR hXsub hunit h,
      norm_reciprocityInvolutionS2]
    exact (hSg (reciprocityInvolutionS2 h)).trans_eq (norm_reciprocityInvolutionS2 h)
  have hSadj_norm : ‖ContinuousLinearMap.adjoint S‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by rw [one_mul]; exact hSadj h
  exact ⟨hSg, hS_norm, hSadj, hSadj_norm⟩

/-- **FULL TWO-SIDED UNITARITY OF THE NONLINEAR 3D SCATTERING MATRIX (`Im η = 0` a.e.,
ZERO Born Smallness!):**
for EVERY `k > 0`, bounded measurable `X ⊆ closedBall 0 R`, and EVERY arbitrarily strong lossless
non-resonant 3D contrast `η` (`(η y).im = 0` a.e. on `X`):
1. `star S * S = 1` (`S† ∘L S = 1`, `Isometry S`),
2. `S * star S = 1` (`S ∘L S† = 1`, `Isometry S†`, deduced WITHOUT Fredholm alternative via
   reciprocity `S† = K S K`!),
3. **`S ∈ unitary (L2S2 →L[ℂ] L2S2)`**! -/
theorem scatteringMatrix3D_mem_unitary_of_lossless {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    star S * S = 1 ∧ S * star S = 1 ∧ S ∈ unitary (L2S2 →L[ℂ] L2S2) := by
  intro S
  have hinner : ∀ g h : L2S2, inner ℂ (S g) (S h) = inner ℂ g h := fun g h => by
    have hE := scatteringMatrix3D_herglotz_energy_identity hk hX hR hXsub hunit g h
    dsimp only at hE
    have hzero : ∫ y in X, (((η : L2R 3) y).im : ℂ) *
        starRingEnd ℂ (herglotzWavefield3D k hX hR hXsub η g y) *
        herglotzWavefield3D k hX hR hXsub η h y = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hreal] with y hy
      simp [hy]
    rw [hzero, mul_zero, sub_zero] at hE
    exact hE
  have hstar_mul : star S * S = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact S.inner_map_map_iff_adjoint_comp_self.mp hinner
  have hnorm_S : ∀ g : L2S2, ‖S g‖ = ‖g‖ :=
    S.norm_map_iff_adjoint_comp_self.mpr (S.inner_map_map_iff_adjoint_comp_self.mp hinner)
  have hnorm_adj : ∀ h : L2S2, ‖(ContinuousLinearMap.adjoint S) h‖ = ‖h‖ := fun h => by
    rw [scatteringMatrix3D_adjoint_eq_reciprocity k hX hR hXsub hunit h,
      norm_reciprocityInvolutionS2, hnorm_S, norm_reciprocityInvolutionS2]
  have hmul_star : S * star S = 1 := by
    have h1 : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint S) ∘L
        ContinuousLinearMap.adjoint S = 1 :=
      (ContinuousLinearMap.adjoint S).norm_map_iff_adjoint_comp_self.mp hnorm_adj
    rw [ContinuousLinearMap.adjoint_adjoint] at h1
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact h1
  exact ⟨hstar_mul, hmul_star, ⟨hstar_mul, hmul_star⟩⟩

private theorem isStarNormal_of_unitary_one_add_smul {R : Type*} [Ring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] {F : R} {c : ℂ} (hc : c ≠ 0) (hconj : starRingEnd ℂ c = -c)
    (h1 : star (1 + c • F) * (1 + c • F) = 1) (h2 : (1 + c • F) * star (1 + c • F) = 1) :
    IsStarNormal F := by
  have hstar : star (1 + c • F) = 1 - c • star F := by
    rw [star_add, star_one, star_smul, Complex.star_def, hconj, neg_smul, sub_eq_add_neg]
  have hl : star (1 + c • F) * (1 + c • F) =
      1 + c • F - c • star F - (c * c) • (star F * F) := by
    rw [hstar, sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm, smul_add,
      smul_smul]
    abel
  have hr : (1 + c • F) * star (1 + c • F) =
      1 + c • F - c • star F - (c * c) • (F * star F) := by
    rw [hstar, add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, smul_sub,
      smul_smul]
    abel
  have heq : star (1 + c • F) * (1 + c • F) = (1 + c • F) * star (1 + c • F) := h1.trans h2.symm
  rw [hl, hr] at heq
  have hsub := sub_eq_zero.mpr heq
  have hsimpl : (1 + c • F - c • star F - (c * c) • (star F * F)) -
      (1 + c • F - c • star F - (c * c) • (F * star F)) =
      (c * c) • (F * star F) - (c * c) • (star F * F) := by abel
  rw [hsimpl, sub_eq_zero] at hsub
  have hcc_ne : c * c ≠ 0 := mul_ne_zero hc hc
  refine ⟨?_⟩
  exact smul_right_injective R hcc_ne hsub.symm

/-- **EXACT NORMALITY OF THE NONLINEAR 3D FAR-FIELD OPERATOR (`Im η = 0` a.e.,
ZERO Born Smallness!):**
for EVERY `k > 0`, bounded measurable `X ⊆ closedBall 0 R`, and EVERY arbitrarily strong lossless
non-resonant 3D contrast `η`, the nonlinear far-field operator `F = farFieldOp3D k hX hR hXsub η`
is a **normal operator** on `L²(S²)` (`star F * F = F * star F`, i.e., `IsStarNormal F`)! -/
theorem farFieldOp3D_isStarNormal_of_lossless {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    IsStarNormal (farFieldOp3D k hX hR hXsub η) := by
  obtain ⟨hstar_mul, hmul_star, _⟩ :=
    scatteringMatrix3D_mem_unitary_of_lossless hk hX hR hXsub hunit hreal
  set c : ℂ := Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hk (by positivity)).ne')
  have hconj_c : starRingEnd ℂ c = -c := by
    dsimp only [c]; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  exact isStarNormal_of_unitary_one_add_smul hc_ne hconj_c hstar_mul hmul_star

/-- **EXACT SPECTRAL CIRCLE THEOREM FOR NONLINEAR 3D LOSSLESS SCATTERING (`Im η = 0` a.e.,
ZERO Born Smallness!):**
for EVERY `k > 0`, bounded measurable `X ⊆ closedBall 0 R`, and EVERY lossless non-resonant 3D
contrast `η`:
1. Every eigenvalue `lam : ℂ` of `S` (`S g = lam • g`, `g ≠ 0`) lies on the unit circle `‖lam‖ = 1`;
2. Every eigenvalue `μ : ℂ` of `F` (`F g = μ • g`, `g ≠ 0`) lies on the exact optical circle
   `‖μ - ((2 * Real.pi / k : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi / k` and satisfies `0 ≤ μ.im`! -/
theorem scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let F := farFieldOp3D k hX hR hXsub η
    (∀ (lam : ℂ) (g : L2S2), g ≠ 0 → S g = lam • g → ‖lam‖ = 1) ∧
      (∀ (μ : ℂ) (g : L2S2), g ≠ 0 → F g = μ • g →
        ‖μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi / k ∧ 0 ≤ μ.im) := by
  intro S F
  obtain ⟨_, _, hmem_u⟩ := scatteringMatrix3D_mem_unitary_of_lossless hk hX hR hXsub hunit hreal
  have hS_eig : ∀ (lam : ℂ) (g : L2S2), g ≠ 0 → S g = lam • g → ‖lam‖ = 1 := by
    intro lam g hg hSg
    have hnorm := ContinuousLinearMap.norm_map_of_mem_unitary hmem_u g
    rw [hSg, norm_smul] at hnorm
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hg) (hnorm.trans (one_mul ‖g‖).symm)
  refine ⟨hS_eig, ?_⟩
  intro μ g hg hFg
  set c : ℂ := Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)
  have hSg : S g = (1 + c * μ) • g := by
    change g + c • F g = (1 + c * μ) • g
    rw [hFg, smul_smul, add_smul, one_smul]
  have hnorm1 : ‖1 + c * μ‖ = 1 := hS_eig (1 + c * μ) g hg hSg
  have hfac : 1 + c * μ = c * (μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [c]
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hk_ne, hpi_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnorm_c : ‖c‖ = k / (2 * Real.pi) := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hfac, norm_mul, hnorm_c] at hnorm1
  have hcirc : ‖μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi / k := by
    have h1 := congrArg (fun x : ℝ => (2 * Real.pi / k) * x) hnorm1
    have hcancel : (2 * Real.pi / k) * (k / (2 * Real.pi)) = 1 := by
      field_simp [hk.ne', Real.pi_ne_zero]
    rw [← mul_assoc, hcancel, one_mul, mul_one] at h1
    exact h1
  refine ⟨hcirc, ?_⟩
  have hsq : ‖μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (2 * Real.pi / k) ^ 2 := by
    rw [hcirc]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hsq
  have h4eq : (4 * Real.pi / k) * μ.im = μ.re * μ.re + μ.im * μ.im := by
    have hexp : (μ.im - 2 * Real.pi / k) * (μ.im - 2 * Real.pi / k) =
        μ.im * μ.im - (4 * Real.pi / k) * μ.im + (2 * Real.pi / k) ^ 2 := by ring
    linarith [hsq, hexp]
  have h4 : 0 ≤ (4 * Real.pi / k) * μ.im := by
    rw [h4eq]
    exact add_nonneg (mul_self_nonneg μ.re) (mul_self_nonneg μ.im)
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

end UnitarityNormalityAndContractivity

end

end MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
