/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
public import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/-!
# Forward Field Existence at Real `k`, Rung 2: Zero Far Field for Homogeneous Solutions

Rung 1 (`ForwardFieldFredholmReduction3DND`) reduced the non-resonance hypothesis
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` to uniqueness for the **homogeneous**
Lippmann–Schwinger equation `V_k(η) u = u` on `L^∞(X)`. This file proves the energy half of that
uniqueness: a homogeneous solution radiates no energy when the medium is passive.

## Main results

* `damped_radiation_pairing_im`: for EVERY `u ∈ L^∞(X)` (no equation assumed), `k > 0`, `γ > 0`,
  `Im ∫_X conj((G_{k,γ} η u)(y)) η(y) u(y) dy = -k² ∫_{ℝ³} L_{k,γ}(‖ξ‖) |𝓕(1_X η u)(ξ)|² dξ`
  (Plancherel; `L_{k,γ}` is Step 48's Lorentzian Ewald kernel).
* `tendsto_damped_radiation_pairing`: as `γ → 0⁺` the pairing tends to the undamped pairing with
  `V_k(η) u` (Lipschitz dependence of the damped operator on `γ`).
* **`homogeneous_energy_identity`**: for EVERY `k > 0`, EVERY complex `η ∈ SupportedL2 X hX`, and
  EVERY solution of `V_k(η) u = u`,
  $$\frac{k^2}{4\pi}\int_X (\operatorname{Im}\eta)\,|u|^2
      + \frac{k}{4\pi}\int_{S^2} |A_\infty(\omega)|^2\,d\sigma(\omega) = 0,$$
  the optical theorem with zero incident field.
* **`farFieldAmplitude3D_eq_zero_of_homogeneous`**: if `Im η ≥ 0` a.e. on `X`, every homogeneous
  solution has `A_∞(ω) = 0` for every unit `ω`, and `∫_X (Im η)|u|² = 0`.
* `eq_zero_of_homogeneous_of_absorbing`, **`isUnit_one_sub_helmholtzVolumeBilin_of_absorbing`**: if
  `Im η > 0` a.e. on `X`, the homogeneous equation has only `u = 0`, so by Rung 1 the forward field
  exists for every `k > 0`, with no smallness and no hypothesis.
* `isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_farField_uniqueness`: for passive `η`, the
  non-resonance hypothesis follows from "zero far field ⇒ `u = 0`" for homogeneous solutions,
  which is exactly Rungs 3 (Rellich) and 4 (unique continuation) of the closure plan.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

namespace MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

/-! ## Section 1: elementary bounds on `L^∞(X)` and the source `1_X η u` -/

section Bounds

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-- Every `v ∈ L^∞(X)` is bounded by its norm almost everywhere on `X`. -/
theorem ae_norm_le_norm_LInfR3 (v : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := by
  have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)
  filter_upwards [h] with y hy
  have hfin : eLpNormEssSup (v : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
    have hm := (Lp.memLp v).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
  have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  rw [heq]
  have h2 := ENNReal.toReal_mono hfin hy
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

/-- The source `1_X η u` is in `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem integrable_and_memLp_scatteredSourceFun_zero (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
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

/-- `y ↦ conj(w(y)) η(y) u(y)` is integrable on `X` for every `w ∈ L^∞(X)`. -/
theorem integrable_conj_mul_eta_mul (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u w : LInfR3 X) :
    Integrable (fun y : R3 => starRingEnd ℂ ((w : R3 → ℂ) y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  refine (hρ.norm.const_mul ‖w‖).mono'
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).mul
      hρ.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_norm_LInfR3 w] with y hy
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- Lipschitz bound for the pairing `w ↦ ∫_X conj(w) η u`. -/
theorem norm_integral_conj_mul_eta_mul_sub_le (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u w w' : LInfR3 X) :
    ‖(∫ y in X, starRingEnd ℂ ((w : R3 → ℂ) y) * ((η : L2R 3) y * u y)) -
        ∫ y in X, starRingEnd ℂ ((w' : R3 → ℂ) y) * ((η : L2R 3) y * u y)‖ ≤
      ‖w - w'‖ * ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  rw [← integral_sub (integrable_conj_mul_eta_mul hXsub η u w)
    (integrable_conj_mul_eta_mul hXsub η u w'), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
  · exact ((integrable_conj_mul_eta_mul hXsub η u w).sub
      (integrable_conj_mul_eta_mul hXsub η u w')).norm
  · exact hρ.norm.const_mul _
  · filter_upwards [ae_norm_le_norm_LInfR3 (w - w'), Lp.coeFn_sub w w'] with y hy hsub
    rw [← sub_mul, ← map_sub, norm_mul, Complex.norm_conj]
    rw [hsub, Pi.sub_apply] at hy
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- `y ↦ (Im η(y)) |u(y)|²` is integrable on `X`. -/
theorem integrable_im_eta_mul_norm_sq' (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun y : R3 => ((η : L2R 3) y).im * ‖u y‖ ^ 2)
      ((volume : Measure R3).restrict X) := by
  have hint := integrable_conj_mul_eta_mul hXsub η u u
  refine (Complex.imCLM.integrable_comp hint).congr (Eventually.of_forall fun y => ?_)
  change (starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)).im = _
  have h1 : starRingEnd ℂ (u y) * ((η : L2R 3) y * u y) =
      (η : L2R 3) y * (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
    have hc : starRingEnd ℂ (u y) * u y = (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul']; push_cast; ring
    calc starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)
        = (η : L2R 3) y * (starRingEnd ℂ (u y) * u y) := by ring
      _ = _ := by rw [hc]
  rw [h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- `Im ∫_X conj(u) η u = ∫_X (Im η) |u|²`. -/
theorem im_integral_conj_mul_eta_mul_self (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    (∫ y in X, starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)).im =
      ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
  have hint := integrable_conj_mul_eta_mul hXsub η u u
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)).im = _
  have h1 : starRingEnd ℂ (u y) * ((η : L2R 3) y * u y) =
      (η : L2R 3) y * (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
    have hc : starRingEnd ℂ (u y) * u y = (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul']; push_cast; ring
    calc starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)
        = (η : L2R 3) y * (starRingEnd ℂ (u y) * u y) := by ring
      _ = _ := by rw [hc]
  rw [h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- `‖𝓕 f ξ‖ ≤ ∫ ‖f‖`. -/
theorem norm_fourier_le_integral_norm' {f : R3 → ℂ} (ξ : R3) :
    ‖𝓕 f ξ‖ ≤ ∫ x : R3, ‖f x‖ := by
  rw [Real.fourier_eq]
  calc ‖∫ x : R3, Real.fourierChar (-⟪x, ξ⟫) • f x‖
      ≤ ∫ x : R3, ‖Real.fourierChar (-⟪x, ξ⟫) • f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : R3, ‖f x‖ := by simp_rw [Circle.norm_smul]

end Bounds

/-! ## Section 2: the damped radiation pairing (Plancherel) and its `γ → 0⁺` limit -/

section DampedPairing

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-- **Damped Plancherel radiation identity, for EVERY `u ∈ L^∞(X)` (no equation assumed):**
for `k > 0`, `γ > 0`,
`Im ∫_X conj((G_{k,γ} η u)(y)) η(y) u(y) dy = -k² ∫_{ℝ³} L_{k,γ}(‖ξ‖) |𝓕(1_X η u)(ξ)|² dξ`. -/
theorem damped_radiation_pairing_im {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ *
        ‖𝓕 (scatteredSourceFun 0 0 η u) ξ‖ ^ 2) volume ∧
      (∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
          ((η : L2R 3) y * u y)).im =
        -(k ^ 2 * ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
          ‖𝓕 (scatteredSourceFun 0 0 η u) ξ‖ ^ 2) := by
  set f_raw := scatteredSourceFun 0 0 η u with hf_raw_def
  have _hR := hR
  obtain ⟨hf1, hf2⟩ := integrable_and_memLp_scatteredSourceFun_zero hXsub η u
  let g_raw : R3 → ℂ := fun x =>
    ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f_raw y
  obtain ⟨_, hg2, hg_eq⟩ := dampedHelmholtzConv_memLp_and_eq_fourierOp hk hγ hf1 hf2
  let fL2 : L2R 3 := hf2.toLp f_raw
  let gL2 : L2R 3 := hg2.toLp g_raw
  have hgL2_eq : gL2 = dampedHelmholtzFourierOp3D hk hγ fL2 := hg_eq hg2
  have hplanch :
      Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) volume ∧
      (inner ℂ gL2 fL2).im = -∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2 := by
    have hinner_eq : inner ℂ gL2 fL2 =
        ∫ ξ : R3, inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ) := by
      rw [← Lp.inner_fourier_eq gL2 fL2, L2.inner_def]
    have hint_c : Integrable (fun ξ : R3 => inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ))
        volume := L2.integrable_inner _ _
    have hae_im :
        (fun ξ : R3 => (inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ)).im) =ᵐ[volume]
          fun ξ : R3 => -(lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) := by
      have hM_coe := mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
        (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
        (by positivity : 0 ≤ (2 * k * γ)⁻¹)
        (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 fL2)
      filter_upwards [(fourier_ae_eq_L2_Rd hf1 hf2).symm, hM_coe] with ξ hFf hM
      have hFg : (𝓕 gL2 : L2R 3) ξ = dampedHelmholtzSymbol k γ ξ * 𝓕 f_raw ξ := by
        rw [hgL2_eq, fourier_dampedHelmholtzFourierOp3D hk hγ fL2, hM, hFf]
      rw [hFg, hFf, RCLike.inner_apply, map_mul]
      have hprod : 𝓕 f_raw ξ * (starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
            starRingEnd ℂ (𝓕 f_raw ξ)) =
          starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) * (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by
        have hcm : 𝓕 f_raw ξ * starRingEnd ℂ (𝓕 f_raw ξ) = (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [mul_comm, Complex.conj_mul']; push_cast; ring
        calc 𝓕 f_raw ξ * (starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                starRingEnd ℂ (𝓕 f_raw ξ))
            = starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                (𝓕 f_raw ξ * starRingEnd ℂ (𝓕 f_raw ξ)) := by ring
          _ = starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by rw [hcm]
      rw [hprod, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        Complex.conj_im, dampedHelmholtzSymbol_im_eq_lorentzian hk hγ ξ, neg_mul]
    have hint_neg : Integrable (fun ξ : R3 => -(lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2))
        volume := (Complex.imCLM.integrable_comp hint_c).congr hae_im
    refine ⟨by simpa using hint_neg.neg, ?_⟩
    rw [hinner_eq, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
      hint_c]
    change ∫ ξ : R3, (inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ)).im = _
    rw [integral_congr_ae hae_im, integral_neg]
  refine ⟨hplanch.1, ?_⟩
  have hg_raw_eq : ∀ x : R3, ((k ^ 2 : ℝ) : ℂ) * g_raw x = dampedAbsorptionVolumeRaw k γ k η u x :=
    fun x => by
      dsimp only [g_raw, f_raw]
      rw [dampedAbsorptionVolumeRaw_of_nonneg k hγ.le]
      unfold dampedHelmholtzVolumeRaw scatteredSourceFun planeWaveFun
      congr 1
      rw [← integral_indicator hX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ X <;> simp [hy]
  have hinner_real : inner ℂ gL2 fL2 =
      ∫ y in X, starRingEnd ℂ (g_raw y) * ((η : L2R 3) y * u y) := by
    rw [L2.inner_def, ← integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, hf2.coeFn_toLp] with y hg_y hf_y
    rw [RCLike.inner_apply, hg_y, hf_y]
    change f_raw y * starRingEnd ℂ (g_raw y) =
      X.indicator (fun y => starRingEnd ℂ (g_raw y) * ((η : L2R 3) y * u y)) y
    have hf_val : f_raw y = X.indicator (fun z => (η : L2R 3) z * u z) y := by
      rw [hf_raw_def]; unfold scatteredSourceFun planeWaveFun
      by_cases hy : y ∈ X <;> simp [hy]
    rw [hf_val]
    by_cases hy : y ∈ X <;> simp [hy, mul_comm]
  have hterm : (∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
      ((η : L2R 3) y * u y)) = ((k ^ 2 : ℝ) : ℂ) * inner ℂ gL2 fL2 := by
    rw [hinner_real, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← hg_raw_eq y, map_mul, Complex.conj_ofReal]; ring
  rw [hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    hplanch.2]
  ring

/-- **`γ → 0⁺` limit of the damped radiation pairing:** for every `u ∈ L^∞(X)`,
`∫_X conj((G_{k,γ} η u)(y)) η(y) u(y) dy → ∫_X conj((V_k(η) u)(y)) η(y) u(y) dy`. -/
theorem tendsto_damped_radiation_pairing (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Tendsto (fun γ : ℝ => ∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
        ((η : L2R 3) y * u y)) (𝓝[>] 0)
      (𝓝 (∫ y in X, starRingEnd ℂ ((helmholtzVolumeBilin k hX hR hXsub η u : LInfR3 X) y) *
        ((η : L2R 3) y * u y))) := by
  set B : ℝ → LInfR3 X := fun γ => dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u
  have hB0 : B 0 = helmholtzVolumeBilin k hX hR hXsub η u := by
    simp only [B, dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz]
  have hraw : ∀ γ : ℝ, (∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
      ((η : L2R 3) y * u y)) =
      ∫ y in X, starRingEnd ℂ ((B γ : R3 → ℂ) y) * ((η : L2R 3) y * u y) := fun γ => by
    refine integral_congr_ae ?_
    filter_upwards [dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ k η u] with y hy
    simp only [B, hy]
  simp_rw [hraw]
  rw [← hB0]
  set C : ℝ := ∫ y in X, ‖(η : L2R 3) y * u y‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hBdist : ∀ γ : ℝ, ‖B γ - B 0‖ ≤
      k ^ 2 * |γ - 0| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖ := fun γ => by
    have h1 : B γ - B 0 = (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k -
        dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k) η u := by
      simp only [B, sub_apply]
    rw [h1]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_dampedAbsorptionVolumeBilin3D_sub_damping_le k hX hR hXsub γ 0 k) (norm_nonneg _))
      (norm_nonneg _)
  have hlim : Tendsto (fun γ : ℝ =>
      k ^ 2 * |γ - 0| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖ * C) (𝓝[>] 0)
      (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ =>
        k ^ 2 * |γ - 0| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖ * C) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [sub_self, abs_zero, mul_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hlim
  refine (norm_integral_conj_mul_eta_mul_sub_le hXsub η u (B γ) (B 0)).trans ?_
  exact mul_le_mul_of_nonneg_right (hBdist γ) hC

end DampedPairing

/-! ## Section 3: the optical theorem with zero incident field, and its consequences -/

section Homogeneous

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ}

/-- **HOMOGENEOUS ENERGY IDENTITY (optical theorem with zero incident field):** for EVERY
`k > 0`, EVERY complex `η ∈ SupportedL2 X hX`, and EVERY `u ∈ L^∞(X)` with `V_k(η) u = u`,
`(k²/(4π)) ∫_X (Im η)|u|² + (k/(4π)) ∫_{S²} |A_∞(ω)|² dσ(ω) = 0`. -/
theorem homogeneous_energy_identity {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) :
    k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
      k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) = 0 := by
  set S : ℝ := ∫ ω : Metric.sphere (0 : R3) 1,
    ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
      ∂((volume : Measure R3).toSphere) with hS
  have hLHS := (Complex.continuous_im.tendsto _).comp
    (tendsto_damped_radiation_pairing (hX := hX) k hR hXsub η u)
  rw [hu, im_integral_conj_mul_eta_mul_self hXsub η u] at hLHS
  have hRHS := (tendsto_lorentzian_fourier_sq_limit hk
    (integrable_and_memLp_scatteredSourceFun_zero hXsub η u).1).const_mul (k ^ 2) |>.neg
  have hEq : (fun γ : ℝ => -(k ^ 2 * ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
      ‖𝓕 (scatteredSourceFun 0 0 η u) ξ‖ ^ 2)) =ᶠ[𝓝[>] 0]
      (Complex.im ∘ fun γ : ℝ => ∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
        ((η : L2R 3) y * u y)) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (damped_radiation_pairing_im hk hγ hR hXsub η u).2.symm
  have habs : ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 = -(k ^ 2 * (k / (16 * Real.pi ^ 2) * S)) :=
    tendsto_nhds_unique hLHS (hRHS.congr' hEq)
  have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
      ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 =
        (k ^ 4 / (16 * Real.pi ^ 2)) *
          ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 := fun ω => by
    rw [farFieldAmplitude3D_eq_fourier_zero k (ω : R3) η u, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1; ring
  simp_rw [hpt]
  rw [integral_const_mul, habs, ← hS]
  ring

/-- **ZERO FAR FIELD FOR HOMOGENEOUS SOLUTIONS IN PASSIVE MEDIA:** for EVERY `k > 0`, EVERY
passive contrast `η ∈ SupportedL2 X hX` (`0 ≤ Im η` a.e. on `X`), and EVERY `u ∈ L^∞(X)` with
`V_k(η) u = u`: `∫_X (Im η)|u|² = 0`, `∫_{S²} |A_∞|² = 0`, and `A_∞(ω) = 0` for every unit `ω`. -/
theorem farFieldAmplitude3D_eq_zero_of_homogeneous {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X} (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) :
    (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) = 0 ∧
      (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) = 0 ∧
      ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0 := by
  have hid := homogeneous_energy_identity hX hk hR hXsub η hu
  have habs_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hrad_nn : 0 ≤ ∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
      ∂((volume : Measure R3).toSphere) :=
    integral_nonneg fun _ => sq_nonneg _
  have hc1 : 0 < k ^ 2 / (4 * Real.pi) := by positivity
  have hc2 : 0 < k / (4 * Real.pi) := by positivity
  have ht1 : 0 ≤ k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) :=
    mul_nonneg hc1.le habs_nn
  have ht2 : 0 ≤ k / (4 * Real.pi) *
      (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) := mul_nonneg hc2.le hrad_nn
  have habs_zero : (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) = 0 :=
    (mul_eq_zero.mp (by linarith only [hid, ht1, ht2])).resolve_left hc1.ne'
  have hrad_zero : (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
      ∂((volume : Measure R3).toSphere)) = 0 :=
    (mul_eq_zero.mp (by linarith only [hid, ht1, ht2])).resolve_left hc2.ne'
  refine ⟨habs_zero, hrad_zero, fun ω hω => ?_⟩
  have hcont_sq : Continuous (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) :=
    ((continuous_farFieldAmplitude3D k hXsub η u).comp continuous_subtype_val).norm.pow 2
  have hint_sq : Integrable (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) ((volume : Measure R3).toSphere) := by
    let M_src : ℝ := ∫ x : R3, ‖scatteredSourceFun 0 0 η u x‖
    refine (integrable_const ((k ^ 2 / (4 * Real.pi) * M_src) ^ 2)).mono'
      hcont_sq.aestronglyMeasurable (Eventually.of_forall fun ω' => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), farFieldAmplitude3D_eq_fourier_zero k (ω' : R3) η u,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_fourier_le_integral_norm' _) (by positivity)) 2
  have hae_zero : (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) =ᵐ[(volume : Measure R3).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hrad_zero
  have hall_zero : (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) = (0 : Metric.sphere (0 : R3) 1 → ℝ) :=
    (hcont_sq.ae_eq_iff_eq ((volume : Measure R3).toSphere) continuous_const).mp hae_zero
  have hpt := congrFun hall_zero ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩
  change ‖farFieldAmplitude3D k η u ω‖ ^ 2 = 0 at hpt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpt)

/-- **Strictly absorbing media have no homogeneous solutions:** for `k > 0` and
`0 < Im η` a.e. on `X`, `V_k(η) u = u` forces `u = 0`. -/
theorem eq_zero_of_homogeneous_of_absorbing {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (habsorb : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im)
    {u : LInfR3 X} (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) : u = 0 := by
  have hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im := by
    filter_upwards [habsorb] with y hy using hy.le
  have h0 := (farFieldAmplitude3D_eq_zero_of_homogeneous hX hk hR hXsub η hpassive hu).1
  have hae : (fun y : R3 => ((η : L2R 3) y).im * ‖u y‖ ^ 2) =ᵐ[(volume : Measure R3).restrict X]
      0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hpassive] with y hy using mul_nonneg hy (sq_nonneg _))
      (integrable_im_eta_mul_norm_sq' hXsub η u)).mp h0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hae, habsorb] with y hy hpos
  have h2 : ‖u y‖ ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left hpos.ne'
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

/-- **FORWARD FIELD EXISTENCE FOR STRICTLY ABSORBING CONTRASTS (no smallness, no hypothesis):**
for EVERY `k > 0` and EVERY `η ∈ SupportedL2 X hX` with `0 < Im η` a.e. on `X`,
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_absorbing {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (habsorb : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
  (isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_absorbing hX hk hR hXsub η habsorb hu

/-- **Reduction of passive non-resonance to far-field uniqueness (Rungs 3 + 4):** for `k > 0` and
passive `η`, if every homogeneous solution with vanishing far field on `S²` is zero, then
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_farField_uniqueness {k : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (huniq : ∀ u : LInfR3 X, helmholtzVolumeBilin k hX hR hXsub η u = u →
      (∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) → u = 0) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
  (isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η).mpr fun u hu =>
    huniq u hu (farFieldAmplitude3D_eq_zero_of_homogeneous hX hk hR hXsub η hpassive hu).2.2

end Homogeneous

end MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
