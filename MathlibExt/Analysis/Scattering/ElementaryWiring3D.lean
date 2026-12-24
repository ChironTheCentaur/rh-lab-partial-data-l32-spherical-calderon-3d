/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryConstants3D
public import MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D
public import MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
public import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
public import MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

/-!
# Wiring elementary 3D closed-form constants across stability, Sobolev and continuation (AG5)

`ElementaryConstants3D` (AG2, #894) proves elementary closed-form upper bounds on the 3D radial
cutoff derivatives (`shellM₁`, `shellM₂`), the 2D angular-spectrum integrals
(`integral_helmholtzBoundRadial_le`, `integral_weighted_helmholtzBoundRadial_le`) and the passive
3D resolvent bound (`explicitResolventBound k hR M ≤ elemResolventBound3D k R M`). This file wires
those bounds throughout the 3D downstream pipeline so that every stability threshold, cap
continuation rate, Sobolev-scaling noise level and data-only limited-aperture threshold is a 100%
elementary closed form built only from rational arithmetic, `π`, `√`, `exp`, `log`, `max`, `min`,
`|·|` and real powers (no `sSup`, `⨆`, `⨅`, `∫`, `ContDiffBump`, `Nat.ceil`, `Nat.factorial` or
operator norms). No existing file is changed.

## Main results

* **Dual-Runge shell constants at arbitrary gap `d > 0`** (Section 1):
  `elemValueIntegral3D`, `elemGradientIntegral3D`, `elemDualShellP3D`, `elemDualShellQ3D`,
  `elemStepConst3D`, dominating `NoisyDualRunge3D.valueIntegral`, `gradientIntegral`,
  `NoisyDualRungeRate3D.shellP`, `shellQ` and `NoisyStabilityExplicitRate3D.stepConst`.
* **3D full-aperture stability with elementary noise threshold** (Section 2):
  `elemNoiseThreshold3D k R L M α γ ≤ explicitNoiseThreshold k hR hRL M α γ`, giving
  `norm_sub_le_rate_of_noisy_farField_elemThreshold` and `NoisyPlaneWaveStabilityRateElem3D`.
* **3D limited-aperture cap continuation and log stability** (Section 3):
  `elemCapExponent3D` (eliminating `Nat.ceil` / `patchStepCount`), `elemTotalOpBound3D`,
  `elemCapConst3D`, `elemCapRate3D`, `elemCapNoiseThreshold3D`, giving
  `norm_farFieldData_sub_le_elemCapRate` and `norm_sub_le_rate_of_caps_elem`.
* **3D Sobolev-scaling stability** (Section 4):
  `elemFullNoiseLevel3D`, `elemCapsNoiseLevel3D`, `elemCapsConst3D`, giving the elementary forms
  `norm_sub_le_log_full3D_elementary`, `integral_weighted_fourier_sub_le_full3D_elementary`,
  `sobolevLogStabilityBound_full3D_elementary`, `norm_sub_le_log_caps3D_elementary`,
  `integral_weighted_fourier_sub_le_caps3D_elementary` and
  `sobolevLogStabilityBound_caps3D_elementary`.
* **3D choice-free cap continuation and limited-aperture data-only threshold** (Section 5):
  `elemCapContinueRate3D` (eliminating `explicitResolventBound`, `Nat.ceil` and `Nat.factorial`
  from `capContinueRate`) with `norm_capContinueChoiceFree_sub_le_elementary` and
  `tendsto_elemCapContinueRate3D`, plus `elemCapDataThreshold3D` for `noisyCapRecon`
  (`norm_noisyCapRecon_sub_fourier_le_elemThreshold`).
* **10-clause 3D closed-form capstone** (Section 6):
  `physical_diffraction_tomography_3D_closed_form`, combining clauses 1-8 with the elementary
  resolvent bound (clause 9) and the elementary full-aperture noise threshold (clause 10).

## Scope

* Only the constants, thresholds and upper bounds are replaced by elementary closed forms. The
  rate exponents (`rateExponent α γ` and its Sobolev scaling) and the reconstruction maps
  (`capContinue`, `noisyCapRecon`) are unchanged; no claim of sharpness is made.
* In `norm_noisyCapRecon_sub_fourier_le_elemThreshold`, the data threshold is elementary while the
  reconstruction error bound `capOmega` still depends on `X` through `sqrtVol X` and
  `physTotalBound`.
* All results depend on the standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric FourierTransform
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Laplacian SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.PassiveResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
open MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

namespace MathlibExt.Analysis.Scattering.ElementaryWiring3D

/-! ### Section 1: elementary 3D dual-Runge shell constants at arbitrary gap `d > 0` -/

section DualShell

/-- Elementary upper bound for `valueIntegral k d = ∫_{ℝ²} B_d`: `(k + 1/d) / (4π)`. -/
def elemValueIntegral3D (k d : ℝ) : ℝ := (k + 1 / d) / (4 * Real.pi)

/-- Elementary upper bound for `gradientIntegral k d = ∫_{ℝ²} (4π|ξ| + k) B_d`. -/
def elemGradientIntegral3D (k d : ℝ) : ℝ :=
  3 * k ^ 2 / (4 * Real.pi) + 3 * k / (4 * Real.pi * d) + 1 / (2 * Real.pi * d ^ 2)

/-- Elementary upper bound for `NoisyDualRungeRate3D.shellP k d (shellM₁ hR hd) (shellM₂ hR hd)`. -/
def elemDualShellP3D (k R d : ℝ) : ℝ :=
  6 * elemShellM₁3D (R + d) d * elemGradientIntegral3D k d +
    elemValueIntegral3D k d * elemShellM₂3D (R + d) d

/-- Elementary upper bound for `NoisyDualRungeRate3D.shellQ k d (shellM₁ hR hd) (shellM₂ hR hd)`. -/
def elemDualShellQ3D (k R d : ℝ) : ℝ :=
  6 * elemShellM₁3D (R + d) d * elemGradientIntegral3D k (d / 2) +
    elemValueIntegral3D k (d / 2) * elemShellM₂3D (R + d) d

/-- Elementary upper bound for `stepConst k d (shellM₁ hR hd) (shellM₂ hR hd) Vw c`. -/
def elemStepConst3D (k R d Vw c : ℝ) : ℝ :=
  Vw * ((1 + c) * elemDualShellP3D k R d + c * elemDualShellQ3D k R d * Real.exp (d * k / 8))

theorem elemValueIntegral3D_nonneg {k d : ℝ} (hk : 0 ≤ k) (hd : 0 < d) :
    0 ≤ elemValueIntegral3D k d := by
  have := Real.pi_pos; unfold elemValueIntegral3D; positivity

theorem elemGradientIntegral3D_nonneg {k d : ℝ} (hk : 0 ≤ k) (hd : 0 < d) :
    0 ≤ elemGradientIntegral3D k d := by
  have := Real.pi_pos; unfold elemGradientIntegral3D; positivity

theorem valueIntegral_le_elem {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    valueIntegral k d ≤ elemValueIntegral3D k d := by
  have h := integral_helmholtzBoundRadial_le hk hd.ne'
  rw [abs_of_pos hd] at h
  exact h

theorem gradientIntegral_le_elem {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    gradientIntegral k d ≤ elemGradientIntegral3D k d := by
  have h := integral_weighted_helmholtzBoundRadial_le hk hd.ne'
  rw [abs_of_pos hd] at h
  exact h

theorem elemDualShellP3D_nonneg {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    0 ≤ elemDualShellP3D k R d := by
  have := elemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemShellM₂3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemValueIntegral3D_nonneg hk hd
  have := elemGradientIntegral3D_nonneg hk hd
  unfold elemDualShellP3D; positivity

theorem elemDualShellQ3D_nonneg {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    0 ≤ elemDualShellQ3D k R d := by
  have := elemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemShellM₂3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemValueIntegral3D_nonneg hk (half_pos hd)
  have := elemGradientIntegral3D_nonneg hk (half_pos hd)
  unfold elemDualShellQ3D; positivity

theorem dualShellP_le_elem {k R d : ℝ} (hk : 0 < k) (hR : 0 < R) (hd : 0 < d) :
    NoisyDualRungeRate3D.shellP k d (shellM₁ hR hd) (shellM₂ hR hd) ≤
      elemDualShellP3D k R d := by
  have hm₁ := elemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hA : 6 * shellM₁ hR hd * gradientIntegral k d ≤
      6 * elemShellM₁3D (R + d) d * elemGradientIntegral3D k d :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_elem hR hd) (by norm_num))
      (gradientIntegral_le_elem hk hd) (gradientIntegral_nonneg hk.le d) (by positivity)
  have hB : valueIntegral k d * shellM₂ hR hd ≤
      elemValueIntegral3D k d * elemShellM₂3D (R + d) d :=
    mul_le_mul (valueIntegral_le_elem hk hd) (shellM₂_le_elem hR hd) hm₂
      (elemValueIntegral3D_nonneg hk.le hd)
  unfold NoisyDualRungeRate3D.shellP elemDualShellP3D
  linarith

theorem dualShellQ_le_elem {k R d : ℝ} (hk : 0 < k) (hR : 0 < R) (hd : 0 < d) :
    NoisyDualRungeRate3D.shellQ k d (shellM₁ hR hd) (shellM₂ hR hd) ≤
      elemDualShellQ3D k R d := by
  have hm₁ := elemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hA : 6 * shellM₁ hR hd * gradientIntegral k (d / 2) ≤
      6 * elemShellM₁3D (R + d) d * elemGradientIntegral3D k (d / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_elem hR hd) (by norm_num))
      (gradientIntegral_le_elem hk (half_pos hd)) (gradientIntegral_nonneg hk.le (d / 2))
      (by positivity)
  have hB : valueIntegral k (d / 2) * shellM₂ hR hd ≤
      elemValueIntegral3D k (d / 2) * elemShellM₂3D (R + d) d :=
    mul_le_mul (valueIntegral_le_elem hk (half_pos hd)) (shellM₂_le_elem hR hd) hm₂
      (elemValueIntegral3D_nonneg hk.le (half_pos hd))
  unfold NoisyDualRungeRate3D.shellQ elemDualShellQ3D
  linarith

theorem stepConst_le_elemStepConst3D {k R d Vw c c' : ℝ} (hk : 0 < k) (hR : 0 < R) (hd : 0 < d)
    (hVw : 0 ≤ Vw) (hc : 0 ≤ c) (hcc : c ≤ c') :
    stepConst k d (shellM₁ hR hd) (shellM₂ hR hd) Vw c ≤ elemStepConst3D k R d Vw c' := by
  have hP0 : 0 ≤ NoisyDualRungeRate3D.shellP k d (shellM₁ hR hd) (shellM₂ hR hd) :=
    NoisyDualRungeRate3D.shellP_nonneg hk d
      ((norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0))
      ((norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0))
  have hQ0 : 0 ≤ NoisyDualRungeRate3D.shellQ k d (shellM₁ hR hd) (shellM₂ hR hd) :=
    NoisyDualRungeRate3D.shellQ_nonneg hk d
      ((norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0))
      ((norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0))
  have hP := dualShellP_le_elem hk hR hd
  have hQ := dualShellQ_le_elem hk hR hd
  have hc' : 0 ≤ c' := hc.trans hcc
  unfold stepConst elemStepConst3D
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hVw
  · exact mul_le_mul (by linarith) hP hP0 (by linarith)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hcc hQ hQ0 hc') (Real.exp_pos _).le

end DualShell

/-! ### Section 2: elementary 3D full-aperture noise threshold and stability rate -/

section FullAperture3D

/-- Elementary inner step constant `D₁_elem` replacing `shellM₁`, `shellM₂`, angular integrals and
`explicitResolventBound` inside `stepBar₁`. -/
def elemStepBar₁3D (k R L M : ℝ) : ℝ :=
  elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (elemResolventBound3D k R M) *
      (elemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))))

/-- Elementary outer step constant `D₂_elem` replacing `shellM₁`, `shellM₂`, angular integrals and
`explicitResolventBound` inside `stepBar₂`. -/
def elemStepBar₂3D (k R L M : ℝ) : ℝ :=
  elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (elemResolventBound3D k R M) * (2 * M * boxWaveBar R L))

/-- Elementary log threshold `ℓ₀_elem(k, R, L, M, α, γ)`. -/
def elemNoiseLogThreshold3D (k R L M α γ : ℝ) : ℝ :=
  logThreshold (cutDecay k R L γ) γ (cutScale k R ((L - 2 * R) / 8) γ)
    (3 * (R + 2 * ((L - 2 * R) / 8))) (2 / (2 * α + 3))
    (elemStepBar₁3D k R L M) (elemStepBar₂3D k R L M)
    (2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi))

/-- **100% elementary 3D full-aperture noise threshold**
`δ₀_elem(k, R, L, M, α, γ) = (k² / 4π) exp(-ℓ₀_elem)`. -/
def elemNoiseThreshold3D (k R L M α γ : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.exp (-elemNoiseLogThreshold3D k R L M α γ)

theorem elemNoiseThreshold3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ : ℝ) :
    0 < elemNoiseThreshold3D k R L M α γ := by
  have := Real.pi_pos; unfold elemNoiseThreshold3D; positivity

theorem classMassBar_mono_Λ {k R M Λ Λ' : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hΛ : Λ ≤ Λ') :
    classMassBar k R M Λ ≤ classMassBar k R M Λ' := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR) (1 / 2 : ℝ)
  have hsq : 0 ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) := Real.sqrt_nonneg _
  have hk2 : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) := by positivity
  unfold classMassBar
  gcongr

theorem stepBar₁_le_elem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L) (hM : 0 ≤ M) :
    stepBar₁ k hR hRL M (explicitResolventBound k hR M) ≤ elemStepBar₁3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (explicitResolventBound_pos hk hR hM).le
  have hΛ := explicitResolventBound_le_elem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hFb : 0 ≤ ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (by linarith)
  have hc : classMassBar k R M (explicitResolventBound k hR M) *
      (explicitResolventBound k hR M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) ≤
      classMassBar k R M (elemResolventBound3D k R M) *
        (elemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) :=
    mul_le_mul hCb (mul_le_mul_of_nonneg_right hΛ hFb) (mul_nonneg hΛ0 hFb)
      (hCb0.trans hCb)
  exact stepConst_le_elemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 (mul_nonneg hΛ0 hFb)) hc

theorem stepBar₂_le_elem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L) (hM : 0 ≤ M) :
    stepBar₂ k hR hRL M (explicitResolventBound k hR M) ≤ elemStepBar₂3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (explicitResolventBound_pos hk hR hM).le
  have hΛ := explicitResolventBound_le_elem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hBb : 0 ≤ 2 * M * boxWaveBar R L := by
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold boxWaveBar; positivity
  have hc : classMassBar k R M (explicitResolventBound k hR M) * (2 * M * boxWaveBar R L) ≤
      classMassBar k R M (elemResolventBound3D k R M) * (2 * M * boxWaveBar R L) :=
    mul_le_mul_of_nonneg_right hCb hBb
  exact stepConst_le_elemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 hBb) hc

theorem logThreshold_mono {b γ μ c κ D₁ D₁' D₂ D₂' s₀ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hμ : 0 < μ) (hD₁ : D₁ ≤ D₁') (hD₂ : D₂ ≤ D₂') :
    logThreshold b γ μ c κ D₁ D₂ s₀ ≤ logThreshold b γ μ c κ D₁' D₂' s₀ := by
  have hlog₁ : Real.log (max D₁ 1) ≤ Real.log (max D₁' 1) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max_right 1 hD₁)
  have hlog₂ : Real.log (max D₂ 1) ≤ Real.log (max D₂' 1) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max_right 1 hD₂)
  have hexp : expPowThreshold D₂ c κ ≤ expPowThreshold D₂' c κ :=
    max_le_max_right _ (mul_le_mul_of_nonneg_left hlog₂ zero_le_two)
  have hlev : levelThreshold c κ D₂ s₀ ≤ levelThreshold c κ D₂' s₀ :=
    max_le_max_left _ hexp
  have hsec0 : 0 ≤ secondCutThreshold b μ c κ D₂ s₀ :=
    (by positivity : (0 : ℝ) ≤ 5 * μ).trans (le_max_left _ _)
  have hsec : secondCutThreshold b μ c κ D₂ s₀ ≤ secondCutThreshold b μ c κ D₂' s₀ :=
    max_le_max_left _
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlev zero_le_two) hb.le)
  have hfir0 : 0 ≤ firstCutThreshold b γ μ c κ D₁ D₂ s₀ :=
    (by positivity : (0 : ℝ) ≤ 5 * μ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hfir : firstCutThreshold b γ μ c κ D₁ D₂ s₀ ≤ firstCutThreshold b γ μ c κ D₁' D₂' s₀ :=
    max_le_max
      (max_le_max_left _
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog₁ zero_le_two) hb.le))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsec0 hsec (by linarith)) zero_le_two) hb.le)
  exact Real.rpow_le_rpow hfir0 hfir (by linarith)

/-- **`δ₀_elem ≤ δ₀_explicit`**: the elementary 3D noise threshold is below the upstream one. -/
theorem elemNoiseThreshold3D_le_explicit {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) :
    elemNoiseThreshold3D k R L M α γ ≤ explicitNoiseThreshold k hR hRL M α γ := by
  have hd := shellGap_pos hRL
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hμ := (cutScale_spec hk hR.le hd.le hγ).1
  have hlog : noiseLogThreshold k hR hRL M (explicitResolventBound k hR M) α γ ≤
      elemNoiseLogThreshold3D k R L M α γ :=
    logThreshold_mono hb hγ hμ (stepBar₁_le_elem hk hR hRL hM) (stepBar₂_le_elem hk hR hRL hM)
  unfold elemNoiseThreshold3D explicitNoiseThreshold noiseThreshold
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by positivity)

/-- **3D full-aperture log stability with 100% elementary noise threshold and rate constant.** -/
theorem norm_sub_le_rate_of_noisy_farField_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < elemNoiseThreshold3D k R L M α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) :=
  fun η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob δ hδ hδt hdata =>
    norm_sub_le_rate_of_noisy_farField_explicitThreshold hk hX hR hXsub hRL hM hα hSH hγ
      η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob δ hδ
      (hδt.trans_le (elemNoiseThreshold3D_le_explicit hk hR hRL hM hγ)) hdata

/-- **Elementary 3D full-aperture stability on the passive `H^α` class** (elementary clause 10). -/
def NoisyPlaneWaveStabilityRateElem3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (_hRL : 2 * R < L) : Prop :=
  ∀ M α S_H γ : ℝ, 0 ≤ M → 0 < α → 0 ≤ S_H → 0 < γ →
    0 < elemNoiseThreshold3D k R L M α γ ∧
    ∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ → ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < elemNoiseThreshold3D k R L M α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ)

theorem noisyPlaneWaveStabilityRateElem3D {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) : NoisyPlaneWaveStabilityRateElem3D k hX hR hXsub hRL :=
  fun _ _ _ _ hM hα hSH hγ =>
    ⟨elemNoiseThreshold3D_pos hk _ _ _ _ _,
      norm_sub_le_rate_of_noisy_farField_elemThreshold hk hX hR hXsub hRL hM hα hSH hγ⟩

end FullAperture3D

/-! ### Section 3: elementary 3D limited-aperture cap rate, threshold and stability -/

section LimitedAperture3D

/-- Elementary lower bound for `capExponent ε = (1/2)^{patchStepCount 0 (ε/2) 1}` (eliminating
`Nat.ceil`). -/
def elemCapExponent3D (ε : ℝ) : ℝ := (2 : ℝ) ^ (-(4 * Real.pi / min (ε / 4) (1 / 4) + 1))

/-- Elementary product cap exponent
`κ_elem(ε₁, ε₂) = elemCapExponent3D ε₁ * elemCapExponent3D ε₂`. -/
def elemCapsExp3D (ε₁ ε₂ : ℝ) : ℝ := elemCapExponent3D ε₁ * elemCapExponent3D ε₂

/-- Elementary upper bound for `totalOpBound k hR M`. -/
def elemTotalOpBound3D (k R M : ℝ) : ℝ :=
  1 + ballVol R ^ (1 / 2 : ℝ) *
    (elemResolventBound3D k R M * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M))

/-- Elementary upper bound for `farFieldFunctionalBound k hR M`. -/
def elemFarFieldFunctionalBound3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * (ballVol R ^ (1 / 2 : ℝ) * elemTotalOpBound3D k R M)

/-- Elementary upper bound `≥ 1` for `capConst k hR M`. -/
def elemCapConst3D (k R M : ℝ) : ℝ :=
  max 1 (ballVol R ^ (1 / 2 : ℝ) * (2 * elemFarFieldFunctionalBound3D k R M) * stripConst k R)

/-- **100% elementary 3D cap-to-sphere continuation rate**
`δ^{κ_elem} · C_elem^{1 - κ_elem}`. -/
def elemCapRate3D (k R M ε₁ ε₂ δ : ℝ) : ℝ :=
  δ ^ elemCapsExp3D ε₁ ε₂ * elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)

/-- **100% elementary 3D limited-aperture noise threshold** (below `1`, ensuring
`elemCapRate3D δ < elemNoiseThreshold3D`). -/
def elemCapNoiseThreshold3D (k R L M α γ ε₁ ε₂ : ℝ) : ℝ :=
  min 1 ((elemNoiseThreshold3D k R L M α γ /
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂))

theorem elemCapExponent3D_pos (ε : ℝ) : 0 < elemCapExponent3D ε :=
  Real.rpow_pos_of_pos two_pos _

theorem elemCapExponent3D_le_capExponent {ε : ℝ} (hε : 0 < ε) :
    elemCapExponent3D ε ≤ capExponent ε := by
  have hπ := Real.pi_pos
  have hmin : 0 < min (ε / 4) (1 / 4) := lt_min (by positivity) (by norm_num)
  set X := 4 * Real.pi / min (ε / 4) (1 / 4) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hceil : (patchStepCount 0 (ε / 2) 1 : ℝ) ≤ X + 1 := by
    unfold patchStepCount
    have hEq : (ε / 2 - 0) / 2 = ε / 4 := by ring
    rw [hEq, ← hXdef]
    exact (Nat.ceil_lt_add_one hX0).le
  have hcap : capExponent ε = (2 : ℝ) ^ (-(patchStepCount 0 (ε / 2) 1 : ℝ)) := by
    unfold capExponent
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [hcap, elemCapExponent3D, ← hXdef]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem elemCapsExp3D_pos (ε₁ ε₂ : ℝ) : 0 < elemCapsExp3D ε₁ ε₂ :=
  mul_pos (elemCapExponent3D_pos _) (elemCapExponent3D_pos _)

theorem elemCapsExp3D_le_capsExp3D {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    elemCapsExp3D ε₁ ε₂ ≤ capsExp3D ε₁ ε₂ :=
  mul_le_mul (elemCapExponent3D_le_capExponent hε₁) (elemCapExponent3D_le_capExponent hε₂)
    (elemCapExponent3D_pos _).le (capExponent_pos _).le

theorem elemCapsExp3D_le_one {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    elemCapsExp3D ε₁ ε₂ ≤ 1 :=
  (elemCapsExp3D_le_capsExp3D hε₁ hε₂).trans
    ((mul_le_of_le_one_left (capExponent_pos _).le (capExponent_le_one _)).trans
      (capExponent_le_one _))

theorem totalOpBound_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    totalOpBound k hR M ≤ elemTotalOpBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hΛ := explicitResolventBound_le_elem hk hR hM
  have hfac : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M := by positivity
  unfold totalOpBound elemTotalOpBound3D
  gcongr

theorem elemTotalOpBound3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemTotalOpBound3D k R M :=
  (totalOpBound_pos hk hR hM).trans_le (totalOpBound_le_elem hk hR hM)

theorem farFieldFunctionalBound_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    farFieldFunctionalBound k hR M ≤ elemFarFieldFunctionalBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hT := totalOpBound_le_elem hk hR hM
  unfold farFieldFunctionalBound elemFarFieldFunctionalBound3D
  gcongr

theorem one_le_elemCapConst3D (k R M : ℝ) : 1 ≤ elemCapConst3D k R M := le_max_left _ _

theorem elemCapConst3D_pos (k R M : ℝ) : 0 < elemCapConst3D k R M :=
  zero_lt_one.trans_le (one_le_elemCapConst3D k R M)

theorem capConst_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    capConst k hR M ≤ elemCapConst3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hS := (stripConst_pos k R).le
  have hF := farFieldFunctionalBound_le_elem hk hR hM
  unfold capConst elemCapConst3D
  refine le_trans ?_ (le_max_right _ _)
  gcongr

theorem capRate_le_elem {k R M ε₁ ε₂ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    capRate k hR M ε₁ ε₂ δ ≤ elemCapRate3D k R M ε₁ ε₂ δ := by
  have hκle : elemCapsExp3D ε₁ ε₂ ≤ capExponent ε₁ * capExponent ε₂ :=
    elemCapsExp3D_le_capsExp3D hε₁ hε₂
  have hC0 : 0 ≤ capConst k hR M := by
    have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    have hT := (totalOpBound_pos hk hR hM).le
    have hS := (stripConst_pos k R).le
    unfold capConst farFieldFunctionalBound; positivity
  have hC := capConst_le_elem hk hR hM
  have hC1 := one_le_elemCapConst3D k R M
  have h1 : capRate k hR M ε₁ ε₂ δ ≤
      holderStep (capExponent ε₂) (elemCapConst3D k R M)
        (holderStep (capExponent ε₁) (elemCapConst3D k R M) δ) := by
    unfold capRate
    refine holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hC
      (holderStep_nonneg hC0 hδ0.le) ?_
    exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hC hδ0.le le_rfl
  rw [holderStep_holderStep (zero_lt_one.trans_le hC1) hδ0.le] at h1
  refine h1.trans ?_
  unfold holderStep elemCapRate3D
  have hd : δ ^ (capExponent ε₁ * capExponent ε₂) ≤ δ ^ elemCapsExp3D ε₁ ε₂ :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hκle
  have hCc : elemCapConst3D k R M ^ (1 - capExponent ε₁ * capExponent ε₂) ≤
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
  exact mul_le_mul hd hCc (Real.rpow_nonneg (zero_le_one.trans hC1) _)
    (Real.rpow_nonneg hδ0.le _)

theorem elemCapRate3D_pos (k R M ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < elemCapRate3D k R M ε₁ ε₂ δ :=
  mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) _)

theorem elemCapNoiseThreshold3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ ε₁ ε₂ : ℝ) :
    0 < elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ := by
  have h1 := elemNoiseThreshold3D_pos hk R L M α γ
  have h2 := Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  unfold elemCapNoiseThreshold3D
  exact lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos h1 h2) _)

theorem elemCapRate3D_lt_elemNoiseThreshold3D {k : ℝ} (hk : 0 < k) (R L M α γ ε₁ ε₂ : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδt : δ < elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂) :
    elemCapRate3D k R M ε₁ ε₂ δ < elemNoiseThreshold3D k R L M α γ := by
  have hκ := elemCapsExp3D_pos ε₁ ε₂
  have hCκ := Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  have hq : 0 ≤ elemNoiseThreshold3D k R L M α γ /
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    (div_pos (elemNoiseThreshold3D_pos hk R L M α γ) hCκ).le
  have hδ2 : δ < (elemNoiseThreshold3D k R L M α γ /
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂) :=
    hδt.trans_le (min_le_right _ _)
  have h1 := Real.rpow_lt_rpow hδ hδ2 hκ
  rw [← Real.rpow_mul hq, one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  unfold elemCapRate3D
  exact (lt_div_iff₀ hCκ).mp h1

/-- **Quantitative 3D limited-aperture continuation with 100% elementary cap rate** (for
`0 < δ ≤ 1`). -/
theorem norm_farFieldData_sub_le_elemCapRate {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂) (hM₁ : ‖η₁‖ ≤ M)
    (hM₂ : ‖η₂‖ ≤ M) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤
      elemCapRate3D k R M ε₁ ε₂ δ :=
  (norm_farFieldData_sub_le_capRate hk hX hR hXsub hM η₁ η₂ hp₁ hp₂ hM₁ hM₂ hq₁ hq₂ hε₁ hε₂
    hδ0.le hcap ω θ hω hθ).trans (capRate_le_elem hk hR hM hε₁ hε₂ hδ0 hδ1)

/-- **3D limited-aperture log stability with 100% elementary threshold, cap rate and constant.** -/
theorem norm_sub_le_rate_of_caps_elem {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂) (hM₁ : ‖η₁‖ ≤ M)
    (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hHα : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδt : δ < elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * elemCapRate3D k R M ε₁ ε₂ δ)) ^ (-rateExponent α γ) := by
  have hδ1 : δ ≤ 1 := (hδt.trans_le (min_le_left _ _)).le
  exact norm_sub_le_rate_of_noisy_farField_elemThreshold hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hHα (elemCapRate3D k R M ε₁ ε₂ δ)
    (elemCapRate3D_pos k R M ε₁ ε₂ hδ)
    (elemCapRate3D_lt_elemNoiseThreshold3D hk R L M α γ ε₁ ε₂ hδ.le hδt)
    fun θ ω hθ hω => norm_farFieldData_sub_le_elemCapRate hk hX hR hXsub hM η₁ η₂ hp₁ hp₂
      hM₁ hM₂ hq₁ hq₂ hε₁ hε₂ hδ hδ1 hcap ω θ hω hθ

end LimitedAperture3D

/-! ### Section 4: elementary 3D Sobolev-scaling stability (full aperture and open caps) -/

section Sobolev3D

/-- Elementary 3D full-aperture Sobolev noise level. -/
def elemFullNoiseLevel3D (k R L M α γ : ℝ) : ℝ :=
  min (elemNoiseThreshold3D k R L M α γ / 2) (min ((k ^ 2 / (4 * Real.pi)) ^ 2) (1 / 2))

/-- Elementary 3D limited-aperture (caps) Sobolev noise level. -/
def elemCapsNoiseLevel3D (k R L M α γ ε₁ ε₂ : ℝ) : ℝ :=
  min (elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ / 2)
    (min ((min (elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂))⁻¹
      ((k ^ 2 / (4 * Real.pi)) ^ 2)) ^ (elemCapsExp3D ε₁ ε₂ / 2)⁻¹) (1 / 2))

/-- Elementary 3D limited-aperture (caps) Sobolev constant. -/
def elemCapsConst3D (k R L M S_H α γ ε₁ ε₂ : ℝ) : ℝ :=
  rateConst k R L M (2 * S_H) α γ * (elemCapsExp3D ε₁ ε₂ / 4) ^ (-rateExponent α γ)

theorem elemFullNoiseLevel3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ : ℝ) :
    0 < elemFullNoiseLevel3D k R L M α γ :=
  lt_min (half_pos (elemNoiseThreshold3D_pos hk R L M α γ))
    (lt_min (by positivity) (by norm_num))

theorem elemFullNoiseLevel3D_le {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hγ : 0 < γ) :
    elemFullNoiseLevel3D k R L M α γ ≤ fullNoiseLevel3D k hR hRL M α γ :=
  min_le_min (div_le_div_of_nonneg_right (elemNoiseThreshold3D_le_explicit hk hR hRL hM hγ)
    zero_le_two) le_rfl

theorem elemCapsNoiseLevel3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ ε₁ ε₂ : ℝ) :
    0 < elemCapsNoiseLevel3D k R L M α γ ε₁ ε₂ := by
  have hA0 : 0 < elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) _
  exact lt_min (half_pos (elemCapNoiseThreshold3D_pos hk R L M α γ ε₁ ε₂))
    (lt_min (Real.rpow_pos_of_pos (lt_min (inv_pos.mpr hA0) (by positivity)) _) (by norm_num))

/-- **3D full aperture, `L²` norm, elementary threshold and constant.** -/
theorem norm_sub_le_log_full3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {η₁ η₂ : LInfR3 X}
    (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂) {δ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemFullNoiseLevel3D k R L M α γ)
    (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ) :=
  norm_sub_le_log_full3D hk hX hR hXsub hRL hα hSH hγ h₁ h₂ hδ
    (hδ₀.trans (elemFullNoiseLevel3D_le hk hR hRL ((norm_nonneg _).trans h₁.bound) hγ)) hdata

/-- **3D full aperture, `Ḣ^s` seminorm (`α`-scaling), elementary threshold and constant.** -/
theorem integral_weighted_fourier_sub_le_full3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ s : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) (hs : 0 ≤ s)
    (hsα : s ≤ α) {η₁ η₂ : LInfR3 X} (h₁ : InSobolevClass3D X M α S_H η₁)
    (h₂ : InSobolevClass3D X M α S_H η₂) {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemFullNoiseLevel3D k R L M α γ) (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    ∫ ζ : R3, ‖ζ‖ ^ (2 * s) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤
      (fullConst3D k R L M S_H α γ ^ 2 + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent (rateExponent α γ) α s)) :=
  integral_weighted_fourier_sub_le_full3D hk hX hR hXsub hRL hα hSH hγ hs hsα h₁ h₂ hδ
    (hδ₀.trans (elemFullNoiseLevel3D_le hk hR hRL ((norm_nonneg _).trans h₁.bound) hγ)) hdata

/-- **3D full aperture, Sobolev logarithmic-type bound (elementary).** -/
theorem sobolevLogStabilityBound_full3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ)
      (fun η₁ η₂ : LInfR3 X =>
        ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖)
      (fullConst3D k R L M S_H α γ) (rateExponent α γ) (elemFullNoiseLevel3D k R L M α γ) :=
  ⟨rateExponent_pos' hα hγ, elemFullNoiseLevel3D_pos hk R L M α γ,
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),
    fun _ hδ hδ₀ _ _ h => norm_sub_le_log_full3D_elementary hk hX hR hXsub hRL hα hSH hγ
      h.1 h.2.1 hδ hδ₀ h.2.2⟩

/-- **3D limited aperture (caps), `L²` norm, 100% elementary threshold and constant.** -/
theorem norm_sub_le_log_caps3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {η₁ η₂ : LInfR3 X}
    (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemCapsNoiseLevel3D k R L M α γ ε₁ ε₂)
    (hcap : CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      elemCapsConst3D k R L M S_H α γ ε₁ ε₂ * (Real.log δ⁻¹) ^ (-rateExponent α γ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h₁.bound
  set κ := elemCapsExp3D ε₁ ε₂ with hκdef
  have hκ0 : 0 < κ := elemCapsExp3D_pos ε₁ ε₂
  set A := elemCapConst3D k R M ^ (1 - κ) with hAdef
  have hA0 : 0 < A := Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) _
  have ha0 : 0 < k ^ 2 / (4 * Real.pi) := by positivity
  have hm0 : 0 < min A⁻¹ ((k ^ 2 / (4 * Real.pi)) ^ 2) := lt_min (inv_pos.mpr hA0) (by positivity)
  have hsob := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have hthr := elemCapNoiseThreshold3D_pos hk R L M α γ ε₁ ε₂
  have hδt : δ < elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ := by
    have := hδ₀.trans (min_le_left _ _); linarith
  have hδm : δ ≤ (min A⁻¹ ((k ^ 2 / (4 * Real.pi)) ^ 2)) ^ (κ / 2)⁻¹ :=
    hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ < 1 := by
    have := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hℓ := log_inv_pos_of_lt_one hδ hδ1
  have hpow : δ ^ (κ / 2) ≤ min A⁻¹ ((k ^ 2 / (4 * Real.pi)) ^ 2) := by
    have := Real.rpow_le_rpow hδ.le hδm (by positivity : (0 : ℝ) ≤ κ / 2)
    rwa [Real.rpow_inv_rpow hm0.le (by positivity)] at this
  have hhalf : δ ^ (κ / 2) * A ≤ 1 := by
    calc δ ^ (κ / 2) * A ≤ A⁻¹ * A :=
          mul_le_mul_of_nonneg_right (hpow.trans (min_le_left _ _)) hA0.le
      _ = 1 := inv_mul_cancel₀ hA0.ne'
  have hsplit : δ ^ κ = δ ^ (κ / 2) * δ ^ (κ / 2) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  have hx0 : 0 < δ ^ κ * A := mul_pos (Real.rpow_pos_of_pos hδ _) hA0
  have hxle : δ ^ κ * A ≤ (k ^ 2 / (4 * Real.pi)) ^ 2 := by
    rw [hsplit, mul_assoc]
    calc δ ^ (κ / 2) * (δ ^ (κ / 2) * A) ≤ δ ^ (κ / 2) * 1 :=
          mul_le_mul_of_nonneg_left hhalf (Real.rpow_pos_of_pos hδ _).le
      _ ≤ _ := by rw [mul_one]; exact hpow.trans (min_le_right _ _)
  have hB := half_log_inv_le_log_div ha0 hx0 hxle
  have hC := half_mul_log_inv_le hδ hA0 hhalf
  have hlog : κ / 4 * Real.log δ⁻¹ ≤
      Real.log (k ^ 2 / (4 * Real.pi * elemCapRate3D k R M ε₁ ε₂ δ)) := by
    have hrate : elemCapRate3D k R M ε₁ ε₂ δ = δ ^ κ * A := rfl
    rw [hrate, ← div_div]
    linarith
  have hmain := norm_sub_le_rate_of_caps_elem hk hX hR hXsub hRL hM hα
    (by positivity : (0 : ℝ) ≤ 2 * S_H) hγ η₁ η₂ h₁.passive h₂.passive h₁.bound h₂.bound
    hsob.1 hsob.2 hq₁ hq₂ hε₁ hε₂ hδ hδt hcap
  have hr := rpow_neg_le_of_mul_le (by positivity : (0 : ℝ) < κ / 4) hℓ
    (rateExponent_pos' hα hγ).le hlog
  have hCn := rateConst_nonneg' hk hR hRL hM (by positivity : (0 : ℝ) ≤ 2 * S_H) α hγ
  calc _ ≤ rateConst k R L M (2 * S_H) α γ *
        Real.log (k ^ 2 / (4 * Real.pi * elemCapRate3D k R M ε₁ ε₂ δ)) ^ (-rateExponent α γ) :=
      hmain
    _ ≤ rateConst k R L M (2 * S_H) α γ *
        ((κ / 4) ^ (-rateExponent α γ) * (Real.log δ⁻¹) ^ (-rateExponent α γ)) :=
      mul_le_mul_of_nonneg_left hr hCn
    _ = _ := by rw [elemCapsConst3D, ← hκdef]; ring

/-- **3D limited aperture (caps), `Ḣ^s` seminorm (`α`-scaling), 100% elementary.** -/
theorem integral_weighted_fourier_sub_le_caps3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ s : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) (hs : 0 ≤ s)
    (hsα : s ≤ α) {η₁ η₂ : LInfR3 X} (h₁ : InSobolevClass3D X M α S_H η₁)
    (h₂ : InSobolevClass3D X M α S_H η₂) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemCapsNoiseLevel3D k R L M α γ ε₁ ε₂)
    (hcap : CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ) :
    ∫ ζ : R3, ‖ζ‖ ^ (2 * s) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤
      (elemCapsConst3D k R L M S_H α γ ε₁ ε₂ ^ 2 + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent (rateExponent α γ) α s)) := by
  have hδ1 : δ < 1 := by
    have := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hℓ := log_inv_pos_of_lt_one hδ hδ1
  have hmem := memLp_two_contrastExt hX hR hXsub (η₁ - η₂)
  have hN := norm_sub_le_log_caps3D_elementary hk hX hR hXsub hRL hα hSH hγ h₁ h₂
    hq₁ hq₂ hε₁ hε₂ hδ hδ₀ hcap
  have hE := sq_le_of_le_mul_rpow (norm_nonneg _) hℓ.le hN
  rw [norm_toLp_sq_eq_integral hmem] at hE
  have hS := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (integrable_contrastExt hX hR hXsub (η₁ - η₂)) hmem hs hsα ht) hE
  rwa [show 2 * rateExponent α γ * (1 - s / α) =
    2 * sobolevScaleExponent (rateExponent α γ) α s by
      unfold sobolevScaleExponent; ring] at key

/-- **3D limited aperture (caps), Sobolev logarithmic-type bound (100% elementary).** -/
theorem sobolevLogStabilityBound_caps3D_elementary {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
        CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ)
      (fun η₁ η₂ : LInfR3 X =>
        ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖)
      (elemCapsConst3D k R L M S_H α γ ε₁ ε₂) (rateExponent α γ)
      (elemCapsNoiseLevel3D k R L M α γ ε₁ ε₂) :=
  ⟨rateExponent_pos' hα hγ, elemCapsNoiseLevel3D_pos hk R L M α γ ε₁ ε₂,
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),
    fun _ hδ hδ₀ _ _ h => norm_sub_le_log_caps3D_elementary hk hX hR hXsub hRL hα hSH hγ
      h.1 h.2.1 hq₁ hq₂ hε₁ hε₂ hδ hδ₀ h.2.2⟩

end Sobolev3D

/-! ### Section 5: elementary 3D choice-free cap continuation and limited-aperture threshold -/

section CapContinuationAndRecon3D

/-- Elementary upper bound for `coeffBound k hR M`. -/
def elemCoeffBound3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * elemTotalOpBound3D k R M *
    (ballVol R ^ (1 / 2 : ℝ) * ballVol R ^ (1 / 2 : ℝ))

/-- Elementary upper bound for `taylorTail k R (schedDeg k R δ)`: `2 e^{2kR} 2^{-1/δ}`
(eliminating `Nat.ceil` and `Nat.factorial`). -/
def elemTaylorTail3D (k R δ : ℝ) : ℝ :=
  2 * Real.exp (2 * (k * R)) * (2 : ℝ) ^ (-δ⁻¹)

/-- Elementary upper bound for `approxErr k hR M (schedDeg k R δ)`. -/
def elemApproxErr3D (k R M δ : ℝ) : ℝ :=
  elemCoeffBound3D k R M * (elemTaylorTail3D k R δ * (2 + elemTaylorTail3D k R δ))

/-- Elementary upper bound for `rateCc k hR M`. -/
def elemRateCc3D (k R M : ℝ) : ℝ := 2 * elemCoeffBound3D k R M + 2

/-- Elementary upper bound `≥ 1` for `contConst k hR M (rateCc k hR M)`. -/
def elemContConst3D (k R M : ℝ) : ℝ :=
  max 1 (ballVol R ^ (1 / 2 : ℝ) * elemFarFieldFunctionalBound3D k R M * stripConst k R +
    polyStrip k R (elemRateCc3D k R M))

/-- Elementary upper bound for `capContArcErr k hR M ε₁ ε₂ δ`. -/
def elemCapContArcErr3D (k R M ε₁ ε₂ δ : ℝ) : ℝ :=
  2 * δ + 3 * elemApproxErr3D k R M δ + 2 * δ * Real.exp (3 * (k * R) * 1) ^ 2 +
    (elemRateCc3D k R M + elemCoeffBound3D k R M) * Real.exp (3 * (k * R) * 2) ^ 2 *
      (4 * schedStep ε₁ ε₂ δ)

/-- **100% elementary 3D choice-free cap continuation rate** (eliminating `explicitResolventBound`,
`Nat.ceil` and `Nat.factorial`). -/
def elemCapContinueRate3D (k R M ε₁ ε₂ δ : ℝ) : ℝ :=
  holderStep (elemCapExponent3D ε₂) (elemContConst3D k R M)
    (holderStep (elemCapExponent3D ε₁) (elemContConst3D k R M)
      (min 1 (elemCapContArcErr3D k R M ε₁ ε₂ δ))) +
    (elemCapContArcErr3D k R M ε₁ ε₂ δ) * elemContConst3D k R M

theorem coeffBound_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    coeffBound k hR M ≤ elemCoeffBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hT := totalOpBound_le_elem hk hR hM
  unfold coeffBound elemCoeffBound3D
  gcongr

theorem elemCoeffBound3D_nonneg {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 ≤ elemCoeffBound3D k R M :=
  (coeffBound_nonneg hk hR hM).trans (coeffBound_le_elem hk hR hM)

theorem taylorTail_schedDeg_le_elem {k R δ : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (_hδ : 0 < δ) :
    taylorTail k R (schedDeg k R δ) ≤ elemTaylorTail3D k R δ := by
  set N := schedDeg k R δ
  have h2a : 0 ≤ 2 * (k * R) := by positivity
  have hterm : (2 * (k * R)) ^ N / (N.factorial : ℝ) ≤ Real.exp (2 * (k * R)) := by
    have hsum := Real.sum_le_exp_of_nonneg h2a (N + 1)
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    exact (Finset.single_le_sum (f := fun i => (2 * (k * R)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem).trans hsum
  have hsplit : monoScale k R N =
      ((2 * (k * R)) ^ N / (N.factorial : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) := by
    unfold monoScale
    rw [mul_pow, mul_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
    ring
  have hN : δ⁻¹ ≤ (N : ℝ) := by
    have h1 : δ⁻¹ ≤ (⌈δ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈δ⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_left _ _
    exact h1.trans h2
  have hpow : (2 : ℝ) ^ (-(N : ℝ)) ≤ (2 : ℝ) ^ (-δ⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hN)
  unfold taylorTail elemTaylorTail3D
  rw [hsplit]
  have h1 : (2 * (k * R)) ^ N / (N.factorial : ℝ) * (2 : ℝ) ^ (-(N : ℝ)) ≤
      Real.exp (2 * (k * R)) * (2 : ℝ) ^ (-δ⁻¹) :=
    mul_le_mul hterm hpow (Real.rpow_nonneg zero_le_two _) (Real.exp_pos _).le
  linarith

theorem approxErr_schedDeg_le_elem {k R M δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hδ : 0 < δ) :
    approxErr k hR M (schedDeg k R δ) ≤ elemApproxErr3D k R M δ := by
  have ht0 := taylorTail_nonneg hk.le hR.le (schedDeg k R δ)
  have ht := taylorTail_schedDeg_le_elem hk.le hR.le hδ
  have hc0 := coeffBound_nonneg hk hR hM
  have hc := coeffBound_le_elem hk hR hM
  unfold approxErr elemApproxErr3D
  exact mul_le_mul hc (mul_le_mul ht (by linarith) (by linarith) (ht0.trans ht))
    (by positivity) (hc0.trans hc)

theorem contConst_rateCc_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    contConst k hR M (rateCc k hR M) ≤ elemContConst3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hS := (stripConst_pos k R).le
  have hF := farFieldFunctionalBound_le_elem hk hR hM
  have hCc : rateCc k hR M ≤ elemRateCc3D k R M := by
    unfold rateCc elemRateCc3D; linarith [coeffBound_le_elem hk hR hM]
  unfold contConst elemContConst3D polyStrip
  refine le_trans (add_le_add ?_ ?_) (le_max_right _ _)
  · gcongr
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCc (Real.exp_pos _).le) (Real.exp_pos _).le

theorem capContArcErr_le_elem {k R M ε₁ ε₂ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) :
    capContArcErr k hR M ε₁ ε₂ δ ≤ elemCapContArcErr3D k R M ε₁ ε₂ δ := by
  have ha := approxErr_schedDeg_le_elem hk hR hM hδ
  have hc := coeffBound_le_elem hk hR hM
  have hstep : 0 ≤ schedStep ε₁ ε₂ δ := by
    unfold schedStep
    exact le_min (le_min hδ.le (by norm_num)) (div_nonneg (le_min hε₁.le hε₂.le) (by norm_num))
  unfold capContArcErr elemCapContArcErr3D rateCc elemRateCc3D
  have h4 : (2 * coeffBound k hR M + 2 + coeffBound k hR M) *
      Real.exp (3 * (k * R) * 2) ^ 2 * (4 * schedStep ε₁ ε₂ δ) ≤
      (2 * elemCoeffBound3D k R M + 2 + elemCoeffBound3D k R M) *
        Real.exp (3 * (k * R) * 2) ^ 2 * (4 * schedStep ε₁ ε₂ δ) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by linarith)
    linarith
  linarith

theorem capContinueRate_le_elem {k R M ε₁ ε₂ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) :
    capContinueRate k hR M ε₁ ε₂ δ ≤ elemCapContinueRate3D k R M ε₁ ε₂ δ := by
  set C := contConst k hR M (rateCc k hR M)
  set C' := elemContConst3D k R M
  set E := capContArcErr k hR M ε₁ ε₂ δ
  set E' := elemCapContArcErr3D k R M ε₁ ε₂ δ
  have hC0 : 0 ≤ C :=
    contConst_nonneg hk hR hM (by unfold rateCc; linarith [coeffBound_nonneg hk hR hM])
  have hCC : C ≤ C' := contConst_rateCc_le_elem hk hR hM
  have hC1 : 1 ≤ C' := le_max_left _ _
  have hE0 : 0 ≤ E := by
    have h1 := approxErr_nonneg hk hR hM (schedDeg k R δ)
    have h2 := coeffBound_nonneg hk hR hM
    have h3 : 0 ≤ schedStep ε₁ ε₂ δ := by
      unfold schedStep
      exact le_min (le_min hδ.le (by norm_num)) (div_nonneg (le_min hε₁.le hε₂.le) (by norm_num))
    unfold E capContArcErr rateCc; positivity
  have hEE : E ≤ E' := capContArcErr_le_elem hk hR hM hε₁ hε₂ hδ
  have hE'0 : 0 ≤ E' := hE0.trans hEE
  have h1 : capContinueRate k hR M ε₁ ε₂ δ ≤
      holderStep (capExponent ε₂) C' (holderStep (capExponent ε₁) C' E') := by
    unfold capContinueRate
    refine holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC
      (holderStep_nonneg hC0 hE0) ?_
    exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC hE0 hEE
  unfold elemCapContinueRate3D
  rcases le_or_gt E' 1 with hle1 | hgt1
  · have hmin : min 1 E' = E' := min_eq_right hle1
    rw [hmin]
    have hκ₁ := elemCapExponent3D_le_capExponent hε₁
    have hκ₂ := elemCapExponent3D_le_capExponent hε₂
    have hκ₁0 := (elemCapExponent3D_pos ε₁).le
    have hκ₂0 := (elemCapExponent3D_pos ε₂).le
    have hκ₁1 : capExponent ε₁ ≤ 1 := capExponent_le_one _
    have hκ₂1 : capExponent ε₂ ≤ 1 := capExponent_le_one _
    have hcomb : holderStep (capExponent ε₂) C' (holderStep (capExponent ε₁) C' E') =
        E' ^ (capExponent ε₁ * capExponent ε₂) * C' ^ (1 - capExponent ε₁ * capExponent ε₂) :=
      holderStep_holderStep (zero_lt_one.trans_le hC1) hE'0
    have hcomb' : holderStep (elemCapExponent3D ε₂) C' (holderStep (elemCapExponent3D ε₁) C' E') =
        E' ^ (elemCapExponent3D ε₁ * elemCapExponent3D ε₂) *
          C' ^ (1 - elemCapExponent3D ε₁ * elemCapExponent3D ε₂) :=
      holderStep_holderStep (zero_lt_one.trans_le hC1) hE'0
    have hprod_le : elemCapExponent3D ε₁ * elemCapExponent3D ε₂ ≤
        capExponent ε₁ * capExponent ε₂ :=
      mul_le_mul hκ₁ hκ₂ hκ₂0 (capExponent_pos _).le
    have hEpow : E' ^ (capExponent ε₁ * capExponent ε₂) ≤
        E' ^ (elemCapExponent3D ε₁ * elemCapExponent3D ε₂) := by
      rcases eq_or_lt_of_le hE'0 with h0 | hpos
      · rw [← h0, Real.zero_rpow (mul_pos (capExponent_pos _) (capExponent_pos _)).ne',
          Real.zero_rpow (mul_pos (elemCapExponent3D_pos _) (elemCapExponent3D_pos _)).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hprod_le
    have hCpow : C' ^ (1 - capExponent ε₁ * capExponent ε₂) ≤
        C' ^ (1 - elemCapExponent3D ε₁ * elemCapExponent3D ε₂) :=
      Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
    have hmid : holderStep (capExponent ε₂) C' (holderStep (capExponent ε₁) C' E') ≤
        holderStep (elemCapExponent3D ε₂) C' (holderStep (elemCapExponent3D ε₁) C' E') := by
      rw [hcomb, hcomb']
      exact mul_le_mul hEpow hCpow (Real.rpow_nonneg (zero_le_one.trans hC1) _)
        (Real.rpow_nonneg hE'0 _)
    have hadd : 0 ≤ E' * C' := mul_nonneg hE'0 (zero_le_one.trans hC1)
    linarith [h1.trans hmid]
  · have hcomb : holderStep (capExponent ε₂) C' (holderStep (capExponent ε₁) C' E') =
        E' ^ (capExponent ε₁ * capExponent ε₂) * C' ^ (1 - capExponent ε₁ * capExponent ε₂) :=
      holderStep_holderStep (zero_lt_one.trans_le hC1) hE'0
    have hκ0 : 0 ≤ capExponent ε₁ * capExponent ε₂ :=
      (mul_pos (capExponent_pos _) (capExponent_pos _)).le
    have hκ1 : capExponent ε₁ * capExponent ε₂ ≤ 1 :=
      (mul_le_of_le_one_left (capExponent_pos _).le (capExponent_le_one _)).trans
        (capExponent_le_one _)
    have hEp : E' ^ (capExponent ε₁ * capExponent ε₂) ≤ E' := by
      calc E' ^ (capExponent ε₁ * capExponent ε₂) ≤ E' ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hgt1.le hκ1
        _ = E' := Real.rpow_one E'
    have hCp : C' ^ (1 - capExponent ε₁ * capExponent ε₂) ≤ C' := by
      calc C' ^ (1 - capExponent ε₁ * capExponent ε₂) ≤ C' ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
        _ = C' := Real.rpow_one C'
    have hprod : holderStep (capExponent ε₂) C' (holderStep (capExponent ε₁) C' E') ≤ E' * C' := by
      rw [hcomb]
      exact mul_le_mul hEp hCp (Real.rpow_nonneg (zero_le_one.trans hC1) _) hE'0
    have hhs0 : 0 ≤ holderStep (elemCapExponent3D ε₂) C'
        (holderStep (elemCapExponent3D ε₁) C' (min 1 E')) :=
      holderStep_nonneg (zero_le_one.trans hC1)
        (holderStep_nonneg (zero_le_one.trans hC1) (le_min zero_le_one hE'0))
    linarith [h1.trans hprod]

/-- **Choice-free 3D cap continuation with 100% elementary error rate.** -/
theorem norm_capContinueChoiceFree_sub_le_elementary {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖capContinue k hR M p₁ p₂ ε₁ ε₂ δ A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
      elemCapContinueRate3D k R M ε₁ ε₂ δ :=
  (norm_capContinueChoiceFree_sub_le hk hX hR hXsub hM η hp hηM hq₁ hq₂ hε₁ hε₂ hδ hδ1 hA
    ω θ hω hθ).trans (capContinueRate_le_elem hk hR hM hε₁ hε₂ hδ)

theorem tendsto_elemCapContArcErr3D (k R M : ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    Tendsto (elemCapContArcErr3D k R M ε₁ ε₂) (𝓝[>] 0) (𝓝 0) := by
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun δ : ℝ => (2 : ℝ) ^ (-δ⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp : Tendsto (fun δ : ℝ => Real.exp (-(Real.log 2 * δ⁻¹))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hlog)
    refine hexp.congr fun δ => ?_
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  have htail : Tendsto (elemTaylorTail3D k R) (𝓝[>] 0) (𝓝 0) := by
    unfold elemTaylorTail3D
    simpa using hpow.const_mul (2 * Real.exp (2 * (k * R)))
  have happrox : Tendsto (elemApproxErr3D k R M) (𝓝[>] 0) (𝓝 0) := by
    unfold elemApproxErr3D
    simpa using (htail.mul (htail.const_add 2)).const_mul (elemCoeffBound3D k R M)
  have hc : 0 < min ε₁ ε₂ / 8 := div_pos (lt_min hε₁ hε₂) (by norm_num)
  have hstep : Tendsto (fun δ : ℝ => schedStep ε₁ ε₂ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun δ : ℝ => schedStep ε₁ ε₂ δ := by
      unfold schedStep; fun_prop
    have h0 : schedStep ε₁ ε₂ 0 = 0 := by
      unfold schedStep
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), min_eq_left hc.le]
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  unfold elemCapContArcErr3D
  simpa using (((hδ.const_mul 2).add (happrox.const_mul 3)).add
    ((hδ.const_mul 2).mul_const (Real.exp (3 * (k * R) * 1) ^ 2))).add
    ((hstep.const_mul 4).const_mul
      ((elemRateCc3D k R M + elemCoeffBound3D k R M) * Real.exp (3 * (k * R) * 2) ^ 2))

/-- **The elementary 3D choice-free cap continuation rate tends to `0` as `δ → 0⁺`.** -/
theorem tendsto_elemCapContinueRate3D (k R M : ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    Tendsto (elemCapContinueRate3D k R M ε₁ ε₂) (𝓝[>] 0) (𝓝 0) := by
  have herr := tendsto_elemCapContArcErr3D k R M hε₁ hε₂
  have hmin : Tendsto (fun δ => min 1 (elemCapContArcErr3D k R M ε₁ ε₂ δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min herr
  have h1 := tendsto_holderStep (C := elemContConst3D k R M) (elemCapExponent3D_pos ε₂)
    (tendsto_holderStep (C := elemContConst3D k R M) (elemCapExponent3D_pos ε₁) hmin)
  have h2 : Tendsto (fun δ => elemCapContArcErr3D k R M ε₁ ε₂ δ * elemContConst3D k R M)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using herr.mul_const (elemContConst3D k R M)
  unfold elemCapContinueRate3D
  simpa using h1.add h2

/-- **100% elementary data threshold for 3D limited-aperture data-only reconstruction**
(below `capDataThreshold` and `1/2`, ensuring `2δ ≤ 1` and `capLevel δ ≤ exp(-choiceT₀³)`). -/
def elemCapDataThreshold3D (k R M L ε₁ ε₂ : ℝ) : ℝ :=
  min (1 / 2)
    ((Real.exp (-(choiceT₀ k L M ^ 3)) /
        elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂) / 2)

theorem elemCapDataThreshold3D_pos (k R M L ε₁ ε₂ : ℝ) :
    0 < elemCapDataThreshold3D k R M L ε₁ ε₂ := by
  have hC := Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  unfold elemCapDataThreshold3D
  exact lt_min (by norm_num)
    (div_pos (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hC) _) two_pos)

theorem elemCapDataThreshold3D_le {k R M L ε₁ ε₂ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 < M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    elemCapDataThreshold3D k R M L ε₁ ε₂ ≤ capDataThreshold k hR M L ε₁ ε₂ := by
  set δ := elemCapDataThreshold3D k R M L ε₁ ε₂
  have hδ0 : 0 < δ := elemCapDataThreshold3D_pos k R M L ε₁ ε₂
  have h2δ1 : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := min_le_left _ _; linarith
  have h2δ_le : 2 * δ ≤ (Real.exp (-(choiceT₀ k L M ^ 3)) /
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂) := by
    have : δ ≤ (Real.exp (-(choiceT₀ k L M ^ 3)) /
        elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂) / 2 :=
      min_le_right _ _
    linarith
  have hκe := elemCapsExp3D_pos ε₁ ε₂
  have hCe := Real.rpow_pos_of_pos (elemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  have hq : 0 ≤ Real.exp (-(choiceT₀ k L M ^ 3)) /
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    (div_pos (Real.exp_pos _) hCe).le
  have hpow := Real.rpow_le_rpow (by positivity) h2δ_le hκe.le
  rw [← Real.rpow_mul hq, one_div_mul_cancel hκe.ne', Real.rpow_one] at hpow
  have herate : elemCapRate3D k R M ε₁ ε₂ (2 * δ) ≤ Real.exp (-(choiceT₀ k L M ^ 3)) :=
    (le_div_iff₀ hCe).mp hpow
  have hcrate : capRate k hR M ε₁ ε₂ (2 * δ) ≤ Real.exp (-(choiceT₀ k L M ^ 3)) :=
    (capRate_le_elem hk hR hM.le hε₁ hε₂ (by positivity) h2δ1).trans herate
  rw [capRate_eq hk hR hM ε₁ ε₂ (by positivity)] at hcrate
  have hκ : 0 < capExponent ε₁ * capExponent ε₂ :=
    mul_pos (capExponent_pos _) (capExponent_pos _)
  have hC := Real.rpow_pos_of_pos (capConst_pos hk hR hM) (1 - capExponent ε₁ * capExponent ε₂)
  have hdiv : (2 * δ) ^ (capExponent ε₁ * capExponent ε₂) ≤
      Real.exp (-(choiceT₀ k L M ^ 3)) /
        capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂) :=
    (le_div_iff₀ hC).mpr hcrate
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hdiv
    (div_nonneg zero_le_one hκ.le)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hκ.ne', Real.rpow_one] at hinv
  unfold capDataThreshold
  linarith

/-- **3D limited-aperture data-only reconstruction below the 100% elementary data threshold.** -/
theorem norm_noisyCapRecon_sub_fourier_le_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ NovikovKernelWeylFaces3D.openCube a, χ y = 1) (hRa : 2 * R < a) {Cχ : ℝ}
    (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ)
    (hD : ∀ j y, ‖BoxGreensAlessandriniDtN.dirDeriv NovikovKernelFreeHelmholtz3D.e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hδ : 0 < δ) (hδt : δ ≤ elemCapDataThreshold3D k R M L ε₁ ε₂) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT (capLevel k hR M ε₁ ε₂ δ),
      ‖noisyCapRecon k a hX hR hXsub M hL χ ξ₀ p₁ p₂ ε₁ ε₂ δ hs A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      capOmega k a R hR M X L r Cχ ξ₀ ε₁ ε₂ δ := by
  obtain ⟨h1, ht⟩ := capThresholds_of_le hk hR hM hδ
    (hδt.trans (elemCapDataThreshold3D_le hk hR hM hε₁ hε₂))
  exact norm_noisyCapRecon_sub_fourier_le hk hX hR hXsub hM η hp hηM ξ₀ hL hRL hr hrL hχ hχc
    hχs hχa hRa hΔ hD hq₁ hq₂ hε₁ hε₂ hδ h1 ht hA

end CapContinuationAndRecon3D

/-! ### Section 6: 10-clause 3D closed-form capstone -/

section Capstone3D

variable {X : Set R3}

/-- **Physical diffraction tomography in 3D with elementary resolvent bound and elementary noise
threshold.** Clauses 1-8 are those of `physical_diffraction_tomography_3D_rate_explicit`; clause 9
is the elementary resolvent bound `ElemResolventBoundPassive3D` (AG2); clause 10 is the elementary
full-aperture stability theorem `NoisyPlaneWaveStabilityRateElem3D` with threshold
`elemNoiseThreshold3D k R L M α γ` and constant `rateConst k R L M S_H α γ`. -/
theorem physical_diffraction_tomography_3D_closed_form {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) :
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform, with explicit rate
    (∀ (η : LInfR3 X) (ξ : R3),
      Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    -- 5. Stable Born branch on a visible model class
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX), IsPassiveL2 η → ∀ (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
            ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
            η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η) = ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) ∧
    -- 6. Noisy plane-wave stability, uniform on an a priori class
    NoisyPlaneWaveStability k hX hR hXsub hRL ∧
    -- 7. Noisy plane-wave stability with an explicit logarithmic rate in `δ`
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL ∧
    -- 8. The same rate on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α` (resolvent bound derived from `M`)
    NoisyPlaneWaveStabilityRatePassive k hX hR hXsub hRL ∧
    -- 9. The resolvent bound on the passive class `‖η‖_∞ ≤ M` is elementary
    ElemResolventBoundPassive3D k hX hR hXsub ∧
    -- 10. The rate of clause 8 holds below the elementary noise threshold
    NoisyPlaneWaveStabilityRateElem3D k hX hR hXsub hRL := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    physical_diffraction_tomography_3D_rate_elementary hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    noisyPlaneWaveStabilityRateElem3D hk hX hR hXsub hRL⟩

end Capstone3D

end MathlibExt.Analysis.Scattering.ElementaryWiring3D
