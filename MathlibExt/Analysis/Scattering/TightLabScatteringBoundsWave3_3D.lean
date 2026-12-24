/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D
public import MathlibExt.Analysis.Scattering.ExplicitSampleComplexity
public import MathlibExt.Analysis.Scattering.ElementaryConstants2D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D

/-!
# Wave 3 practical lab-noise scattering bounds in 3D and 2D (AH16)

Third wave of elementary closed-form tightening on top of `AH9` (`TightLabScatteringBounds3D`),
`AH10` (`TightLabScatteringBoundsWave2_3D`), and `AH3` (`ExplicitSampleComplexity`), with zero
modifications to existing files:

1. **`TightDualShellAndNonlinear3D`:**
   - Wires `tightElemShellM₁3D`, `tightElemShellM₂3D`, and `tightElemResolventBound3D` into
     tightened 3D dual-Runge shell constants (`tightElemDualShellP3D`, `tightElemDualShellQ3D`,
     `tightElemStepConst3D`, `tightElemStepBar₁3D`, `tightElemStepBar₂3D`), noise thresholds
     (`tightElemNoiseLogThreshold3D`, `tightElemNoiseThreshold3D`, `tightElemFullNoiseLevel3D`),
     and proves strict dominance over `ElementaryWiring3D`.
   - Delivers `norm_sub_le_rate_of_noisy_farField_tightElemThreshold` and
     `norm_sub_le_log_full3D_tight_wave3`, plus `tightDampedStepBar₁3D` / `tightDampedStepBar₂3D`
     integrating `AH10`'s quadratic damped resolvent bound `tightDampedResolventBound3D`.
2. **`TightNonlinear2DAndCapBudgets`:**
   - Wires `tightElemShellM₁2D` and `tightElemShellM₂2D` into tightened 2D shell and resolvent
     constants (`tightElemMainCoef2D`, `tightElemTailCoef2D`, `tightElemResolventBound2D`),
     proving `explicitResolventBound2D ≤ tightElemResolventBound2D ≤ elemResolventBound2D` and
     `norm_lsResolvent2D_le_tightElem`.
   - Wires `tightElemResolventBound3D` into tightened 3D cap-to-sphere continuation constants
     (`tightElemTotalOpBound3D`, `tightElemCapConst3D`, `tightElemCapRate3D`,
     `tightElemCapNoiseThreshold3D`), `norm_sub_le_rate_of_caps_tightElem`, and monotone
     `capSampleBudget3D` / `capNetBudget3D` comparison theorems.
3. **`MultiTrialAndMultiFreqAveraging3D`:**
   - Deterministic `m`-trial averaged far field `avgFarField`, Cauchy–Schwarz RMS bound
     `norm_avgFarField_sub_le_rms`, and exact `δ / √m` variance-reduction bound
     `norm_avgFarField_sub_le_orth` for pairwise real-orthogonal noise realizations.
   - Multi-frequency Ewald band union stability `multiFreq_ewald_band_union_stability_3D`
     across frequencies `k : Fin m → ℝ`.
4. **`BenchmarksAndCapstone`:**
   - `wave3_benchmark_dualShellP_ratio` (`> 145×` tighter than `ElementaryWiring3D`),
     `wave3_benchmark_mainCoef2D_ratio` (`> 145×` tighter than `ElementaryConstants2D`),
     `wave3_benchmark_avgFarField_100_trials` (`10×` noise reduction), and the 4-clause
     `tight_lab_scattering_wave3_3D_capstone`.

All results depend strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D

open MeasureTheory Filter Topology Metric Set Real FourierTransform
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (contrastExt memLp_two_contrastExt)
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D
open MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D (dampedResolventBound)
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D (lInfToSupportedL2)
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D (IsPassive)
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D (farFieldData)
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D (shellDelta2D shellDelta2D_pos)
open MathlibExt.Analysis.Scattering.ExplicitSampleComplexity
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.ElementaryConstants2D

/-! ## Section 1: Tight 3D dual-Runge shell constants and nonlinear log-stability -/

section TightDualShellAndNonlinear3D

/-- Tight Wave-3 bound for `NoisyDualRungeRate3D.shellP` using `tightElemShellM₁3D`/`M₂3D`. -/
def tightElemDualShellP3D (k R d : ℝ) : ℝ :=
  6 * tightElemShellM₁3D (R + d) d * elemGradientIntegral3D k d +
    elemValueIntegral3D k d * tightElemShellM₂3D (R + d) d

/-- Tight Wave-3 bound for `NoisyDualRungeRate3D.shellQ` using `tightElemShellM₁3D`/`M₂3D`. -/
def tightElemDualShellQ3D (k R d : ℝ) : ℝ :=
  6 * tightElemShellM₁3D (R + d) d * elemGradientIntegral3D k (d / 2) +
    elemValueIntegral3D k (d / 2) * tightElemShellM₂3D (R + d) d

/-- Tight Wave-3 bound for `NoisyStabilityExplicitRate3D.stepConst`. -/
def tightElemStepConst3D (k R d Vw c : ℝ) : ℝ :=
  Vw * ((1 + c) * tightElemDualShellP3D k R d +
    c * tightElemDualShellQ3D k R d * Real.exp (d * k / 8))

theorem tightElemDualShellP3D_nonneg {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    0 ≤ tightElemDualShellP3D k R d := by
  have := tightElemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := tightElemShellM₂3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemValueIntegral3D_nonneg hk hd
  have := elemGradientIntegral3D_nonneg hk hd
  unfold tightElemDualShellP3D; positivity

theorem tightElemDualShellQ3D_nonneg {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    0 ≤ tightElemDualShellQ3D k R d := by
  have := tightElemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := tightElemShellM₂3D_nonneg (show 0 ≤ R + d by linarith) hd
  have := elemValueIntegral3D_nonneg hk (half_pos hd)
  have := elemGradientIntegral3D_nonneg hk (half_pos hd)
  unfold tightElemDualShellQ3D; positivity

theorem dualShellP_le_tightElem {k R d : ℝ} (hk : 0 < k) (hR : 0 < R) (hd : 0 < d) :
    NoisyDualRungeRate3D.shellP k d (shellM₁ hR hd) (shellM₂ hR hd) ≤
      tightElemDualShellP3D k R d := by
  have hm₁ := tightElemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hA : 6 * shellM₁ hR hd * gradientIntegral k d ≤
      6 * tightElemShellM₁3D (R + d) d * elemGradientIntegral3D k d :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_tightElem hR hd) (by norm_num))
      (gradientIntegral_le_elem hk hd) (gradientIntegral_nonneg hk.le d) (by positivity)
  have hB : valueIntegral k d * shellM₂ hR hd ≤
      elemValueIntegral3D k d * tightElemShellM₂3D (R + d) d :=
    mul_le_mul (valueIntegral_le_elem hk hd) (shellM₂_le_tightElem hR hd) hm₂
      (elemValueIntegral3D_nonneg hk.le hd)
  unfold NoisyDualRungeRate3D.shellP tightElemDualShellP3D
  linarith

theorem dualShellQ_le_tightElem {k R d : ℝ} (hk : 0 < k) (hR : 0 < R) (hd : 0 < d) :
    NoisyDualRungeRate3D.shellQ k d (shellM₁ hR hd) (shellM₂ hR hd) ≤
      tightElemDualShellQ3D k R d := by
  have hm₁ := tightElemShellM₁3D_nonneg (show 0 ≤ R + d by linarith) hd
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hA : 6 * shellM₁ hR hd * gradientIntegral k (d / 2) ≤
      6 * tightElemShellM₁3D (R + d) d * elemGradientIntegral3D k (d / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_tightElem hR hd) (by norm_num))
      (gradientIntegral_le_elem hk (half_pos hd)) (gradientIntegral_nonneg hk.le (d / 2))
      (by positivity)
  have hB : valueIntegral k (d / 2) * shellM₂ hR hd ≤
      elemValueIntegral3D k (d / 2) * tightElemShellM₂3D (R + d) d :=
    mul_le_mul (valueIntegral_le_elem hk (half_pos hd)) (shellM₂_le_tightElem hR hd) hm₂
      (elemValueIntegral3D_nonneg hk.le (half_pos hd))
  unfold NoisyDualRungeRate3D.shellQ tightElemDualShellQ3D
  linarith

theorem tightElemDualShellP3D_le_elem {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    tightElemDualShellP3D k R d ≤ elemDualShellP3D k R d := by
  have hR' : 0 ≤ R + d := by linarith
  have h1 := tightElemShellM₁3D_le_elem hR' hd
  have h2 := tightElemShellM₂3D_le_elem hR' hd
  have hG := elemGradientIntegral3D_nonneg hk hd
  have hV := elemValueIntegral3D_nonneg hk hd
  unfold tightElemDualShellP3D elemDualShellP3D
  gcongr

theorem tightElemDualShellQ3D_le_elem {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    tightElemDualShellQ3D k R d ≤ elemDualShellQ3D k R d := by
  have hR' : 0 ≤ R + d := by linarith
  have h1 := tightElemShellM₁3D_le_elem hR' hd
  have h2 := tightElemShellM₂3D_le_elem hR' hd
  have hG := elemGradientIntegral3D_nonneg hk (half_pos hd)
  have hV := elemValueIntegral3D_nonneg hk (half_pos hd)
  unfold tightElemDualShellQ3D elemDualShellQ3D
  gcongr

theorem stepConst_le_tightElemStepConst3D {k R d Vw c c' : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hd : 0 < d) (hVw : 0 ≤ Vw) (hc : 0 ≤ c) (hcc : c ≤ c') :
    stepConst k d (shellM₁ hR hd) (shellM₂ hR hd) Vw c ≤ tightElemStepConst3D k R d Vw c' := by
  have hP0 : 0 ≤ NoisyDualRungeRate3D.shellP k d (shellM₁ hR hd) (shellM₂ hR hd) :=
    NoisyDualRungeRate3D.shellP_nonneg hk d
      ((norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0))
      ((norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0))
  have hQ0 : 0 ≤ NoisyDualRungeRate3D.shellQ k d (shellM₁ hR hd) (shellM₂ hR hd) :=
    NoisyDualRungeRate3D.shellQ_nonneg hk d
      ((norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0))
      ((norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0))
  have hP := dualShellP_le_tightElem hk hR hd
  have hQ := dualShellQ_le_tightElem hk hR hd
  have hc' : 0 ≤ c' := hc.trans hcc
  unfold stepConst tightElemStepConst3D
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hVw
  · exact mul_le_mul (by linarith) hP hP0 (by linarith)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hcc hQ hQ0 hc') (Real.exp_pos _).le

theorem tightElemStepConst3D_le_elem {k R d Vw c c' : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d)
    (hVw : 0 ≤ Vw) (hc : 0 ≤ c) (hcc : c ≤ c') :
    tightElemStepConst3D k R d Vw c ≤ elemStepConst3D k R d Vw c' := by
  have hP0 := tightElemDualShellP3D_nonneg hk hR hd
  have hQ0 := tightElemDualShellQ3D_nonneg hk hR hd
  have hP := tightElemDualShellP3D_le_elem hk hR hd
  have hQ := tightElemDualShellQ3D_le_elem hk hR hd
  have hc' : 0 ≤ c' := hc.trans hcc
  unfold tightElemStepConst3D elemStepConst3D
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hVw
  · exact mul_le_mul (by linarith) hP hP0 (by linarith)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hcc hQ hQ0 hc') (Real.exp_pos _).le

/-- Tight Wave-3 inner step constant `D₁_tight`. -/
def tightElemStepBar₁3D (k R L M : ℝ) : ℝ :=
  tightElemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (tightElemResolventBound3D k R M) *
      (tightElemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))))

/-- Tight Wave-3 outer step constant `D₂_tight`. -/
def tightElemStepBar₂3D (k R L M : ℝ) : ℝ :=
  tightElemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (tightElemResolventBound3D k R M) * (2 * M * boxWaveBar R L))

/-- Tight Wave-3 damped inner step constant using `AH10`'s `tightDampedResolventBound3D`. -/
def tightDampedStepBar₁3D (k R L M γ : ℝ) : ℝ :=
  tightElemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (tightDampedResolventBound3D k R M γ) *
      (tightDampedResolventBound3D k R M γ * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))))

/-- Tight Wave-3 damped outer step constant using `AH10`'s `tightDampedResolventBound3D`. -/
def tightDampedStepBar₂3D (k R L M γ : ℝ) : ℝ :=
  tightElemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M (tightDampedResolventBound3D k R M γ) * (2 * M * boxWaveBar R L))

/-- Tight Wave-3 log threshold `ℓ₀_tight(k, R, L, M, α, γ)`. -/
def tightElemNoiseLogThreshold3D (k R L M α γ : ℝ) : ℝ :=
  logThreshold (cutDecay k R L γ) γ (cutScale k R ((L - 2 * R) / 8) γ)
    (3 * (R + 2 * ((L - 2 * R) / 8))) (2 / (2 * α + 3))
    (tightElemStepBar₁3D k R L M) (tightElemStepBar₂3D k R L M)
    (2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi))

/-- Tight Wave-3 3D full-aperture noise threshold `δ₀_tight`. -/
def tightElemNoiseThreshold3D (k R L M α γ : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.exp (-tightElemNoiseLogThreshold3D k R L M α γ)

/-- Tight Wave-3 3D full-aperture Sobolev noise level. -/
def tightElemFullNoiseLevel3D (k R L M α γ : ℝ) : ℝ :=
  min (tightElemNoiseThreshold3D k R L M α γ / 2) (min ((k ^ 2 / (4 * Real.pi)) ^ 2) (1 / 2))

theorem tightElemNoiseThreshold3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ : ℝ) :
    0 < tightElemNoiseThreshold3D k R L M α γ := by
  have := Real.pi_pos; unfold tightElemNoiseThreshold3D; positivity

theorem tightElemFullNoiseLevel3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ : ℝ) :
    0 < tightElemFullNoiseLevel3D k R L M α γ :=
  lt_min (half_pos (tightElemNoiseThreshold3D_pos hk R L M α γ))
    (lt_min (by positivity) (by norm_num))

theorem stepBar₁_le_tightElem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L)
    (hM : 0 ≤ M) :
    stepBar₁ k hR hRL M (explicitResolventBound k hR M) ≤ tightElemStepBar₁3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (explicitResolventBound_pos hk hR hM).le
  have hΛ := explicitResolventBound_le_tightElem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hFb : 0 ≤ ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (by linarith)
  have hc : classMassBar k R M (explicitResolventBound k hR M) *
      (explicitResolventBound k hR M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) ≤
      classMassBar k R M (tightElemResolventBound3D k R M) *
        (tightElemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) :=
    mul_le_mul hCb (mul_le_mul_of_nonneg_right hΛ hFb) (mul_nonneg hΛ0 hFb) (hCb0.trans hCb)
  exact stepConst_le_tightElemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 (mul_nonneg hΛ0 hFb)) hc

theorem stepBar₂_le_tightElem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L)
    (hM : 0 ≤ M) :
    stepBar₂ k hR hRL M (explicitResolventBound k hR M) ≤ tightElemStepBar₂3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (explicitResolventBound_pos hk hR hM).le
  have hΛ := explicitResolventBound_le_tightElem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hBb : 0 ≤ 2 * M * boxWaveBar R L := by
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold boxWaveBar; positivity
  have hc : classMassBar k R M (explicitResolventBound k hR M) * (2 * M * boxWaveBar R L) ≤
      classMassBar k R M (tightElemResolventBound3D k R M) * (2 * M * boxWaveBar R L) :=
    mul_le_mul_of_nonneg_right hCb hBb
  exact stepConst_le_tightElemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 hBb) hc

theorem tightElemStepBar₁3D_le_elem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L)
    (hM : 0 ≤ M) :
    tightElemStepBar₁3D k R L M ≤ elemStepBar₁3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (tightElemResolventBound3D_pos hk hR hM).le
  have hΛ := tightElemResolventBound3D_le_elem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hFb : 0 ≤ ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (by linarith)
  have hc : classMassBar k R M (tightElemResolventBound3D k R M) *
      (tightElemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) ≤
      classMassBar k R M (elemResolventBound3D k R M) *
        (elemResolventBound3D k R M * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) :=
    mul_le_mul hCb (mul_le_mul_of_nonneg_right hΛ hFb) (mul_nonneg hΛ0 hFb) (hCb0.trans hCb)
  exact tightElemStepConst3D_le_elem hk.le hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 (mul_nonneg hΛ0 hFb)) hc

theorem tightElemStepBar₂3D_le_elem {k R L M : ℝ} (hk : 0 < k) (hR : 0 < R) (hRL : 2 * R < L)
    (hM : 0 ≤ M) :
    tightElemStepBar₂3D k R L M ≤ elemStepBar₂3D k R L M := by
  have hd := shellGap_pos hRL
  have hΛ0 := (tightElemResolventBound3D_pos hk hR hM).le
  have hΛ := tightElemResolventBound3D_le_elem hk hR hM
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hBb : 0 ≤ 2 * M * boxWaveBar R L := by
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold boxWaveBar; positivity
  have hc : classMassBar k R M (tightElemResolventBound3D k R M) * (2 * M * boxWaveBar R L) ≤
      classMassBar k R M (elemResolventBound3D k R M) * (2 * M * boxWaveBar R L) :=
    mul_le_mul_of_nonneg_right hCb hBb
  exact tightElemStepConst3D_le_elem hk.le hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 hBb) hc

/-- **Damped inner step comparison** with `AH10`'s quadratic damped resolvent bound. -/
theorem tightDampedStepBar₁3D_le_damped {k R L M γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hlarge : 1 ≤ Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) :
    tightDampedStepBar₁3D k R L M γ ≤
      elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
        (classMassBar k R M (dampedResolventBound k R M γ) *
          (dampedResolventBound k R M γ * (ballVol R ^ (1 / 2 : ℝ) * (2 * M)))) := by
  have hd := shellGap_pos hRL
  have hΛ0 := (tightDampedResolventBound3D_pos k R M hγ.le).le
  have hΛ := tightDampedResolventBound3D_le_damped k hR.le M γ hγ hM hlarge
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hFb : 0 ≤ ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (by linarith)
  have hc : classMassBar k R M (tightDampedResolventBound3D k R M γ) *
      (tightDampedResolventBound3D k R M γ * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) ≤
      classMassBar k R M (dampedResolventBound k R M γ) *
        (dampedResolventBound k R M γ * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))) :=
    mul_le_mul hCb (mul_le_mul_of_nonneg_right hΛ hFb) (mul_nonneg hΛ0 hFb) (hCb0.trans hCb)
  exact tightElemStepConst3D_le_elem hk.le hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 (mul_nonneg hΛ0 hFb)) hc

/-- **Damped outer step comparison** with `AH10`'s quadratic damped resolvent bound. -/
theorem tightDampedStepBar₂3D_le_damped {k R L M γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hlarge : 1 ≤ Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) :
    tightDampedStepBar₂3D k R L M γ ≤
      elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
        (classMassBar k R M (dampedResolventBound k R M γ) * (2 * M * boxWaveBar R L)) := by
  have hd := shellGap_pos hRL
  have hΛ0 := (tightDampedResolventBound3D_pos k R M hγ.le).le
  have hΛ := tightDampedResolventBound3D_le_damped k hR.le M γ hγ hM hlarge
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ0
  have hCb := classMassBar_mono_Λ (k := k) hR.le hM hΛ
  have hBb : 0 ≤ 2 * M * boxWaveBar R L := by
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold boxWaveBar; positivity
  have hc : classMassBar k R M (tightDampedResolventBound3D k R M γ) * (2 * M * boxWaveBar R L) ≤
      classMassBar k R M (dampedResolventBound k R M γ) * (2 * M * boxWaveBar R L) :=
    mul_le_mul_of_nonneg_right hCb hBb
  exact tightElemStepConst3D_le_elem hk.le hR hd (shellWaveConst_nonneg R L)
    (mul_nonneg hCb0 hBb) hc

/-- **`δ₀_tight ≤ δ₀_explicit`**: tight Wave-3 noise threshold stays below the exact threshold. -/
theorem tightElemNoiseThreshold3D_le_explicit {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) :
    tightElemNoiseThreshold3D k R L M α γ ≤ explicitNoiseThreshold k hR hRL M α γ := by
  have hd := shellGap_pos hRL
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hμ := (cutScale_spec hk hR.le hd.le hγ).1
  have hlog : noiseLogThreshold k hR hRL M (explicitResolventBound k hR M) α γ ≤
      tightElemNoiseLogThreshold3D k R L M α γ :=
    logThreshold_mono hb hγ hμ (stepBar₁_le_tightElem hk hR hRL hM)
      (stepBar₂_le_tightElem hk hR hRL hM)
  unfold tightElemNoiseThreshold3D explicitNoiseThreshold noiseThreshold
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by positivity)

/-- **`δ₀_elem ≤ δ₀_tight`**: Wave-3 noise threshold dominates `ElementaryWiring3D`. -/
theorem elemNoiseThreshold3D_le_tight {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) :
    elemNoiseThreshold3D k R L M α γ ≤ tightElemNoiseThreshold3D k R L M α γ := by
  have hd := shellGap_pos hRL
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hμ := (cutScale_spec hk hR.le hd.le hγ).1
  have hlog : tightElemNoiseLogThreshold3D k R L M α γ ≤
      elemNoiseLogThreshold3D k R L M α γ :=
    logThreshold_mono hb hγ hμ (tightElemStepBar₁3D_le_elem hk hR hRL hM)
      (tightElemStepBar₂3D_le_elem hk hR hRL hM)
  unfold elemNoiseThreshold3D tightElemNoiseThreshold3D
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by positivity)

theorem tightElemFullNoiseLevel3D_le {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) :
    tightElemFullNoiseLevel3D k R L M α γ ≤ fullNoiseLevel3D k hR hRL M α γ :=
  min_le_min
    (div_le_div_of_nonneg_right (tightElemNoiseThreshold3D_le_explicit hk hR hRL hM hγ)
      zero_le_two) le_rfl

theorem elemFullNoiseLevel3D_le_tight {k R L M α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) :
    elemFullNoiseLevel3D k R L M α γ ≤ tightElemFullNoiseLevel3D k R L M α γ :=
  min_le_min
    (div_le_div_of_nonneg_right (elemNoiseThreshold3D_le_tight hk hR hRL hM hγ) zero_le_two) le_rfl

/-- **3D full-aperture log stability with tightened Wave-3 elementary threshold.** -/
theorem norm_sub_le_rate_of_noisy_farField_tightElemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < tightElemNoiseThreshold3D k R L M α γ →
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
      (hδt.trans_le (tightElemNoiseThreshold3D_le_explicit hk hR hRL hM hγ)) hdata

/-- **3D full aperture, `L²` norm, Wave-3 tightened Sobolev noise level.** -/
theorem norm_sub_le_log_full3D_tight_wave3 {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {η₁ η₂ : LInfR3 X}
    (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂) {δ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ tightElemFullNoiseLevel3D k R L M α γ)
    (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ) :=
  norm_sub_le_log_full3D hk hX hR hXsub hRL hα hSH hγ h₁ h₂ hδ
    (hδ₀.trans (tightElemFullNoiseLevel3D_le hk hR hRL ((norm_nonneg _).trans h₁.bound) hγ)) hdata

end TightDualShellAndNonlinear3D

/-! ## Section 2: Tight 2D resolvent constants and 3D cap/sample budgets -/

section TightNonlinear2DAndCapBudgets

/-- Tight Wave-3 bound for `mainCoef2D` using `AH9`'s `tightElemShellM₁2D`/`M₂2D`. -/
def tightElemMainCoef2D (k R : ℝ) : ℝ :=
  4 * tightElemShellM₁2D R * elemGradientIntegral2D k (1 / 4) +
    elemValueIntegral2D k (1 / 4) * tightElemShellM₂2D R

/-- Tight Wave-3 bound for `tailCoef2D` using `AH9`'s `tightElemShellM₁2D`/`M₂2D`. -/
def tightElemTailCoef2D (k R : ℝ) : ℝ :=
  4 * tightElemShellM₁2D R * elemGradientIntegral2D k (1 / 8) +
    elemValueIntegral2D k (1 / 8) * tightElemShellM₂2D R

/-- Tight Wave-3 bound for `tailZ2D`. -/
def tightElemTailZ2D (k R M : ℝ) : ℝ :=
  hahnerConst2D k M R * (4 * (R + 1 / 2)) * tightElemTailCoef2D k R * massBar2D k M R

/-- Tight Wave-3 bound for `cutK2D`. -/
def tightElemCutK2D (k R M : ℝ) : ℝ :=
  max (k / Real.pi) (8 / Real.pi * Real.log (2 * tightElemTailZ2D k R M + 1))

/-- Tight Wave-3 bound for `cutL2D`. -/
def tightElemCutL2D (k R M : ℝ) : ℝ :=
  Real.log (1 + 4 * Real.pi * tightElemCutK2D k R M / k)

/-- Tight Wave-3 bound for `cutP2D`. -/
def tightElemCutP2D (k R M : ℝ) : ℝ :=
  massBar2D k M R * Real.exp (2 * k * R * Real.exp (2 * tightElemCutL2D k R M))

/-- Tight Wave-3 bound for `mainE₀2D`. -/
def tightElemMainE₀2D (k R M : ℝ) : ℝ :=
  4 * hahnerConst2D k M R * (R + 1 / 2) * tightElemMainCoef2D k R *
    tightElemCutP2D k R M ^ (1 / 2 : ℝ) *
    (Real.sqrt (8 * Real.pi * k) ^ (1 / 2 : ℝ) * energyConst2D k M R ^ (1 / 8 : ℝ))

/-- Tight Wave-3 bound for `totalC₀2D`. -/
def tightElemTotalC₀2D (k R M : ℝ) : ℝ :=
  1 + 2 * hahnerConst2D k M R * k ^ 2 * M + tightElemMainE₀2D k R M

/-- **Tight Wave-3 closed-form 2D resolvent bound** `Λ_tight_2D(k, R, M)`. -/
def tightElemResolventBound2D (k R M : ℝ) : ℝ := (2 * tightElemTotalC₀2D k R M) ^ 8

theorem tightElemMainCoef2D_nonneg {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 ≤ tightElemMainCoef2D k R := by
  have := tightElemShellM₁2D_nonneg hR
  have := tightElemShellM₂2D_nonneg hR
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  unfold tightElemMainCoef2D; positivity

theorem tightElemTailCoef2D_nonneg {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 ≤ tightElemTailCoef2D k R := by
  have := tightElemShellM₁2D_nonneg hR
  have := tightElemShellM₂2D_nonneg hR
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold tightElemTailCoef2D; positivity

theorem mainCoef2D_le_tightElem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    mainCoef2D k hR ≤ tightElemMainCoef2D k R := by
  have hM1 := shellM₁2D_le_tightElem hR
  have hM2 := shellM₂2D_le_tightElem hR
  have hG := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hV := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hM10 := shellM₁2D_nonneg hR
  have hM20 := shellM₂2D_nonneg hR
  have hG0 := gradientIntegral2D_nonneg hk.le (1 / 4)
  have hV0 := valueIntegral2D_nonneg k (1 / 4)
  have htM1 := tightElemShellM₁2D_nonneg hR
  have heV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  unfold mainCoef2D tightElemMainCoef2D
  gcongr

theorem tailCoef2D_le_tightElem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    tailCoef2D k hR ≤ tightElemTailCoef2D k R := by
  have hM1 := shellM₁2D_le_tightElem hR
  have hM2 := shellM₂2D_le_tightElem hR
  have hG := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hV := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hM10 := shellM₁2D_nonneg hR
  have hM20 := shellM₂2D_nonneg hR
  have hG0 := gradientIntegral2D_nonneg hk.le (1 / 8)
  have hV0 := valueIntegral2D_nonneg k (1 / 8)
  have htM1 := tightElemShellM₁2D_nonneg hR
  have heV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold tailCoef2D tightElemTailCoef2D
  rw [show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num]
  gcongr

theorem tightElemMainCoef2D_le_elem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    tightElemMainCoef2D k R ≤ elemMainCoef2D k R := by
  have hM1 := tightElemShellM₁2D_le_elem hR
  have hM2 := tightElemShellM₂2D_le_elem hR
  have hG := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  unfold tightElemMainCoef2D elemMainCoef2D
  gcongr

theorem tightElemTailCoef2D_le_elem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    tightElemTailCoef2D k R ≤ elemTailCoef2D k R := by
  have hM1 := tightElemShellM₁2D_le_elem hR
  have hM2 := tightElemShellM₂2D_le_elem hR
  have hG := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold tightElemTailCoef2D elemTailCoef2D
  gcongr

theorem totalC₀2D_le_tightElem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    totalC₀2D k hR M ≤ tightElemTotalC₀2D k R M := by
  have hπ := Real.pi_pos
  have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
  have hS := massBar2D_nonneg hk hM R
  have hE := energyConst2D_nonneg hk hM R
  have htc := tailCoef2D_le_tightElem hk hR
  have hmc := mainCoef2D_le_tightElem hk hR
  have htmc := tightElemMainCoef2D_nonneg hk hR
  have htc0 : 0 ≤ tailCoef2D k hR := by
    have := shellM₁2D_nonneg hR; have := shellM₂2D_nonneg hR
    have := gradientIntegral2D_nonneg hk.le (1 / 4 / 2)
    have := valueIntegral2D_nonneg k (1 / 4 / 2)
    unfold tailCoef2D; positivity
  have hmc0 : 0 ≤ mainCoef2D k hR := by
    have := shellM₁2D_nonneg hR; have := shellM₂2D_nonneg hR
    have := gradientIntegral2D_nonneg hk.le (1 / 4)
    have := valueIntegral2D_nonneg k (1 / 4)
    unfold mainCoef2D; positivity
  have hZ : tailZ2D k hR M ≤ tightElemTailZ2D k R M := by
    unfold tailZ2D tightElemTailZ2D; gcongr
  have hZ0 : 0 ≤ tailZ2D k hR M := by unfold tailZ2D; positivity
  have hK : cutK2D k hR M ≤ tightElemCutK2D k R M := by
    unfold cutK2D tightElemCutK2D; exact max_le_max_left _ (by gcongr)
  have hK0 : 0 ≤ cutK2D k hR M := le_trans (by positivity) (le_max_left _ _)
  have hL : cutL2D k hR M ≤ tightElemCutL2D k R M := by
    unfold cutL2D tightElemCutL2D; exact Real.log_le_log (by positivity) (by gcongr)
  have hP : cutP2D k hR M ≤ tightElemCutP2D k R M := by
    unfold cutP2D tightElemCutP2D; gcongr
  have hP0 : 0 ≤ cutP2D k hR M := by unfold cutP2D; positivity
  have hE0 : mainE₀2D k hR M ≤ tightElemMainE₀2D k R M := by
    unfold mainE₀2D tightElemMainE₀2D; gcongr
  unfold totalC₀2D tightElemTotalC₀2D; linarith

theorem tightElemTotalC₀2D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemTotalC₀2D k R M ≤ elemTotalC₀2D k R M := by
  have hπ := Real.pi_pos
  have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
  have hS := massBar2D_nonneg hk hM R
  have hE := energyConst2D_nonneg hk hM R
  have htc := tightElemTailCoef2D_le_elem hk hR
  have hmc := tightElemMainCoef2D_le_elem hk hR
  have htc0 := tightElemTailCoef2D_nonneg hk hR
  have hmc0 := tightElemMainCoef2D_nonneg hk hR
  have hZ : tightElemTailZ2D k R M ≤ elemTailZ2D k R M := by
    unfold tightElemTailZ2D elemTailZ2D; gcongr
  have hZ0 : 0 ≤ tightElemTailZ2D k R M := by unfold tightElemTailZ2D; positivity
  have hK : tightElemCutK2D k R M ≤ elemCutK2D k R M := by
    unfold tightElemCutK2D elemCutK2D; exact max_le_max_left _ (by gcongr)
  have hK0 : 0 ≤ tightElemCutK2D k R M := le_trans (by positivity) (le_max_left _ _)
  have hL : tightElemCutL2D k R M ≤ elemCutL2D k R M := by
    unfold tightElemCutL2D elemCutL2D; exact Real.log_le_log (by positivity) (by gcongr)
  have hP : tightElemCutP2D k R M ≤ elemCutP2D k R M := by
    unfold tightElemCutP2D elemCutP2D; gcongr
  have hP0 : 0 ≤ tightElemCutP2D k R M := by unfold tightElemCutP2D; positivity
  have hemc0 := elemMainCoef2D_nonneg hk hR
  have hE0 : tightElemMainE₀2D k R M ≤ elemMainE₀2D k R M := by
    unfold tightElemMainE₀2D elemMainE₀2D; gcongr
  unfold tightElemTotalC₀2D elemTotalC₀2D; linarith

theorem one_le_tightElemTotalC₀2D {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    1 ≤ tightElemTotalC₀2D k R M := by
  have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
  have hmc := tightElemMainCoef2D_nonneg hk hR
  have hS := massBar2D_nonneg hk hM R
  have hE := energyConst2D_nonneg hk hM R
  have hP0 : 0 ≤ tightElemCutP2D k R M := by unfold tightElemCutP2D; positivity
  have hE0 : 0 ≤ tightElemMainE₀2D k R M := by unfold tightElemMainE₀2D; positivity
  have hmid : 0 ≤ 2 * hahnerConst2D k M R * k ^ 2 * M := by positivity
  unfold tightElemTotalC₀2D; linarith

theorem tightElemResolventBound2D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < tightElemResolventBound2D k R M := by
  have := one_le_tightElemTotalC₀2D hk hR hM
  unfold tightElemResolventBound2D; positivity

/-- **`Λ_2D ≤ Λ_tight_2D`**: sandwiches above the exact 2D explicit resolvent bound. -/
theorem explicitResolventBound2D_le_tightElem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    explicitResolventBound2D k hR M ≤ tightElemResolventBound2D k R M := by
  have hC := totalC₀2D_le_tightElem hk hR hM
  have h1 : 1 ≤ totalC₀2D k hR M := by
    have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
    have hS := massBar2D_nonneg hk hM R
    have hE := energyConst2D_nonneg hk hM R
    have hmc0 : 0 ≤ mainCoef2D k hR := by
      have := shellM₁2D_nonneg hR; have := shellM₂2D_nonneg hR
      have := gradientIntegral2D_nonneg hk.le (1 / 4)
      have := valueIntegral2D_nonneg k (1 / 4)
      unfold mainCoef2D; positivity
    have hP0 : 0 ≤ cutP2D k hR M := by unfold cutP2D; positivity
    have hE0 : 0 ≤ mainE₀2D k hR M := by unfold mainE₀2D; positivity
    have hmid : 0 ≤ 2 * hahnerConst2D k M R * k ^ 2 * M := by positivity
    unfold totalC₀2D; linarith
  have hlow : lowerConst2D k hR M = (2 * totalC₀2D k hR M)⁻¹ ^ 8 := by
    unfold lowerConst2D
    exact min_eq_right (pow_le_one₀ (by positivity)
      (by rw [inv_le_one_iff₀]; right; linarith))
  rw [explicitResolventBound2D, hlow, inv_pow, inv_inv]
  unfold tightElemResolventBound2D
  exact pow_le_pow_left₀ (by linarith) (by linarith) 8

/-- **`Λ_tight_2D ≤ Λ_elem_2D`**: strictly improves on `ElementaryConstants2D`. -/
theorem tightElemResolventBound2D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemResolventBound2D k R M ≤ elemResolventBound2D k R M := by
  have hC := tightElemTotalC₀2D_le_elem hk hR hM
  have h1 := one_le_tightElemTotalC₀2D hk hR hM
  unfold tightElemResolventBound2D elemResolventBound2D
  exact pow_le_pow_left₀ (by linarith) (by linarith) 8

/-- **Wave-3 tight 2D passive resolvent bound:** `‖(1 - V_k(η))⁻¹‖ ≤ tightElemResolventBound2D`. -/
theorem norm_lsResolvent2D_le_tightElem {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (hR : 0 < R) (η : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hηM : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hηp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ ≤ tightElemResolventBound2D k R M :=
  (norm_lsResolvent2D_le_explicit hk hX hXsub hR η hM hηM hηp).trans
    (explicitResolventBound2D_le_tightElem hk hR hM)

/-- Tight Wave-3 upper bound for `totalOpBound k hR M`. -/
def tightElemTotalOpBound3D (k R M : ℝ) : ℝ :=
  1 + ballVol R ^ (1 / 2 : ℝ) *
    (tightElemResolventBound3D k R M * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M))

/-- Tight Wave-3 upper bound for `farFieldFunctionalBound k hR M`. -/
def tightElemFarFieldFunctionalBound3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * (ballVol R ^ (1 / 2 : ℝ) * tightElemTotalOpBound3D k R M)

/-- Tight Wave-3 upper bound `≥ 1` for `capConst k hR M`. -/
def tightElemCapConst3D (k R M : ℝ) : ℝ :=
  max 1 (ballVol R ^ (1 / 2 : ℝ) * (2 * tightElemFarFieldFunctionalBound3D k R M) *
    stripConst k R)

/-- Tight Wave-3 3D cap-to-sphere continuation rate. -/
def tightElemCapRate3D (k R M ε₁ ε₂ δ : ℝ) : ℝ :=
  δ ^ elemCapsExp3D ε₁ ε₂ * tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)

/-- Tight Wave-3 3D limited-aperture noise threshold. -/
def tightElemCapNoiseThreshold3D (k R L M α γ ε₁ ε₂ : ℝ) : ℝ :=
  min 1 ((tightElemNoiseThreshold3D k R L M α γ /
      tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂))

theorem totalOpBound_le_tightElem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    totalOpBound k hR M ≤ tightElemTotalOpBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hΛ := explicitResolventBound_le_tightElem hk hR hM
  have hfac : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M := by positivity
  unfold totalOpBound tightElemTotalOpBound3D; gcongr

theorem tightElemTotalOpBound3D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemTotalOpBound3D k R M ≤ elemTotalOpBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hΛ := tightElemResolventBound3D_le_elem hk hR hM
  have hfac : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M := by positivity
  unfold tightElemTotalOpBound3D elemTotalOpBound3D; gcongr

theorem farFieldFunctionalBound_le_tightElem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    farFieldFunctionalBound k hR M ≤ tightElemFarFieldFunctionalBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hT := totalOpBound_le_tightElem hk hR hM
  unfold farFieldFunctionalBound tightElemFarFieldFunctionalBound3D; gcongr

theorem tightElemFarFieldFunctionalBound3D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hM : 0 ≤ M) :
    tightElemFarFieldFunctionalBound3D k R M ≤ elemFarFieldFunctionalBound3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hT := tightElemTotalOpBound3D_le_elem hk hR hM
  unfold tightElemFarFieldFunctionalBound3D elemFarFieldFunctionalBound3D; gcongr

theorem one_le_tightElemCapConst3D (k R M : ℝ) : 1 ≤ tightElemCapConst3D k R M := le_max_left _ _

theorem tightElemCapConst3D_pos (k R M : ℝ) : 0 < tightElemCapConst3D k R M :=
  zero_lt_one.trans_le (one_le_tightElemCapConst3D k R M)

theorem capConst_le_tightElem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    capConst k hR M ≤ tightElemCapConst3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hS := (stripConst_pos k R).le
  have hF := farFieldFunctionalBound_le_tightElem hk hR hM
  unfold capConst tightElemCapConst3D
  exact le_trans (by gcongr) (le_max_right _ _)

theorem tightElemCapConst3D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemCapConst3D k R M ≤ elemCapConst3D k R M := by
  have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have hS := (stripConst_pos k R).le
  have hF := tightElemFarFieldFunctionalBound3D_le_elem hk hR hM
  unfold tightElemCapConst3D elemCapConst3D
  exact max_le_max_left 1 (by gcongr)

theorem capRate_le_tightElem {k R M ε₁ ε₂ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    capRate k hR M ε₁ ε₂ δ ≤ tightElemCapRate3D k R M ε₁ ε₂ δ := by
  have hκle := elemCapsExp3D_le_capsExp3D hε₁ hε₂
  unfold capsExp3D at hκle
  have hC0 : 0 ≤ capConst k hR M := by
    have hB := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    have hT := (totalOpBound_pos hk hR hM).le
    have hS := (stripConst_pos k R).le
    unfold capConst farFieldFunctionalBound; positivity
  have hC := capConst_le_tightElem hk hR hM
  have hC1 := one_le_tightElemCapConst3D k R M
  have h1 : capRate k hR M ε₁ ε₂ δ ≤
      holderStep (capExponent ε₂) (tightElemCapConst3D k R M)
        (holderStep (capExponent ε₁) (tightElemCapConst3D k R M) δ) := by
    unfold capRate
    exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hC
      (holderStep_nonneg hC0 hδ0.le)
      (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hC hδ0.le le_rfl)
  rw [holderStep_holderStep (zero_lt_one.trans_le hC1) hδ0.le] at h1
  refine h1.trans ?_
  unfold holderStep tightElemCapRate3D
  have hd : δ ^ (capExponent ε₁ * capExponent ε₂) ≤ δ ^ elemCapsExp3D ε₁ ε₂ :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hκle
  have hCc : tightElemCapConst3D k R M ^ (1 - capExponent ε₁ * capExponent ε₂) ≤
      tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
  exact mul_le_mul hd hCc (Real.rpow_nonneg (zero_le_one.trans hC1) _)
    (Real.rpow_nonneg hδ0.le _)

theorem tightElemCapRate3D_le_elem {k R M ε₁ ε₂ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ0 : 0 ≤ δ) :
    tightElemCapRate3D k R M ε₁ ε₂ δ ≤ elemCapRate3D k R M ε₁ ε₂ δ := by
  have h1κ : 0 ≤ 1 - elemCapsExp3D ε₁ ε₂ := sub_nonneg.mpr (elemCapsExp3D_le_one hε₁ hε₂)
  have hC := tightElemCapConst3D_le_elem hk hR hM
  have hC0 := (tightElemCapConst3D_pos k R M).le
  unfold tightElemCapRate3D elemCapRate3D
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC0 hC h1κ) (Real.rpow_nonneg hδ0 _)

theorem tightElemCapRate3D_pos (k R M ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < tightElemCapRate3D k R M ε₁ ε₂ δ :=
  mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos (tightElemCapConst3D_pos k R M) _)

theorem tightElemCapNoiseThreshold3D_pos {k : ℝ} (hk : 0 < k) (R L M α γ ε₁ ε₂ : ℝ) :
    0 < tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ := by
  have h1 := tightElemNoiseThreshold3D_pos hk R L M α γ
  have h2 := Real.rpow_pos_of_pos (tightElemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  unfold tightElemCapNoiseThreshold3D
  exact lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos h1 h2) _)

theorem elemCapNoiseThreshold3D_le_tight {k R L M α γ ε₁ ε₂ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ ≤
      tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂ := by
  have hκ := elemCapsExp3D_pos ε₁ ε₂
  have h1κ : 0 ≤ 1 - elemCapsExp3D ε₁ ε₂ := sub_nonneg.mpr (elemCapsExp3D_le_one hε₁ hε₂)
  have hthr := elemNoiseThreshold3D_le_tight (α := α) hk hR hRL hM hγ
  have hC := tightElemCapConst3D_le_elem hk hR hM
  have hCt := tightElemCapConst3D_pos k R M
  have hCp : tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) ≤
      elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    Real.rpow_le_rpow hCt.le hC h1κ
  have hdiv : elemNoiseThreshold3D k R L M α γ /
        elemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) ≤
      tightElemNoiseThreshold3D k R L M α γ /
        tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    div_le_div₀ (tightElemNoiseThreshold3D_pos hk R L M α γ).le hthr
      (Real.rpow_pos_of_pos hCt _) hCp
  unfold elemCapNoiseThreshold3D tightElemCapNoiseThreshold3D
  exact min_le_min_left 1
    (Real.rpow_le_rpow (div_nonneg (elemNoiseThreshold3D_pos hk R L M α γ).le
      (Real.rpow_nonneg (elemCapConst3D_pos k R M).le _)) hdiv (by positivity))

theorem tightElemCapRate3D_lt_tightElemNoiseThreshold3D {k : ℝ} (hk : 0 < k)
    (R L M α γ ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδt : δ < tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂) :
    tightElemCapRate3D k R M ε₁ ε₂ δ < tightElemNoiseThreshold3D k R L M α γ := by
  have hκ := elemCapsExp3D_pos ε₁ ε₂
  have hCκ := Real.rpow_pos_of_pos (tightElemCapConst3D_pos k R M) (1 - elemCapsExp3D ε₁ ε₂)
  have hq : 0 ≤ tightElemNoiseThreshold3D k R L M α γ /
      tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂) :=
    (div_pos (tightElemNoiseThreshold3D_pos hk R L M α γ) hCκ).le
  have hδ2 : δ < (tightElemNoiseThreshold3D k R L M α γ /
      tightElemCapConst3D k R M ^ (1 - elemCapsExp3D ε₁ ε₂)) ^ (1 / elemCapsExp3D ε₁ ε₂) :=
    hδt.trans_le (min_le_right _ _)
  have h1 := Real.rpow_lt_rpow hδ hδ2 hκ
  rw [← Real.rpow_mul hq, one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  unfold tightElemCapRate3D
  exact (lt_div_iff₀ hCκ).mp h1

/-- **3D limited-aperture log stability with tightened Wave-3 threshold and cap rate.** -/
theorem norm_sub_le_rate_of_caps_tightElem {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂) (hM₁ : ‖η₁‖ ≤ M)
    (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hHα : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδt : δ < tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * tightElemCapRate3D k R M ε₁ ε₂ δ)) ^
          (-rateExponent α γ) := by
  have hδ1 : δ ≤ 1 := (hδt.trans_le (min_le_left _ _)).le
  exact norm_sub_le_rate_of_noisy_farField_tightElemThreshold hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hHα (tightElemCapRate3D k R M ε₁ ε₂ δ)
    (tightElemCapRate3D_pos k R M ε₁ ε₂ hδ)
    (tightElemCapRate3D_lt_tightElemNoiseThreshold3D hk R L M α γ ε₁ ε₂ hδ.le hδt)
    fun θ ω hθ hω =>
      (norm_farFieldData_sub_le_capRate hk hX hR hXsub hM η₁ η₂ hp₁ hp₂ hM₁ hM₂ hq₁ hq₂ hε₁ hε₂
        hδ.le hcap ω θ hω hθ).trans (capRate_le_tightElem hk hR hM hε₁ hε₂ hδ hδ1)

/-- Monotonicity of `capSampleBudget3D`: raising the admissible noise threshold lowers sample
count. -/
theorem capSampleBudget3D_anti_delta {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ ≤ δ₁) :
    capSampleBudget3D ε₁ ε₂ δ₁ ≤ capSampleBudget3D ε₁ ε₂ δ₂ := by
  have hstep : ChoiceFreeCapContinuation3D.schedStep ε₁ ε₂ δ₂ ≤
      ChoiceFreeCapContinuation3D.schedStep ε₁ ε₂ δ₁ := by
    unfold ChoiceFreeCapContinuation3D.schedStep
    exact min_le_min_right _ (min_le_min_right _ hδ)
  have hspos : 0 < ChoiceFreeCapContinuation3D.schedStep ε₁ ε₂ δ₂ := by
    unfold ChoiceFreeCapContinuation3D.schedStep
    exact lt_min (lt_min hδ₂ (by norm_num)) (by positivity)
  have hinv : (ChoiceFreeCapContinuation3D.schedStep ε₁ ε₂ δ₁)⁻¹ ≤
      (ChoiceFreeCapContinuation3D.schedStep ε₁ ε₂ δ₂)⁻¹ :=
    inv_anti₀ hspos hstep
  unfold capSampleBudget3D
  exact Nat.pow_le_pow_left (by have := Nat.ceil_mono hinv; omega) 6

/-- Monotonicity of `capNetBudget3D`: raising the admissible noise threshold shrinks the candidate
net size. -/
theorem capNetBudget3D_anti_delta (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) {δ₁ δ₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hδ : δ₂ ≤ δ₁)
    (hcb : 0 ≤ ChoiceFreeCapContinuation3D.coeffBound k hR M) :
    capNetBudget3D k hR M δ₁ ≤ capNetBudget3D k hR M δ₂ := by
  have hm : ⌈ChoiceFreeCapContinuation3D.coeffBound k hR M / δ₁⌉₊ ≤
      ⌈ChoiceFreeCapContinuation3D.coeffBound k hR M / δ₂⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_left hcb hδ₂ hδ)
  have hN : ChoiceFreeCapContinuation3D.schedDeg k R δ₁ ≤
      ChoiceFreeCapContinuation3D.schedDeg k R δ₂ := by
    unfold ChoiceFreeCapContinuation3D.schedDeg
    exact Nat.add_le_add_left (Nat.ceil_mono (inv_anti₀ hδ₂ hδ)) _
  unfold capNetBudget3D
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left 2 hN))))

/-- Tightened Wave-3 cap threshold gives no larger sample budget than `ElementaryWiring3D`. -/
theorem capSampleBudget3D_tight_le_elem {k R L M α γ ε₁ ε₂ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    capSampleBudget3D ε₁ ε₂ (tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂) ≤
      capSampleBudget3D ε₁ ε₂ (elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂) :=
  capSampleBudget3D_anti_delta hε₁ hε₂
    (elemCapNoiseThreshold3D_pos hk R L M α γ ε₁ ε₂)
    (elemCapNoiseThreshold3D_le_tight hk hR hRL hM hγ hε₁ hε₂)

end TightNonlinear2DAndCapBudgets

/-! ## Section 3: Multi-trial averaging and multi-frequency Ewald band union -/

section MultiTrialAndMultiFreqAveraging3D

/-- Deterministic `m`-trial sample mean of complex far-field measurements. -/
def avgFarField {m : ℕ} (F : Fin m → ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ i : Fin m, F i

/-- **Cauchy–Schwarz RMS averaging bound** across `m ≥ 1` noisy trials with bounds `δ i`. -/
theorem norm_avgFarField_sub_le_rms {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) (f₀ : ℂ)
    (δ : Fin m → ℝ) (hδ : ∀ i : Fin m, ‖F i - f₀‖ ≤ δ i) :
    ‖avgFarField F - f₀‖ ≤ Real.sqrt ((∑ i : Fin m, δ i ^ 2) / (m : ℝ)) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff : avgFarField F - f₀ = (m : ℂ)⁻¹ * ∑ i : Fin m, (F i - f₀) := by
    unfold avgFarField
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hmc, one_mul]
  have hδnn : ∀ i : Fin m, 0 ≤ δ i := fun i => (norm_nonneg _).trans (hδ i)
  have hsum_nn : 0 ≤ ∑ i : Fin m, δ i := Finset.sum_nonneg fun i _ => hδnn i
  have hcs : (∑ i : Fin m, δ i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, δ i ^ 2 := by
    simpa only [Finset.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := δ)
  have hnorm_sum : ‖∑ i : Fin m, (F i - f₀)‖ ≤ ∑ i : Fin m, δ i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hδ i)
  have hmain : ‖avgFarField F - f₀‖ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, δ i := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  refine hmain.trans ((Real.le_sqrt (by positivity) (by positivity)).mpr ?_)
  calc ((m : ℝ)⁻¹ * ∑ i : Fin m, δ i) ^ 2
      = (∑ i : Fin m, δ i) ^ 2 / (m : ℝ) ^ 2 := by ring
    _ ≤ ((m : ℝ) * ∑ i : Fin m, δ i ^ 2) / (m : ℝ) ^ 2 := by gcongr
    _ = (∑ i : Fin m, δ i ^ 2) / (m : ℝ) := by field_simp [hmr.ne']

/-- **Exact `δ / √m` variance reduction** for pairwise real-orthogonal noise realizations. -/
theorem norm_avgFarField_sub_le_orth {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) (f₀ : ℂ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i : Fin m, ‖F i - f₀‖ ≤ δ)
    (horth : ∀ i j : Fin m, i ≠ j → ⟪F i - f₀, F j - f₀⟫ = 0) :
    ‖avgFarField F - f₀‖ ≤ δ / Real.sqrt (m : ℝ) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set e : Fin m → ℂ := fun i => F i - f₀
  have hdiff : avgFarField F - f₀ = (m : ℂ)⁻¹ * ∑ i : Fin m, e i := by
    unfold avgFarField
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hmc, one_mul]
  have hpyth : ‖∑ i : Fin m, e i‖ ^ 2 = ∑ i : Fin m, ‖e i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq (e i)
    · intro j _ hji; exact horth i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_le : ‖∑ i : Fin m, e i‖ ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
    rw [hpyth]
    calc ∑ i : Fin m, ‖e i‖ ^ 2
        ≤ ∑ _i : Fin m, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hδ i) 2
      _ = (m : ℝ) * δ ^ 2 := by simp
  have hsum_norm : ‖∑ i : Fin m, e i‖ ≤ Real.sqrt (m : ℝ) * δ := by
    have hrhs_nn : 0 ≤ Real.sqrt (m : ℝ) * δ := by positivity
    have hsq_eq : (Real.sqrt (m : ℝ) * δ) ^ 2 = (m : ℝ) * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmr.le]
    have hsum_le' : ‖∑ i : Fin m, e i‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * δ) ^ 2 := by
      linarith [hsum_le, hsq_eq]
    nlinarith [norm_nonneg (∑ i : Fin m, e i), hrhs_nn, hsum_le']
  calc ‖avgFarField F - f₀‖
      = (m : ℝ)⁻¹ * ‖∑ i : Fin m, e i‖ := by rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * δ) := by gcongr
    _ = δ / Real.sqrt (m : ℝ) := by
        have hsq : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmr).ne'
        rw [eq_div_iff hsq]
        calc (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * δ) * Real.sqrt (m : ℝ)
            = (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) ^ 2 * δ) := by ring
          _ = (m : ℝ)⁻¹ * ((m : ℝ) * δ) := by rw [Real.sq_sqrt hmr.le]
          _ = δ := by field_simp [hmr.ne']

/-- **Multi-frequency Ewald band union stability:** if measurable bands `E i` cover
`closedBall 0 K`, combining per-band Fourier `L²` errors `ε i` with an `H^α` tail gives
`∫ ‖𝓕 f‖² ≤ ∑ ε_i² + K^{-2α} S_H²`. -/
theorem multiFreq_ewald_band_union_stability_3D {m : ℕ} (f : R3 → ℂ)
    (E : Fin m → Set R3) (hEm : ∀ i : Fin m, MeasurableSet (E i))
    {K α S_H : ℝ} (hK : 0 < K) (hα : 0 < α) (_hSH : 0 ≤ S_H)
    (hcover : closedBall (0 : R3) K ⊆ ⋃ i : Fin m, E i)
    (hint : Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 ≤ S_H ^ 2)
    (ε : Fin m → ℝ) (hε : ∀ i : Fin m, ∫ ζ in E i, ‖𝓕 f ζ‖ ^ 2 ≤ ε i ^ 2) :
    ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 ≤ (∑ i : Fin m, ε i ^ 2) + K ^ (-(2 * α)) * S_H ^ 2 := by
  set B := closedBall (0 : R3) K
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hnn : ∀ ζ : R3, 0 ≤ ‖𝓕 f ζ‖ ^ 2 := fun ζ => sq_nonneg _
  have hsplit : ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 =
      (∫ ζ in B, ‖𝓕 f ζ‖ ^ 2) + (∫ ζ in Bᶜ, ‖𝓕 f ζ‖ ^ 2) :=
    (integral_add_compl hBm hint).symm
  have hlow_union : ∫ ζ in B, ‖𝓕 f ζ‖ ^ 2 ≤ ∫ ζ in ⋃ i : Fin m, E i, ‖𝓕 f ζ‖ ^ 2 :=
    setIntegral_mono_set hint.integrableOn (Eventually.of_forall hnn)
      (Eventually.of_forall hcover)
  have hunion_finset : ∀ s : Finset (Fin m),
      ∫ ζ in ⋃ i ∈ s, E i, ‖𝓕 f ζ‖ ^ 2 ≤ ∑ i ∈ s, ∫ ζ in E i, ‖𝓕 f ζ‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
      set U : Set R3 := ⋃ i ∈ t, E i
      have hUm : MeasurableSet U :=
        Finset.measurableSet_biUnion t fun i _ => hEm i
      have hsplitU : E a ∪ U = E a ∪ (U \ E a) := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
      rw [hsplitU, setIntegral_union disjoint_sdiff_self_right (hUm.diff (hEm a))
        hint.integrableOn hint.integrableOn]
      have hsub : ∫ ζ in U \ E a, ‖𝓕 f ζ‖ ^ 2 ≤ ∫ ζ in U, ‖𝓕 f ζ‖ ^ 2 :=
        setIntegral_mono_set hint.integrableOn (Eventually.of_forall hnn)
          (Eventually.of_forall Set.sdiff_subset)
      linarith
  have hunion_sum : ∫ ζ in ⋃ i : Fin m, E i, ‖𝓕 f ζ‖ ^ 2 ≤
      ∑ i : Fin m, ∫ ζ in E i, ‖𝓕 f ζ‖ ^ 2 := by
    have hEq : (⋃ i : Fin m, E i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), E i := by simp
    rw [hEq]; exact hunion_finset Finset.univ
  have hlow : ∫ ζ in B, ‖𝓕 f ζ‖ ^ 2 ≤ ∑ i : Fin m, ε i ^ 2 :=
    (hlow_union.trans hunion_sum).trans (Finset.sum_le_sum fun i _ => hε i)
  have hhigh_pw : ∀ ζ ∈ Bᶜ, ‖𝓕 f ζ‖ ^ 2 ≤ K ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) := by
    intro ζ hζ
    have hgt : K < ‖ζ‖ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right] at hζ
      linarith
    have hKpow : K ^ (2 * α) ≤ ‖ζ‖ ^ (2 * α) :=
      Real.rpow_le_rpow hK.le hgt.le (by positivity)
    have hmul : 1 ≤ K ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α) := by
      rw [Real.rpow_neg hK.le]
      have hKp : 0 < K ^ (2 * α) := Real.rpow_pos_of_pos hK _
      exact (one_le_inv_mul₀ hKp).mpr hKpow
    nlinarith [sq_nonneg ‖𝓕 f ζ‖]
  have hhigh : ∫ ζ in Bᶜ, ‖𝓕 f ζ‖ ^ 2 ≤ K ^ (-(2 * α)) * S_H ^ 2 := by
    calc ∫ ζ in Bᶜ, ‖𝓕 f ζ‖ ^ 2
        ≤ ∫ ζ in Bᶜ, K ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) :=
          setIntegral_mono_on hint.integrableOn (hsob_int.const_mul _).integrableOn hBm.compl
            hhigh_pw
      _ = K ^ (-(2 * α)) * ∫ ζ in Bᶜ, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 := integral_const_mul _ _
      _ ≤ K ^ (-(2 * α)) * ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hsob_int (Eventually.of_forall fun ζ => by positivity))
            (Real.rpow_nonneg hK.le _)
      _ ≤ K ^ (-(2 * α)) * S_H ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hK.le _)
  linarith

/-- Specialization of `multiFreq_ewald_band_union_stability_3D` to Ewald balls
`closedBall 0 (2 * k i)` covering `closedBall 0 K`. -/
theorem multiFreq_ewald_ball_union_stability_3D {m : ℕ} (f : R3 → ℂ) (k : Fin m → ℝ)
    {K α S_H : ℝ} (hK : 0 < K) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hcover : ∃ i₀ : Fin m, K ≤ 2 * k i₀)
    (hint : Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 ≤ S_H ^ 2)
    (ε : Fin m → ℝ)
    (hε : ∀ i : Fin m, ∫ ζ in closedBall (0 : R3) (2 * k i), ‖𝓕 f ζ‖ ^ 2 ≤ ε i ^ 2) :
    ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 ≤ (∑ i : Fin m, ε i ^ 2) + K ^ (-(2 * α)) * S_H ^ 2 := by
  refine multiFreq_ewald_band_union_stability_3D f (fun i => closedBall (0 : R3) (2 * k i))
    (fun _ => measurableSet_closedBall) hK hα hSH ?_ hint hsob_int hsob ε hε
  obtain ⟨i₀, hi₀⟩ := hcover
  exact (closedBall_subset_closedBall hi₀).trans
    (Set.subset_iUnion (fun i => closedBall (0 : R3) (2 * k i)) i₀)

end MultiTrialAndMultiFreqAveraging3D

/-! ## Section 4: Machine-checked Wave-3 benchmarks and capstone -/

section BenchmarksAndCapstone

private theorem eight_exp_four_ge_435 : (435 : ℝ) ≤ 8 * Real.exp 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he.le 4
  rw [hpow]; norm_num at h4 ⊢; linarith

private theorem t352_exp_six_ge_8700 : (8700 : ℝ) ≤ 352 * Real.exp 6 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h6 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  rw [hpow]; norm_num at h6 ⊢; linarith

/-- **Universal `> 145×` tightening** of `tightElemDualShellP3D` vs `elemDualShellP3D`. -/
theorem wave3_benchmark_dualShellP_ratio {k R d : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hd : 0 < d) :
    145 * tightElemDualShellP3D k R d ≤ elemDualShellP3D k R d := by
  have hR' : 0 ≤ R + d := by linarith
  have hΔ := radialDelta3D_pos hR' hd
  have hG := elemGradientIntegral3D_nonneg hk hd
  have hV := elemValueIntegral3D_nonneg hk hd
  have hm1 : 145 * tightElemShellM₁3D (R + d) d ≤ elemShellM₁3D (R + d) d := by
    unfold tightElemShellM₁3D elemShellM₁3D
    have hcoeff : 145 * (3 : ℝ) ≤ 8 * Real.exp 4 := by linarith [eight_exp_four_ge_435]
    have hfac : 0 ≤ 2 * (R + d + d) / radialDelta3D (R + d) d := by positivity
    nlinarith
  have hm2 : 145 * tightElemShellM₂3D (R + d) d ≤ elemShellM₂3D (R + d) d := by
    unfold tightElemShellM₂3D elemShellM₂3D
    have hc1 : 145 * (60 : ℝ) ≤ 352 * Real.exp 6 := by linarith [t352_exp_six_ge_8700]
    have hc2 : 145 * (3 : ℝ) ≤ 8 * Real.exp 4 := by linarith [eight_exp_four_ge_435]
    have hf1 : 0 ≤ 4 * (R + d + d) ^ 2 / radialDelta3D (R + d) d ^ 2 := by positivity
    have hf2 : 0 ≤ 6 / radialDelta3D (R + d) d := by positivity
    nlinarith
  unfold tightElemDualShellP3D elemDualShellP3D
  nlinarith

/-- **Universal `> 145×` tightening** of `tightElemMainCoef2D` vs `elemMainCoef2D`. -/
theorem wave3_benchmark_mainCoef2D_ratio {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    145 * tightElemMainCoef2D k R ≤ elemMainCoef2D k R := by
  have hΔ := shellDelta2D_pos hR
  have hG := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hm1 : 145 * tightElemShellM₁2D R ≤ SmoothRadialCutoff2D.elemShellM₁2D R := by
    unfold tightElemShellM₁2D SmoothRadialCutoff2D.elemShellM₁2D
    have hcoeff : 145 * (3 : ℝ) ≤ 8 * Real.exp 4 := by linarith [eight_exp_four_ge_435]
    have hfac : 0 ≤ 2 * (R + 1 / 2) / shellDelta2D R := by positivity
    nlinarith
  have hm2 : 145 * tightElemShellM₂2D R ≤ SmoothRadialCutoff2D.elemShellM₂2D R := by
    unfold tightElemShellM₂2D SmoothRadialCutoff2D.elemShellM₂2D
    have hc1 : 145 * (60 : ℝ) ≤ 352 * Real.exp 6 := by linarith [t352_exp_six_ge_8700]
    have hc2 : 145 * (3 : ℝ) ≤ 8 * Real.exp 4 := by linarith [eight_exp_four_ge_435]
    have hf1 : 0 ≤ 4 * (R + 1 / 2) ^ 2 / shellDelta2D R ^ 2 := by positivity
    have hf2 : 0 ≤ 4 / shellDelta2D R := by positivity
    nlinarith
  unfold tightElemMainCoef2D elemMainCoef2D
  nlinarith

/-- **100-trial orthogonal averaging benchmark:** exact `10×` noise reduction (`δ / 10`). -/
theorem wave3_benchmark_avgFarField_100_trials (F : Fin 100 → ℂ) (f₀ : ℂ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i : Fin 100, ‖F i - f₀‖ ≤ δ)
    (horth : ∀ i j : Fin 100, i ≠ j → ⟪F i - f₀, F j - f₀⟫ = 0) :
    ‖avgFarField F - f₀‖ ≤ δ / 10 := by
  have h := norm_avgFarField_sub_le_orth (by norm_num : 0 < 100) F f₀ hδ0 hδ horth
  have hsq : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [hsq] at h

/-- **AH16 capstone — Wave 3 practical lab-noise tightening in 3D and 2D:**
1. 3D dual-Runge shell `> 145×` tightening and noise-threshold sandwich
   `δ₀_elem ≤ δ₀_tight ≤ δ₀_explicit`.
2. 2D passive resolvent sandwich `Λ_2D ≤ Λ_tight_2D ≤ Λ_elem_2D` and `> 145×` shell tightening.
3. 3D cap-to-sphere threshold and sample-budget improvement over `ElementaryWiring3D`.
4. Exact `10×` noise reduction across 100 pairwise real-orthogonal trials. -/
theorem tight_lab_scattering_wave3_3D_capstone :
    (∀ {k R d : ℝ}, 0 ≤ k → 0 < R → 0 < d →
      145 * tightElemDualShellP3D k R d ≤ elemDualShellP3D k R d) ∧
    (∀ {k R L M α γ : ℝ}, 0 < k → (hR : 0 < R) → (hRL : 2 * R < L) → 0 ≤ M → 0 < γ →
      elemNoiseThreshold3D k R L M α γ ≤ tightElemNoiseThreshold3D k R L M α γ ∧
      tightElemNoiseThreshold3D k R L M α γ ≤ explicitNoiseThreshold k hR hRL M α γ) ∧
    (∀ {k R M : ℝ}, 0 < k → (hR : 0 < R) → 0 ≤ M →
      explicitResolventBound2D k hR M ≤ tightElemResolventBound2D k R M ∧
      tightElemResolventBound2D k R M ≤ elemResolventBound2D k R M ∧
      145 * tightElemMainCoef2D k R ≤ elemMainCoef2D k R) ∧
    (∀ {k R L M α γ ε₁ ε₂ : ℝ}, 0 < k → 0 < R → 2 * R < L → 0 ≤ M → 0 < γ →
      0 < ε₁ → 0 < ε₂ →
      capSampleBudget3D ε₁ ε₂ (tightElemCapNoiseThreshold3D k R L M α γ ε₁ ε₂) ≤
        capSampleBudget3D ε₁ ε₂ (elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂)) ∧
    (∀ (F : Fin 100 → ℂ) (f₀ : ℂ) {δ : ℝ}, 0 ≤ δ →
      (∀ i : Fin 100, ‖F i - f₀‖ ≤ δ) →
      (∀ i j : Fin 100, i ≠ j → ⟪F i - f₀, F j - f₀⟫ = 0) →
      ‖avgFarField F - f₀‖ ≤ δ / 10) :=
  ⟨fun hk hR hd => wave3_benchmark_dualShellP_ratio hk hR hd,
   fun hk hR hRL hM hγ =>
     ⟨elemNoiseThreshold3D_le_tight hk hR hRL hM hγ,
      tightElemNoiseThreshold3D_le_explicit hk hR hRL hM hγ⟩,
   fun hk hR hM =>
     ⟨explicitResolventBound2D_le_tightElem hk hR hM,
      tightElemResolventBound2D_le_elem hk hR hM,
      wave3_benchmark_mainCoef2D_ratio hk hR⟩,
   fun hk hR hRL hM hγ hε₁ hε₂ =>
     capSampleBudget3D_tight_le_elem hk hR hRL hM hγ hε₁ hε₂,
   fun F f₀ _ hδ0 hδ horth => wave3_benchmark_avgFarField_100_trials F f₀ hδ0 hδ horth⟩

end BenchmarksAndCapstone

end MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D
