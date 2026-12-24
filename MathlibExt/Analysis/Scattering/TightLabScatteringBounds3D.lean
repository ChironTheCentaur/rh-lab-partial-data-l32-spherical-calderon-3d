/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
public import MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
public import MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D

/-!
# Tight practical lab-noise scattering bounds in 3D and 2D (AH9)

Wave 1 tightening of the elementary closed-form scattering bounds for practical laboratory noise
levels, replacing loose worst-case numerical factors without changing any existing file:

1. **Sharp 1D `Real.smoothTransition` derivative bounds & tight shell/resolvent bounds:**
   - `abs_deriv_smoothTransition_le_three` (`|ψ'(t)| ≤ 3`, improving `8 e⁴ ≈ 436.8` by `145.6×`)
     and `abs_deriv_deriv_smoothTransition_le_sixty` (`|ψ''(t)| ≤ 60`, improving
     `352 e⁶ ≈ 142,007` by `2,366.8×`), proved via exact sum-of-squares certificates against
     `Real.sum_le_exp_of_nonneg`.
   - `tightElemShellM₁3D`, `tightElemShellM₂3D`, `tightElemShellM₁2D`, `tightElemShellM₂2D`,
     dominating `shellM₁`, `shellM₂`, `shellM₁2D`, `shellM₂2D` and strictly dominated by the
     previous `elemShellM*` constants.
   - `tightElemShellP3D`, `tightElemShellQ3D`, `tightElemResolventBound3D` with
     `explicitResolventBound ≤ tightElemResolventBound3D ≤ elemResolventBound3D` and
     `norm_lsResolvent_le_tightElem_3D`.
2. **Exact ball integral & spherical rearrangement for the 3D Helmholtz Green kernel:**
   - `lintegral_inv_norm_ball_R3`: `∫⁻ z in ball 0 R, ‖z‖⁻¹ = 2π R²`.
   - `lintegral_eNorm_helmholtzGreen3D_sub_le_tight`: spherical rearrangement gives
     `sup_{x ∈ ℝ³} ∫⁻ y in B_R, ‖G_k(x - y)‖ ≤ R² / 2`.
   - `tightElemContrastLip3D k R = k² R² / 2` (`1.633×` tighter than `elemContrastLip3D k R`),
     `norm_helmholtzVolumeBilin_lInf_le_tight`, and tighter Neumann / near-passive / near-damped
     active resolvent ball theorems.
3. **Tight Born remainder & Pythagorean high-frequency Sobolev stability:**
   - `norm_farField_sub_born_sub_le_tight` keeping the exact factor `(2 - q) / (1 - q)²` instead
     of `8`, and parameterized `tightElemBornRadius3D k R q θ`.
   - `spectralProj_pythagorean_3D`, `sqrt_add_mul_sq_add_sq_le`, and
     `tight_highFreq_born_sobolev_stability_3D`:
     `‖u‖ ≤ (1 - θ)⁻¹ * √((8 / √(3k) * δ)² + (π^α * S_H * k^(-α))²)`.
4. **Tight Schrödinger optimal-`k(δ)` Hölder collapse & lab-noise certificates:**
   - `tightOptFreqSchrodinger`, `tightElemSchrodingerConst`, and
     `tight_schrodinger_optFreq_holder_collapse_3D` (strictly dominating the `AH6` optimal-`k`
     bound for all `α, S_H, δ > 0`).
   - Machine-checked numerical certificates `lab_benchmark_k10_delta1e3` (`< 11 / 100`),
     `lab_benchmark_k20_delta1e3` (`< 3 / 100`), and `lab_benchmark_schrodinger_delta1e3`
     (`< 18 / 100`).
5. **Unified 5-clause capstone:** `tight_lab_scattering_bounds_3D_capstone`.

All results depend strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform

open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
open MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.RefractiveIndexTomography
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D

/-! ### Section 1: Sharp 1D `smoothTransition` bounds & tight shell/resolvent constants -/

section TightShell

private theorem smoothTransition_symm (t : ℝ) :
    Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
  have hD : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := Real.smoothTransition.pos_denom t
  have h1 : Real.smoothTransition (1 - t) =
      expNegInvGlue (1 - t) / (expNegInvGlue (1 - t) + expNegInvGlue (1 - (1 - t))) := rfl
  have h2 : Real.smoothTransition t =
      expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t)) := rfl
  rw [h1, h2, show 1 - (1 - t) = t by ring, add_comm (expNegInvGlue (1 - t))]
  field_simp [hD.ne']
  ring

private theorem deriv_smoothTransition_symm (t : ℝ) :
    deriv Real.smoothTransition (1 - t) = deriv Real.smoothTransition t := by
  have h1 : HasDerivAt (fun x => Real.smoothTransition (1 - x))
      (deriv Real.smoothTransition (1 - t) * (-1)) t := by
    have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - t)) (1 - t) :=
      (hasDerivAt_smoothTransition (1 - t)).deriv ▸ hasDerivAt_smoothTransition (1 - t)
    have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    exact hs.comp t hc
  have h2 : HasDerivAt (fun x => 1 - Real.smoothTransition x)
      (-deriv Real.smoothTransition t) t := by
    have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      (hasDerivAt_smoothTransition t).deriv ▸ hasDerivAt_smoothTransition t
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hs
  have heq : (fun x => Real.smoothTransition (1 - x)) = fun x => 1 - Real.smoothTransition x :=
    funext smoothTransition_symm
  rw [heq] at h1
  have := h1.unique h2
  linarith

private theorem deriv_deriv_smoothTransition_symm (t : ℝ) :
    deriv (deriv Real.smoothTransition) (1 - t) = -deriv (deriv Real.smoothTransition) t := by
  have h1 : HasDerivAt (fun x => deriv Real.smoothTransition (1 - x))
      (deriv (deriv Real.smoothTransition) (1 - t) * (-1)) t := by
    have hs : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) (1 - t)) (1 - t) :=
      (hasDerivAt_deriv_smoothTransition (1 - t)).deriv ▸ hasDerivAt_deriv_smoothTransition (1 - t)
    have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    exact hs.comp t hc
  have h2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) t) t :=
    (hasDerivAt_deriv_smoothTransition t).deriv ▸ hasDerivAt_deriv_smoothTransition t
  have heq : (fun x => deriv Real.smoothTransition (1 - x)) = deriv Real.smoothTransition :=
    funext deriv_smoothTransition_symm
  rw [heq] at h1
  have := h1.unique h2
  linarith

private theorem sos_first_deriv {w : ℝ} (hw : 0 ≤ w) :
    (w + 2) ^ 2 + 4 ≤ 3 * (3 + w + w ^ 2 / 2 + w ^ 3 / 6) := by
  have h : 3 * (3 + w + w ^ 2 / 2 + w ^ 3 / 6) - ((w + 2) ^ 2 + 4) =
      w ^ 3 / 2 + (w - 1) ^ 2 / 2 + 1 / 2 := by ring
  nlinarith [pow_nonneg hw 3, sq_nonneg (w - 1)]

private theorem sos_second_deriv (w : ℝ) :
    (w + 2) ^ 4 + 2 * (w + 2) ^ 3 + 8 * (w + 2) ^ 2 + 32 ≤
      60 * (4 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24) := by
  have h : 60 * (4 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24) -
      ((w + 2) ^ 4 + 2 * (w + 2) ^ 3 + 8 * (w + 2) ^ 2 + 32) =
      3 / 2 * (w ^ 2 - 6) ^ 2 + 4 * (w - 7 / 2) ^ 2 + 41 := by ring
  nlinarith [sq_nonneg (w ^ 2 - 6), sq_nonneg (w - 7 / 2)]

private theorem taylor_exp_four {w : ℝ} (hw : 0 ≤ w) :
    1 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ Real.exp w := by
  have h := Real.sum_le_exp_of_nonneg hw 4
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private theorem taylor_exp_five {w : ℝ} (hw : 0 ≤ w) :
    1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ Real.exp w := by
  have h := Real.sum_le_exp_of_nonneg hw 5
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private theorem abs_deriv_smoothTransition_le_three_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    |deriv Real.smoothTransition t| ≤ 3 := by
  by_cases ht0 : t ≤ 0
  · rw [(hasDerivAt_smoothTransition t).deriv, expNegInvGlue.zero_of_nonpos ht0,
      (hasDerivAt_expNegInvGlue t).deriv, expNegInvGlue.zero_of_nonpos ht0]
    simp
  · push Not at ht0
    have h1t : 0 < 1 - t := by linarith
    set u := t⁻¹
    set v := (1 - t)⁻¹
    set w := u - v
    set g1 := Real.exp (-v)
    set r := Real.exp (-w)
    have hgt : expNegInvGlue t = Real.exp (-u) := by
      simp [expNegInvGlue, not_le.mpr ht0, u]
    have hg1t : expNegInvGlue (1 - t) = g1 := by
      simp [expNegInvGlue, not_le.mpr h1t, v, g1]
    have hu_ge : 2 ≤ u := by
      have : u = 1 / t := one_div t |>.symm
      rw [this, le_div_iff₀ ht0]; linarith
    have hv_pos : 0 < v := inv_pos.mpr h1t
    have hv_le : v ≤ 2 := by
      have : v = 1 / (1 - t) := one_div (1 - t) |>.symm
      rw [this, div_le_iff₀ h1t]; linarith
    have hw_nn : 0 ≤ w := by
      have : v ≤ u := inv_anti₀ ht0 (by linarith)
      linarith
    have hgt_eq : expNegInvGlue t = r * g1 := by
      rw [hgt, show r * g1 = Real.exp (-w + -v) from (Real.exp_add _ _).symm]
      congr 1; ring
    have hg1_pos : 0 < g1 := Real.exp_pos _
    have hr_pos : 0 < r := Real.exp_pos _
    have hnum_eq :
        deriv expNegInvGlue t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
          expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t)) =
        (u ^ 2 + v ^ 2) * r * g1 ^ 2 := by
      rw [(hasDerivAt_expNegInvGlue t).deriv, (hasDerivAt_expNegInvGlue (1 - t)).deriv,
        hgt_eq, hg1t]
      change (u ^ 2 * (r * g1)) * (r * g1 + g1) -
        (r * g1) * (u ^ 2 * (r * g1) - v ^ 2 * g1) = _
      ring
    have hden_eq : (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2 = (r + 1) ^ 2 * g1 ^ 2 := by
      rw [hgt_eq, hg1t]; ring
    rw [(hasDerivAt_smoothTransition t).deriv, hnum_eq, hden_eq]
    have hsimp : (u ^ 2 + v ^ 2) * r * g1 ^ 2 / ((r + 1) ^ 2 * g1 ^ 2) =
        (u ^ 2 + v ^ 2) * r / (r + 1) ^ 2 := by
      field_simp [hg1_pos.ne']
    rw [hsimp, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have huv : u ^ 2 + v ^ 2 ≤ (w + 2) ^ 2 + 4 := by
      have hu_le : u ≤ w + 2 := by linarith
      have hu_nn : 0 ≤ u := by linarith
      nlinarith
    have hinv : r⁻¹ = Real.exp w := by rw [← Real.exp_neg, neg_neg]
    have hsum : 3 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ (r + 1) ^ 2 / r := by
      have h1 : (r + 1) ^ 2 / r = r + 2 + r⁻¹ := by field_simp [hr_pos.ne']; ring
      rw [h1, hinv]
      linarith [taylor_exp_four hw_nn]
    have hmul : (u ^ 2 + v ^ 2) ≤ 3 * ((r + 1) ^ 2 / r) := by
      linarith [sos_first_deriv hw_nn]
    have hfin := mul_le_mul_of_nonneg_right hmul hr_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hr_pos.ne'] at hfin
    exact hfin

/-- **Sharp elementary first-derivative bound** for `Real.smoothTransition`: `|ψ'(t)| ≤ 3`
(`145.6×` tighter than `8 * exp 4 ≈ 436.79`). -/
theorem abs_deriv_smoothTransition_le_three (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ 3 := by
  rcases le_total t (1 / 2) with h | h
  · exact abs_deriv_smoothTransition_le_three_of_le_half h
  · rw [← deriv_smoothTransition_symm t]
    exact abs_deriv_smoothTransition_le_three_of_le_half (by linarith)

private theorem abs_deriv_deriv_smoothTransition_le_sixty_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    |deriv (deriv Real.smoothTransition) t| ≤ 60 := by
  by_cases ht0 : t ≤ 0
  · rw [(hasDerivAt_deriv_smoothTransition t).deriv, expNegInvGlue.zero_of_nonpos ht0,
      (hasDerivAt_expNegInvGlue t).deriv, (hasDerivAt_deriv_expNegInvGlue t).deriv,
      expNegInvGlue.zero_of_nonpos ht0]
    simp
  · push Not at ht0
    have h1t : 0 < 1 - t := by linarith
    set u := t⁻¹
    set v := (1 - t)⁻¹
    set w := u - v
    set g1 := Real.exp (-v)
    set r := Real.exp (-w)
    have hgt : expNegInvGlue t = Real.exp (-u) := by
      simp [expNegInvGlue, not_le.mpr ht0, u]
    have hg1t : expNegInvGlue (1 - t) = g1 := by
      simp [expNegInvGlue, not_le.mpr h1t, v, g1]
    have hu_ge : 2 ≤ u := by
      have : u = 1 / t := one_div t |>.symm
      rw [this, le_div_iff₀ ht0]; linarith
    have hv_pos : 0 < v := inv_pos.mpr h1t
    have hv_le : v ≤ 2 := by
      have : v = 1 / (1 - t) := one_div (1 - t) |>.symm
      rw [this, div_le_iff₀ h1t]; linarith
    have hw_nn : 0 ≤ w := by
      have : v ≤ u := inv_anti₀ ht0 (by linarith)
      linarith
    have hgt_eq : expNegInvGlue t = r * g1 := by
      rw [hgt, show r * g1 = Real.exp (-w + -v) from (Real.exp_add _ _).symm]
      congr 1; ring
    have hg1_pos : 0 < g1 := Real.exp_pos _
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set cr := -u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 * v ^ 2 - v ^ 4 + 2 * v ^ 3
    set c1 := u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 * v ^ 2 + v ^ 4 + 2 * v ^ 3
    have hnum_eq :
        (deriv (deriv expNegInvGlue) t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
          expNegInvGlue t * (deriv (deriv expNegInvGlue) t + deriv (deriv expNegInvGlue) (1 - t)))
          * (expNegInvGlue t + expNegInvGlue (1 - t)) -
        2 * (deriv expNegInvGlue t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
          expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))) *
          (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t)) =
        r * (r * cr + c1) * g1 ^ 3 := by
      rw [(hasDerivAt_expNegInvGlue t).deriv, (hasDerivAt_expNegInvGlue (1 - t)).deriv,
        (hasDerivAt_deriv_expNegInvGlue t).deriv, (hasDerivAt_deriv_expNegInvGlue (1 - t)).deriv,
        hgt_eq, hg1t]
      change (((u ^ 4 - 2 * u ^ 3) * (r * g1) * (r * g1 + g1) -
          r * g1 * ((u ^ 4 - 2 * u ^ 3) * (r * g1) + (v ^ 4 - 2 * v ^ 3) * g1)) *
          (r * g1 + g1) -
        2 * (u ^ 2 * (r * g1) * (r * g1 + g1) -
          r * g1 * (u ^ 2 * (r * g1) - v ^ 2 * g1)) *
          (u ^ 2 * (r * g1) - v ^ 2 * g1)) = _
      dsimp only [cr, c1]
      ring
    have hden_eq : (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 3 = (r + 1) ^ 3 * g1 ^ 3 := by
      rw [hgt_eq, hg1t]; ring
    rw [(hasDerivAt_deriv_smoothTransition t).deriv, hnum_eq, hden_eq]
    have hsimp : r * (r * cr + c1) * g1 ^ 3 / ((r + 1) ^ 3 * g1 ^ 3) =
        r * (r * cr + c1) / (r + 1) ^ 3 := by
      field_simp [hg1_pos.ne']
    rw [hsimp, abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < (r + 1) ^ 3)]
    rw [div_le_iff₀ (by positivity)]
    have hu_nn : 0 ≤ u := by linarith
    have hv_nn : 0 ≤ v := hv_pos.le
    have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu_nn 3
    have hu4_nn : 0 ≤ u ^ 4 := pow_nonneg hu_nn 4
    have hv3_nn : 0 ≤ v ^ 3 := pow_nonneg hv_nn 3
    have hv4_nn : 0 ≤ v ^ 4 := pow_nonneg hv_nn 4
    have huv2_nn : 0 ≤ u ^ 2 * v ^ 2 := by positivity
    have hv2_le : v ^ 2 ≤ 4 := (pow_le_pow_left₀ hv_nn hv_le 2).trans_eq (by norm_num)
    have hv3_le : v ^ 3 ≤ 8 := (pow_le_pow_left₀ hv_nn hv_le 3).trans_eq (by norm_num)
    have hv4_le : v ^ 4 ≤ 16 := (pow_le_pow_left₀ hv_nn hv_le 4).trans_eq (by norm_num)
    have hu4_ge : 16 ≤ u ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le
      (pow_le_pow_left₀ (by norm_num) hu_ge 4)
    have hcr_np : cr ≤ 0 := by dsimp only [cr]; linarith
    have hc1_nn : 0 ≤ c1 := by
      have hu34 : 2 * u ^ 3 ≤ u ^ 4 := by
        have h : u ^ 4 - 2 * u ^ 3 = u ^ 3 * (u - 2) := by ring
        linarith [mul_nonneg hu3_nn (sub_nonneg.mpr hu_ge)]
      dsimp only [c1]; linarith
    set P := u ^ 4 + 2 * u ^ 3 + 2 * u ^ 2 * v ^ 2 + v ^ 4 + 2 * v ^ 3
    have hP_nn : 0 ≤ P := by dsimp only [P]; linarith
    have habs_rc : |r * cr + c1| ≤ P := by
      rw [abs_le]
      constructor
      · have h1 : -P ≤ cr := by dsimp only [P, cr]; linarith
        have h2 : cr ≤ r * cr := by
          have := mul_le_mul_of_nonpos_right hr_le hcr_np
          linarith
        linarith
      · have h1 : c1 ≤ P := by dsimp only [P, c1]; linarith
        have h2 : r * cr ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le hcr_np
        linarith
    have hP_le : P ≤ (w + 2) ^ 4 + 2 * (w + 2) ^ 3 + 8 * (w + 2) ^ 2 + 32 := by
      have hu_le : u ≤ w + 2 := by linarith
      have h1 : u ^ 4 ≤ (w + 2) ^ 4 := pow_le_pow_left₀ hu_nn hu_le 4
      have h2 : u ^ 3 ≤ (w + 2) ^ 3 := pow_le_pow_left₀ hu_nn hu_le 3
      have h3 : u ^ 2 ≤ (w + 2) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
      have h3v : u ^ 2 * v ^ 2 ≤ (w + 2) ^ 2 * 4 :=
        mul_le_mul h3 hv2_le (sq_nonneg v) (by positivity)
      dsimp only [P]; linarith
    have hinv : r⁻¹ = Real.exp w := by rw [← Real.exp_neg, neg_neg]
    have hsum : 4 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ (r + 1) ^ 3 / r := by
      have h1 : (r + 1) ^ 3 / r = r ^ 2 + 3 * r + 3 + r⁻¹ := by field_simp [hr_pos.ne']; ring
      rw [h1, hinv]
      have hrr : 0 ≤ r ^ 2 + 3 * r := by positivity
      linarith [taylor_exp_five hw_nn]
    have hmul : |r * cr + c1| ≤ 60 * ((r + 1) ^ 3 / r) := by
      linarith [habs_rc, hP_le, sos_second_deriv w, hsum]
    have hfin := mul_le_mul_of_nonneg_left hmul hr_pos.le
    calc r * |r * cr + c1|
        ≤ r * (60 * ((r + 1) ^ 3 / r)) := hfin
      _ = 60 * (r + 1) ^ 3 := by field_simp [hr_pos.ne']

/-- **Sharp elementary second-derivative bound** for `Real.smoothTransition`: `|ψ''(t)| ≤ 60`
(`2,366.8×` tighter than `352 * exp 6 ≈ 142,007`). -/
theorem abs_deriv_deriv_smoothTransition_le_sixty (t : ℝ) :
    |deriv (deriv Real.smoothTransition) t| ≤ 60 := by
  rcases le_total t (1 / 2) with h | h
  · exact abs_deriv_deriv_smoothTransition_le_sixty_of_le_half h
  · have hsym : deriv (deriv Real.smoothTransition) t =
        -deriv (deriv Real.smoothTransition) (1 - t) := by
      linarith [deriv_deriv_smoothTransition_symm t]
    rw [hsym, abs_neg]
    exact abs_deriv_deriv_smoothTransition_le_sixty_of_le_half (by linarith)

private theorem three_le_eight_exp_four : (3 : ℝ) ≤ 8 * Real.exp 4 := by
  have h : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  linarith

private theorem sixty_le_352_exp_six : (60 : ℝ) ≤ 352 * Real.exp 6 := by
  have h : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  linarith

/-- Tight closed-form bound for `‖fderiv ℝ (smoothRadialCutoff3DC R d) x‖`. -/
def tightElemShellM₁3D (R d : ℝ) : ℝ :=
  3 * (2 * (R + d) / radialDelta3D R d)

/-- Tight closed-form bound for `‖Δ (smoothRadialCutoff3DC R d) x‖`. -/
def tightElemShellM₂3D (R d : ℝ) : ℝ :=
  60 * (4 * (R + d) ^ 2 / radialDelta3D R d ^ 2) + 3 * (6 / radialDelta3D R d)

/-- Tight closed-form bound for `‖fderiv ℝ (elemShellCutoff2D ρ) x‖`. -/
def tightElemShellM₁2D (ρ : ℝ) : ℝ :=
  3 * (2 * (ρ + 1 / 2) / shellDelta2D ρ)

/-- Tight closed-form bound for `‖Δ (elemShellCutoff2D ρ) x‖`. -/
def tightElemShellM₂2D (ρ : ℝ) : ℝ :=
  60 * (4 * (ρ + 1 / 2) ^ 2 / shellDelta2D ρ ^ 2) + 3 * (4 / shellDelta2D ρ)

theorem tightElemShellM₁3D_nonneg {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    0 ≤ tightElemShellM₁3D R d := by
  have := radialDelta3D_pos hR hd
  unfold tightElemShellM₁3D; positivity

theorem tightElemShellM₂3D_nonneg {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    0 ≤ tightElemShellM₂3D R d := by
  have := radialDelta3D_pos hR hd
  unfold tightElemShellM₂3D; positivity

theorem tightElemShellM₁2D_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ tightElemShellM₁2D ρ := by
  have := shellDelta2D_pos hρ
  unfold tightElemShellM₁2D; positivity

theorem tightElemShellM₂2D_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ tightElemShellM₂2D ρ := by
  have := shellDelta2D_pos hρ
  unfold tightElemShellM₂2D; positivity

theorem tightElemShellM₁3D_le_elem {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    tightElemShellM₁3D R d ≤ elemShellM₁3D R d := by
  have := radialDelta3D_pos hR hd
  unfold tightElemShellM₁3D elemShellM₁3D
  exact mul_le_mul_of_nonneg_right three_le_eight_exp_four (by positivity)

theorem tightElemShellM₂3D_le_elem {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    tightElemShellM₂3D R d ≤ elemShellM₂3D R d := by
  have := radialDelta3D_pos hR hd
  unfold tightElemShellM₂3D elemShellM₂3D
  exact add_le_add
    (mul_le_mul_of_nonneg_right sixty_le_352_exp_six (by positivity))
    (mul_le_mul_of_nonneg_right three_le_eight_exp_four (by positivity))

theorem tightElemShellM₁2D_le_elem {ρ : ℝ} (hρ : 0 < ρ) :
    tightElemShellM₁2D ρ ≤ elemShellM₁2D ρ := by
  have := shellDelta2D_pos hρ
  unfold tightElemShellM₁2D elemShellM₁2D
  exact mul_le_mul_of_nonneg_right three_le_eight_exp_four (by positivity)

theorem tightElemShellM₂2D_le_elem {ρ : ℝ} (hρ : 0 < ρ) :
    tightElemShellM₂2D ρ ≤ elemShellM₂2D ρ := by
  have := shellDelta2D_pos hρ
  unfold tightElemShellM₂2D elemShellM₂2D
  exact add_le_add
    (mul_le_mul_of_nonneg_right sixty_le_352_exp_six (by positivity))
    (mul_le_mul_of_nonneg_right three_le_eight_exp_four (by positivity))

theorem norm_fderiv_smoothRadialCutoff3DC_le_tight {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (smoothRadialCutoff3DC R d) x‖ ≤ tightElemShellM₁3D R d := by
  have hδ := radialDelta3D_pos hR hd
  rw [fderiv_smoothRadialCutoff3DC_eq]
  have h1 : ‖Complex.ofRealCLM.comp (fderiv ℝ (smoothRadialCutoff3D R d) x)‖ ≤
      ‖fderiv ℝ (smoothRadialCutoff3D R d) x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact (fderiv ℝ (smoothRadialCutoff3D R d) x).le_opNorm v
  refine h1.trans ?_
  rw [(hasFDerivAt_smoothRadialCutoff3D R d x).fderiv, norm_smul, Real.norm_eq_abs]
  by_cases hx : R + d < ‖x‖
  · rw [deriv_smoothTransition_eq_zero_of_neg (radialPoly3D_neg hR hd hx), abs_zero, zero_mul]
    exact tightElemShellM₁3D_nonneg hR hd
  · push Not at hx
    have hψ := abs_deriv_smoothTransition_le_three (radialPoly3D R d x)
    have hu : ‖fderiv ℝ (radialPoly3D R d) x‖ ≤ 2 * (R + d) / radialDelta3D R d :=
      (norm_fderiv_radialPoly3D_le hR hd x).trans (by gcongr)
    unfold tightElemShellM₁3D
    exact mul_le_mul hψ hu (norm_nonneg _) (by positivity)

theorem norm_laplacian_smoothRadialCutoff3DC_le_tight {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Δ (smoothRadialCutoff3DC R d) x‖ ≤ tightElemShellM₂3D R d := by
  have hδ := radialDelta3D_pos hR hd
  rw [laplacian_smoothRadialCutoff3DC_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : R + d < ‖x‖
  · have hu := radialPoly3D_neg hR hd hx
    rw [deriv_smoothTransition_eq_zero_of_neg hu,
      deriv_deriv_smoothTransition_eq_zero_of_neg hu]
    simp only [zero_mul, sub_self, abs_zero]
    exact tightElemShellM₂3D_nonneg hR hd
  · push Not at hx
    have h1 := abs_deriv_smoothTransition_le_three (radialPoly3D R d x)
    have h2 := abs_deriv_deriv_smoothTransition_le_sixty (radialPoly3D R d x)
    have hnx : ‖x‖ ^ 2 ≤ (R + d) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hterm1 : |deriv (deriv Real.smoothTransition) (radialPoly3D R d x) *
        (4 * ‖x‖ ^ 2 / radialDelta3D R d ^ 2)| ≤
        60 * (4 * (R + d) ^ 2 / radialDelta3D R d ^ 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * ‖x‖ ^ 2 / radialDelta3D R d ^ 2 by positivity)]
      exact mul_le_mul h2 (by gcongr) (by positivity) (by positivity)
    have hterm2 : |deriv Real.smoothTransition (radialPoly3D R d x) * (6 / radialDelta3D R d)| ≤
        3 * (6 / radialDelta3D R d) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 6 / radialDelta3D R d by positivity)]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine (abs_sub _ _).trans ?_
    unfold tightElemShellM₂3D
    linarith

theorem shellM₁_le_tightElem {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    shellM₁ hR hd ≤ tightElemShellM₁3D (R + d) d :=
  ciSup_le fun x => by
    rw [shellCutoff_eq_smoothRadialCutoff3DC]
    exact norm_fderiv_smoothRadialCutoff3DC_le_tight (by linarith) hd x

theorem shellM₂_le_tightElem {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    shellM₂ hR hd ≤ tightElemShellM₂3D (R + d) d :=
  ciSup_le fun x => by
    rw [shellCutoff_eq_smoothRadialCutoff3DC]
    exact norm_laplacian_smoothRadialCutoff3DC_le_tight (by linarith) hd x

theorem norm_fderiv_elemShellCutoff2D_le_tight {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (elemShellCutoff2D ρ) x‖ ≤ tightElemShellM₁2D ρ := by
  have hδ := shellDelta2D_pos hρ
  rw [fderiv_elemShellCutoff2D_eq]
  have h1 : ‖Complex.ofRealCLM.comp (fderiv ℝ (elemShellCutoffReal2D ρ) x)‖ ≤
      ‖fderiv ℝ (elemShellCutoffReal2D ρ) x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact (fderiv ℝ (elemShellCutoffReal2D ρ) x).le_opNorm v
  refine h1.trans ?_
  rw [(hasFDerivAt_elemShellCutoffReal2D ρ x).fderiv, norm_smul, Real.norm_eq_abs]
  by_cases hx : ρ + 1 / 2 < ‖x‖
  · have hu : shellPoly2D ρ x < 0 := by
      rw [shellPoly2D_eq, div_neg_iff]
      exact Or.inr ⟨by nlinarith [norm_nonneg x], hδ⟩
    rw [deriv_smoothTransition_eq_zero_of_neg hu, abs_zero, zero_mul]
    exact tightElemShellM₁2D_nonneg hρ
  · push Not at hx
    have hψ := abs_deriv_smoothTransition_le_three (shellPoly2D ρ x)
    have hu : ‖fderiv ℝ (shellPoly2D ρ) x‖ ≤ 2 * (ρ + 1 / 2) / shellDelta2D ρ :=
      (norm_fderiv_shellPoly2D_le hρ x).trans (by gcongr)
    unfold tightElemShellM₁2D
    exact mul_le_mul hψ hu (norm_nonneg _) (by positivity)

theorem norm_laplacian_elemShellCutoff2D_le_tight {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Δ (elemShellCutoff2D ρ) x‖ ≤ tightElemShellM₂2D ρ := by
  have hδ := shellDelta2D_pos hρ
  rw [laplacian_elemShellCutoff2D_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : ρ + 1 / 2 < ‖x‖
  · have hu : shellPoly2D ρ x < 0 := by
      rw [shellPoly2D_eq, div_neg_iff]
      exact Or.inr ⟨by nlinarith [norm_nonneg x], hδ⟩
    rw [deriv_smoothTransition_eq_zero_of_neg hu,
      deriv_deriv_smoothTransition_eq_zero_of_neg hu]
    simp only [zero_mul, sub_self, abs_zero]
    exact tightElemShellM₂2D_nonneg hρ
  · push Not at hx
    have h1 := abs_deriv_smoothTransition_le_three (shellPoly2D ρ x)
    have h2 := abs_deriv_deriv_smoothTransition_le_sixty (shellPoly2D ρ x)
    have hnx : ‖x‖ ^ 2 ≤ (ρ + 1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hterm1 : |deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) *
        (4 * ‖x‖ ^ 2 / shellDelta2D ρ ^ 2)| ≤
        60 * (4 * (ρ + 1 / 2) ^ 2 / shellDelta2D ρ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * ‖x‖ ^ 2 / shellDelta2D ρ ^ 2 by positivity)]
      exact mul_le_mul h2 (by gcongr) (by positivity) (by positivity)
    have hterm2 : |deriv Real.smoothTransition (shellPoly2D ρ x) * (4 / shellDelta2D ρ)| ≤
        3 * (4 / shellDelta2D ρ) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 / shellDelta2D ρ by positivity)]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine (abs_sub _ _).trans ?_
    unfold tightElemShellM₂2D
    linarith

theorem shellM₁2D_le_tightElem {ρ : ℝ} (hρ : 0 < ρ) :
    shellM₁2D hρ ≤ tightElemShellM₁2D ρ :=
  ciSup_le (norm_fderiv_elemShellCutoff2D_le_tight hρ)

theorem shellM₂2D_le_tightElem {ρ : ℝ} (hρ : 0 < ρ) :
    shellM₂2D hρ ≤ tightElemShellM₂2D ρ :=
  ciSup_le (norm_laplacian_elemShellCutoff2D_le_tight hρ)

/-- Tight elementary upper bound for `shellP k hR`. -/
def tightElemShellP3D (k R : ℝ) : ℝ :=
  k ^ 2 * (6 * tightElemShellM₁3D (R + 1) 1 * elemIbD0 k +
    tightElemShellM₂3D (R + 1) 1 * elemIbW0 k)

/-- Tight elementary upper bound for `shellQ k hR M`. -/
def tightElemShellQ3D (k R M : ℝ) : ℝ :=
  k ^ 2 * massBound R M * (6 * tightElemShellM₁3D (R + 1) 1 * elemIbD1 k +
    tightElemShellM₂3D (R + 1) 1 * elemIbW1 k)

/-- Tight `cutK` using `tightElemShellQ3D`. -/
def tightElemCutK3D (k R M : ℝ) : ℝ :=
  k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * tightElemShellQ3D k R M))

/-- Tight `logK` using `tightElemCutK3D`. -/
def tightElemLogK3D (k R M : ℝ) : ℝ :=
  Real.log (1 + 4 * Real.pi * tightElemCutK3D k R M / k)

/-- Tight `ampH` using `tightElemLogK3D`. -/
def tightElemAmpH3D (k R M : ℝ) : ℝ :=
  (massBound R M * Real.exp (2 * k * R * Real.exp (2 * tightElemLogK3D k R M))) ^ (1 / 2 : ℝ)

/-- Tight `psiC` using `tightElemShellP3D` and `tightElemAmpH3D`. -/
def tightElemPsiC3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * tightElemShellP3D k R *
    tightElemAmpH3D k R M) + 1) ^ 2)

/-- Tight lower constant. -/
def tightElemLowerConst3D (k R M : ℝ) : ℝ :=
  min (1 / (4 * linA k R M + 1)) (tightElemPsiC3D k R M ^ 10 / (energyConst k R M + 1))

/-- **Tight elementary 3D passive resolvent bound.** -/
def tightElemResolventBound3D (k R M : ℝ) : ℝ := (tightElemLowerConst3D k R M)⁻¹

variable {k R M : ℝ}

theorem tightElemShellP3D_nonneg (hk : 0 ≤ k) (hR : 0 < R) : 0 ≤ tightElemShellP3D k R := by
  have := tightElemShellM₁3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have := tightElemShellM₂3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have := elemIbD0_nonneg hk; have := elemIbW0_nonneg hk
  unfold tightElemShellP3D; positivity

theorem tightElemShellQ3D_nonneg (hk : 0 ≤ k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 ≤ tightElemShellQ3D k R M := by
  have := tightElemShellM₁3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have := tightElemShellM₂3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have := elemIbD1_nonneg hk; have := elemIbW1_nonneg hk
  have := massBound_nonneg hR.le hM
  unfold tightElemShellQ3D; positivity

theorem shellP_le_tightElem (hk : 0 < k) (hR : 0 < R) :
    shellP k hR ≤ tightElemShellP3D k R := by
  unfold shellP tightElemShellP3D
  have h1 := tightElemShellM₁3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have h2 := tightElemShellM₂3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have hA := mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_tightElem hR one_pos)
    (by norm_num : (0 : ℝ) ≤ 6)) (ibD0_le_elem hk) (ibD0_nonneg hk.le) (by positivity)
  have hB := mul_le_mul (shellM₂_le_tightElem hR one_pos) (ibW0_le_elem hk) (ibW0_nonneg k) h2
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

theorem shellQ_le_tightElem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    shellQ k hR M ≤ tightElemShellQ3D k R M := by
  unfold shellQ tightElemShellQ3D
  have h1 := tightElemShellM₁3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have h2 := tightElemShellM₂3D_nonneg (by linarith : 0 ≤ R + 1) one_pos
  have hm := massBound_nonneg hR.le hM
  have hA := mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_tightElem hR one_pos)
    (by norm_num : (0 : ℝ) ≤ 6)) (ibD1_le_elem hk) (ibD1_nonneg hk.le) (by positivity)
  have hB := mul_le_mul (shellM₂_le_tightElem hR one_pos) (ibW1_le_elem hk) (ibW1_nonneg k) h2
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

theorem tightElemShellP3D_le_elem (hk : 0 ≤ k) (hR : 0 < R) :
    tightElemShellP3D k R ≤ elemShellP3D k R := by
  unfold tightElemShellP3D elemShellP3D
  have hD := elemIbD0_nonneg hk; have hW := elemIbW0_nonneg hk
  have h1 := tightElemShellM₁3D_le_elem (by linarith : 0 ≤ R + 1) one_pos
  have h2 := tightElemShellM₂3D_le_elem (by linarith : 0 ≤ R + 1) one_pos
  exact mul_le_mul_of_nonneg_left (add_le_add (by nlinarith) (by nlinarith)) (sq_nonneg k)

theorem tightElemShellQ3D_le_elem (hk : 0 ≤ k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemShellQ3D k R M ≤ elemShellQ3D k R M := by
  unfold tightElemShellQ3D elemShellQ3D
  have hD := elemIbD1_nonneg hk; have hW := elemIbW1_nonneg hk
  have hm := massBound_nonneg hR.le hM
  have h1 := tightElemShellM₁3D_le_elem (by linarith : 0 ≤ R + 1) one_pos
  have h2 := tightElemShellM₂3D_le_elem (by linarith : 0 ≤ R + 1) one_pos
  exact mul_le_mul_of_nonneg_left (add_le_add (by nlinarith) (by nlinarith)) (by positivity)

private theorem tightElemCutK_mono (_hk : 0 < k) (_hR : 0 < R) (hM : 0 ≤ M)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hqq : q₁ ≤ q₂) :
    k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₁)) ≤
      k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₂)) := by
  have hπ := Real.pi_pos
  have hZ := couplingZ_nonneg k R hM
  have hmul : couplingZ k R M * q₁ ≤ couplingZ k R M * q₂ :=
    mul_le_mul_of_nonneg_left hqq hZ
  have hpos1 : 0 < 1 + 2 * (couplingZ k R M * q₁) := by positivity
  have hle12 : 1 + 2 * (couplingZ k R M * q₁) ≤ 1 + 2 * (couplingZ k R M * q₂) := by linarith
  have hlog := Real.log_le_log hpos1 hle12
  have h2pi : 0 ≤ 2 / Real.pi := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog h2pi]

private theorem tightElemPsiC_anti (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    {p₁ p₂ q₁ q₂ : ℝ} (hp₁ : 0 ≤ p₁) (hpp : p₁ ≤ p₂) (hq₁ : 0 ≤ q₁) (hqq : q₁ ≤ q₂) :
    let K := fun q => k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q))
    let L := fun q => Real.log (1 + 4 * Real.pi * K q / k)
    let H := fun q => (massBound R M * Real.exp (2 * k * R * Real.exp (2 * L q))) ^ (1 / 2 : ℝ)
    k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * p₂ * H q₂) + 1) ^ 2) ≤
      k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * p₁ * H q₁) + 1) ^ 2) := by
  have hπ := Real.pi_pos
  have hZ := couplingZ_nonneg k R hM
  have hm := massBound_nonneg hR.le hM
  have hK1 : 0 ≤ k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₁)) := by
    have : 0 ≤ Real.log (1 + 2 * (couplingZ k R M * q₁)) := Real.log_nonneg (by nlinarith)
    positivity
  have hKK := tightElemCutK_mono hk hR hM hq₁ hqq
  have hLL : Real.log (1 + 4 * Real.pi *
        (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₁))) / k) ≤
      Real.log (1 + 4 * Real.pi *
        (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₂))) / k) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hHH : (massBound R M * Real.exp (2 * k * R * Real.exp (2 *
        Real.log (1 + 4 * Real.pi *
          (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₁))) / k)))) ^
          (1 / 2 : ℝ) ≤
      (massBound R M * Real.exp (2 * k * R * Real.exp (2 *
        Real.log (1 + 4 * Real.pi *
          (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₂))) / k)))) ^
          (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))) hm)
      (by norm_num)
  set H1 := (massBound R M * Real.exp (2 * k * R * Real.exp (2 *
      Real.log (1 + 4 * Real.pi *
        (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₁))) / k)))) ^
        (1 / 2 : ℝ)
  set H2 := (massBound R M * Real.exp (2 * k * R * Real.exp (2 *
      Real.log (1 + 4 * Real.pi *
        (k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * q₂))) / k)))) ^
        (1 / 2 : ℝ)
  have hH1_nn : 0 ≤ H1 := Real.rpow_nonneg (by positivity) _
  have hprod : couplingZ k R M * p₁ * H1 ≤ couplingZ k R M * p₂ * H2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpp hZ) hHH hH1_nn (mul_nonneg hZ (by linarith))
  have hX : 0 ≤ couplingZ k R M * p₁ * H1 := by positivity
  change k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * p₂ * H2) + 1) ^ 2) ≤
    k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * p₁ * H1) + 1) ^ 2)
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by positivity)

theorem tightElemLowerConst3D_pos (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < tightElemLowerConst3D k R M := by
  have hπ := Real.pi_pos
  have := one_le_linA (k := k) (R := R) hM
  have := couplingZ_nonneg k R hM
  have := tightElemShellP3D_nonneg hk.le hR
  have := massBound_nonneg hR.le hM
  have := energyConst_nonneg hk.le hR.le hM
  have hH : 0 ≤ tightElemAmpH3D k R M := Real.rpow_nonneg (by positivity) _
  have hψ : 0 < tightElemPsiC3D k R M := by
    have : 0 ≤ couplingZ k R M * tightElemShellP3D k R * tightElemAmpH3D k R M := by positivity
    unfold tightElemPsiC3D; positivity
  unfold tightElemLowerConst3D
  exact lt_min (by positivity) (by positivity)

theorem tightElemResolventBound3D_pos (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < tightElemResolventBound3D k R M :=
  inv_pos.mpr (tightElemLowerConst3D_pos hk hR hM)

/-- **`Λ ≤ Λ_tight ≤ Λ_elem`**: the tight resolvent bound strictly sandwiches between the
exact explicit bound and the earlier `elemResolventBound3D`. -/
theorem explicitResolventBound_le_tightElem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    explicitResolventBound k hR M ≤ tightElemResolventBound3D k R M := by
  refine inv_anti₀ (tightElemLowerConst3D_pos hk hR hM) ?_
  have hγ := energyConst_nonneg hk.le hR.le hM
  have hψ := tightElemPsiC_anti hk hR hM (shellP_nonneg hk.le hR) (shellP_le_tightElem hk hR)
    (shellQ_nonneg hk.le hR hM) (shellQ_le_tightElem hk hR hM)
  have hψ0 : 0 < tightElemPsiC3D k R M := by
    have hπ := Real.pi_pos; have := couplingZ_nonneg k R hM
    have := tightElemShellP3D_nonneg hk.le hR; have := massBound_nonneg hR.le hM
    have hH : 0 ≤ tightElemAmpH3D k R M := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ couplingZ k R M * tightElemShellP3D k R * tightElemAmpH3D k R M := by positivity
    unfold tightElemPsiC3D; positivity
  unfold tightElemLowerConst3D lowerConst
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hψ0.le hψ 10) (by positivity))

theorem tightElemResolventBound3D_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tightElemResolventBound3D k R M ≤ elemResolventBound3D k R M := by
  refine inv_anti₀ (elemLowerConst3D_pos hk hR hM) ?_
  have hγ := energyConst_nonneg hk.le hR.le hM
  have hψ := tightElemPsiC_anti hk hR hM
    (tightElemShellP3D_nonneg hk.le hR) (tightElemShellP3D_le_elem hk.le hR)
    (tightElemShellQ3D_nonneg hk.le hR hM) (tightElemShellQ3D_le_elem hk.le hR hM)
  have hψ0 := elemPsiC3D_pos hk hR hM
  unfold elemLowerConst3D tightElemLowerConst3D
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hψ0.le hψ 10) (by positivity))

theorem norm_lsResolvent_le_tightElem_3D {X : Set R3} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) :
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      tightElemResolventBound3D k R M :=
  (norm_lsResolvent_le_explicit hX hR hXsub hk hM η hp hηM).trans
    (explicitResolventBound_le_tightElem hk hR hM)

end TightShell

/-! ### Section 2: Exact ball potential `R² / 2` & tighter `L^∞` contrast Lipschitz bound -/

section TightGreen

/-- **Exact layer-cake identity for `‖z‖⁻¹` on `B(0, R) ⊂ ℝ³`:**
`∫⁻ z in ball 0 R, ‖z‖⁻¹ = 2π R²`. -/
theorem lintegral_inv_norm_ball_R3 {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : R3) R, ENNReal.ofReal (‖z‖⁻¹) =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  set μB : Measure R3 := (volume : Measure R3).restrict (Metric.ball (0 : R3) R)
  set f : R3 → ℝ := fun z => ‖z‖⁻¹
  have hf_nn : 0 ≤ᵐ[μB] f := Eventually.of_forall fun z => by dsimp only [f]; positivity
  have hf_mble : AEMeasurable f μB := continuous_norm.measurable.inv.aemeasurable
  rw [lintegral_eq_lintegral_meas_lt μB hf_nn hf_mble]
  have hlevel : ∀ t : ℝ, 0 < t →
      μB {z : R3 | t < f z} = ENNReal.ofReal (4 * Real.pi / 3 * (min R t⁻¹) ^ 3) := by
    intro t ht
    have hset : {z : R3 | t < f z} ∩ Metric.ball (0 : R3) R =
        Metric.ball (0 : R3) (min R t⁻¹) \ {(0 : R3)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        Set.mem_sdiff, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨hzf, hzR⟩
        have hz0 : z ≠ 0 := by rintro rfl; simp at hzf; linarith
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hzr : ‖z‖ < t⁻¹ := (lt_inv_comm₀ ht hnz).mp hzf
        exact ⟨lt_min hzR hzr, hz0⟩
      · rintro ⟨hz, hz0⟩
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        exact ⟨(lt_inv_comm₀ ht hnz).mpr (hz.trans_le (min_le_right _ _)),
          hz.trans_le (min_le_left _ _)⟩
    rw [Measure.restrict_apply' measurableSet_ball, hset,
      measure_sdiff_null (measure_singleton (0 : R3)),
      volume_ball_R3 0 (le_min hR.le (inv_nonneg.mpr ht.le))]
  have hsplit : (∫⁻ t in Ioi (0 : ℝ), μB {z : R3 | t < f z}) =
      (∫⁻ t in Ioc (0 : ℝ) R⁻¹, ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3)) +
      (∫⁻ t in Ioi R⁻¹, ENNReal.ofReal (4 * Real.pi / 3 * (t ^ 3)⁻¹)) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 R⁻¹ ∪ Ioi R⁻¹ := (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
    rw [hunion, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hlevel t ht.1, min_eq_left (by rw [le_inv_comm₀ hR ht.1]; exact ht.2)]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := lt_trans (inv_pos.mpr hR) ht
      rw [hlevel t ht0, min_eq_right (by rw [inv_le_comm₀ ht0 hR]; exact ht.le), inv_pow]
  rw [hsplit]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) R⁻¹, ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) =
      ENNReal.ofReal (4 * Real.pi / 3 * R ^ 2) := by
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hR.ne']
  have h2 : ∫⁻ t in Ioi R⁻¹, ENNReal.ofReal (4 * Real.pi / 3 * (t ^ 3)⁻¹) =
      ENNReal.ofReal (2 * Real.pi / 3 * R ^ 2) := by
    set g : ℝ → ℝ := fun t => -(2 * Real.pi / 3) * (t ^ 2)⁻¹
    have hderiv : ∀ t ∈ Ioi R⁻¹,
        HasDerivAt g (4 * Real.pi / 3 * (t ^ 3)⁻¹) t := fun t ht => by
      have ht0 : t ≠ 0 := (lt_trans (inv_pos.mpr hR) ht).ne'
      have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := by
        have h := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht0))
        convert h using 1; field_simp [ht0]; ring
      convert hp.const_mul (-(2 * Real.pi / 3)) using 1; ring
    have htend : Tendsto g atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa only [g, mul_zero] using hsq.const_mul (-(2 * Real.pi / 3))
    have hnn : ∀ t ∈ Ioi R⁻¹, 0 ≤ 4 * Real.pi / 3 * (t ^ 3)⁻¹ := fun t ht => by
      have := lt_trans (inv_pos.mpr hR) ht; positivity
    have hcont : ContinuousWithinAt g (Ici R⁻¹) R⁻¹ :=
      (continuousAt_const.mul
        ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (inv_pos.mpr hR).ne'))).continuousWithinAt
    have hI := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
    have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)), hI]
    congr 1; simp only [g, inv_pow, inv_inv]; ring
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Spherical rearrangement for `‖x - y‖⁻¹` on `B(0, R) ⊂ ℝ³`:**
for every `x : ℝ³`, `∫⁻ y in ball 0 R, ‖x - y‖⁻¹ ≤ 2π R²`. -/
theorem lintegral_inv_norm_sub_ball_le {R : ℝ} (hR : 0 < R) (x : R3) :
    ∫⁻ y in Metric.ball (0 : R3) R, ENNReal.ofReal (‖x - y‖⁻¹) ≤
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  set μB : Measure R3 := (volume : Measure R3).restrict (Metric.ball (0 : R3) R)
  set f : R3 → ℝ := fun y => ‖x - y‖⁻¹
  set f0 : R3 → ℝ := fun y => ‖y‖⁻¹
  have hf_nn : 0 ≤ᵐ[μB] f := Eventually.of_forall fun y => by dsimp only [f]; positivity
  have hf0_nn : 0 ≤ᵐ[μB] f0 := Eventually.of_forall fun y => by dsimp only [f0]; positivity
  have hf_m : AEMeasurable f μB :=
    (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv.aemeasurable
  have hf0_m : AEMeasurable f0 μB := continuous_norm.measurable.inv.aemeasurable
  rw [lintegral_eq_lintegral_meas_lt μB hf_nn hf_m, ← lintegral_inv_norm_ball_R3 hR,
    lintegral_eq_lintegral_meas_lt μB hf0_nn hf0_m]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall ?_))
  intro t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hsub : {y : R3 | t < f y} ∩ Metric.ball (0 : R3) R ⊆
      Metric.ball x t⁻¹ ∩ Metric.ball (0 : R3) R := by
    rintro y ⟨hyf, hyR⟩
    have hxy : 0 < ‖x - y‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      change t < ‖x - y‖⁻¹ at hyf
      rw [← h0, inv_zero] at hyf
      linarith
    refine ⟨?_, hyR⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact (lt_inv_comm₀ ht0 hxy).mp hyf
  have hle_min : μB {y : R3 | t < f y} ≤
      min (volume (Metric.ball x t⁻¹)) (volume (Metric.ball (0 : R3) R)) := by
    rw [Measure.restrict_apply' measurableSet_ball]
    exact le_min ((measure_mono hsub).trans (measure_mono inter_subset_left))
      ((measure_mono hsub).trans (measure_mono inter_subset_right))
  have htrans : volume (Metric.ball x t⁻¹) = volume (Metric.ball (0 : R3) t⁻¹) := by
    rw [volume_ball_R3 x (inv_nonneg.mpr ht0.le), volume_ball_R3 0 (inv_nonneg.mpr ht0.le)]
  rw [htrans] at hle_min
  have hzero_eq : μB {y : R3 | t < f0 y} =
      min (volume (Metric.ball (0 : R3) t⁻¹)) (volume (Metric.ball (0 : R3) R)) := by
    have hset : {y : R3 | t < f0 y} ∩ Metric.ball (0 : R3) R =
        Metric.ball (0 : R3) (min R t⁻¹) \ {(0 : R3)} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        Set.mem_sdiff, Set.mem_singleton_iff, f0]
      constructor
      · rintro ⟨hyf, hyR⟩
        have hy0 : y ≠ 0 := by rintro rfl; simp at hyf; linarith
        exact ⟨lt_min hyR ((lt_inv_comm₀ ht0 (norm_pos_iff.mpr hy0)).mp hyf), hy0⟩
      · rintro ⟨hy, hy0⟩
        exact ⟨(lt_inv_comm₀ ht0 (norm_pos_iff.mpr hy0)).mpr
          (hy.trans_le (min_le_right _ _)), hy.trans_le (min_le_left _ _)⟩
    rw [Measure.restrict_apply' measurableSet_ball, hset,
      measure_sdiff_null (measure_singleton (0 : R3))]
    rcases le_total R t⁻¹ with h | h
    · rw [min_eq_left h, min_eq_right (measure_mono (ball_subset_ball h))]
    · rw [min_eq_right h, min_eq_left (measure_mono (ball_subset_ball h))]
  rw [hzero_eq]
  exact hle_min

/-- **Exact ball bound for the 3D Helmholtz Green kernel:**
`∫⁻ y in ball 0 R, ‖G_k(0 - y)‖ₑ = R² / 2`. -/
theorem lintegral_eNorm_helmholtzGreen3D_ball (k : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Metric.ball (0 : R3) R, ‖helmholtzGreen3D k (0 - y)‖ₑ =
      ENNReal.ofReal (R ^ 2 / 2) := by
  have hπ := Real.pi_pos
  have heq : (fun y : R3 => ‖helmholtzGreen3D k (0 - y)‖ₑ) =
      fun y : R3 => ENNReal.ofReal ((4 * Real.pi)⁻¹) * ENNReal.ofReal (‖y‖⁻¹) := by
    ext y
    rw [← ofReal_norm, norm_helmholtzGreen3D, zero_sub, norm_neg,
      ← ENNReal.ofReal_mul (by positivity), mul_inv]
  have hf : Measurable (fun y : R3 => ENNReal.ofReal (‖y‖⁻¹)) :=
    continuous_norm.measurable.inv.ennreal_ofReal
  rw [heq, lintegral_const_mul _ hf, lintegral_inv_norm_ball_R3 hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [hπ.ne']; ring

/-- **Spherical-rearrangement bound for `‖G_k(x - y)‖` on any `X ⊆ closedBall 0 R`:**
`∫⁻ y in X, ‖G_k(x - y)‖ₑ ≤ R² / 2` for every `x : ℝ³`. -/
theorem lintegral_eNorm_helmholtzGreen3D_sub_le_tight (k : ℝ) {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (x : R3) :
    ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ≤ ENNReal.ofReal (R ^ 2 / 2) := by
  have hπ := Real.pi_pos
  have hnull : volume (closedBall (0 : R3) R \ ball (0 : R3) R) = 0 := by
    refine measure_mono_null (t := sphere (0 : R3) R) ?_ (Measure.addHaar_sphere volume 0 R)
    intro y hy
    have h1 : dist y 0 ≤ R := mem_closedBall.mp hy.1
    have h2 : ¬ dist y 0 < R := fun hlt => hy.2 (mem_ball.mpr hlt)
    exact mem_sphere.mpr (le_antisymm h1 (not_lt.mp h2))
  have hle_cball : ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ≤
      ∫⁻ y in closedBall (0 : R3) R, ‖helmholtzGreen3D k (x - y)‖ₑ :=
    lintegral_mono_set hXsub
  have hsame : ∫⁻ y in closedBall (0 : R3) R, ‖helmholtzGreen3D k (x - y)‖ₑ =
      ∫⁻ y in ball (0 : R3) R, ‖helmholtzGreen3D k (x - y)‖ₑ := by
    rw [Measure.restrict_congr_set (by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hnull, ?_⟩
      have hempty : ball (0 : R3) R \ closedBall (0 : R3) R = ∅ :=
        Set.sdiff_eq_empty.mpr ball_subset_closedBall
      rw [hempty, measure_empty])]
  refine (hle_cball.trans_eq hsame).trans ?_
  have heq : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) =
      fun y : R3 => ENNReal.ofReal ((4 * Real.pi)⁻¹) * ENNReal.ofReal (‖x - y‖⁻¹) := by
    ext y
    rw [← ofReal_norm, norm_helmholtzGreen3D,
      ← ENNReal.ofReal_mul (by positivity), mul_inv]
  have hf : Measurable (fun y : R3 => ENNReal.ofReal (‖x - y‖⁻¹)) :=
    (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv.ennreal_ofReal
  rw [heq, lintegral_const_mul _ hf]
  calc ENNReal.ofReal ((4 * Real.pi)⁻¹) *
        ∫⁻ y in ball (0 : R3) R, ENNReal.ofReal (‖x - y‖⁻¹)
      ≤ ENNReal.ofReal ((4 * Real.pi)⁻¹) * ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
        have := lintegral_inv_norm_sub_ball_le hR x; gcongr
    _ = ENNReal.ofReal (R ^ 2 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hπ.ne']; ring

/-- **Tight `L^∞` contrast Lipschitz constant** `k² R² / 2` (`1.633×` tighter than
`elemContrastLip3D k R = k² R² √(2 / 3)`). -/
def tightElemContrastLip3D (k R : ℝ) : ℝ := k ^ 2 * R ^ 2 / 2

theorem tightElemContrastLip3D_nonneg (k R : ℝ) : 0 ≤ tightElemContrastLip3D k R := by
  unfold tightElemContrastLip3D; positivity

theorem tightElemContrastLip3D_le_elem (k R : ℝ) :
    tightElemContrastLip3D k R ≤ elemContrastLip3D k R := by
  unfold tightElemContrastLip3D elemContrastLip3D
  have h : (1 / 2 : ℝ) ≤ Real.sqrt (2 / 3) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq : 0 ≤ k ^ 2 * R ^ 2 := by positivity
  nlinarith

/-- **Tight `L^∞ → L^∞` operator norm of `V_k η`:**
`‖V_k η‖ ≤ (k² R² / 2) * ‖η‖_∞` (no passivity or sign restriction). -/
theorem norm_helmholtzVolumeBilin_lInf_le_tight (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      tightElemContrastLip3D k R * ‖η‖ := by
  rw [helmholtzVolumeBilin_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := tightElemContrastLip3D_nonneg k R; positivity) fun u => ?_
  have hmeas := aestronglyMeasurable_helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u
  have hae_eq : (helmholtzVolumeOp k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X]
      helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u :=
    helmholtzVolumeOp_coeFn k hX hR hXsub _ u
  have hη_ae0 : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖η y‖ₑ ≤ ENNReal.ofReal ‖η‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)] with y hy
    have heq : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
        ENNReal.ofReal ‖η‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    exact hy.trans_eq heq
  have hη_ae : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y‖ₑ ≤
        ENNReal.ofReal ‖η‖ := by
    have hcoe : ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3)
        =ᵐ[(volume : Measure R3).restrict X] (η : R3 → ℂ) := by
      rw [lInfToSupportedL2_coe]
      filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub η),
        ae_restrict_mem hX] with y hy hyX
      rw [hy]
      exact Set.indicator_of_mem hyX _
    filter_upwards [hcoe, hη_ae0] with y hy hle
    rw [hy]; exact hle
  have hu_ae : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖u y‖ₑ ≤ ENNReal.ofReal ‖u‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (u : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)] with y hy
    have heq : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) =
        ENNReal.ofReal ‖u‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
    exact hy.trans_eq heq
  have hpt : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤
        tightElemContrastLip3D k R * ‖η‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x _
    unfold helmholtzVolumeRaw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
    have hGm : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
      (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
    have hprod_m : AEStronglyMeasurable
        (fun y : R3 => helmholtzGreen3D k (x - y) *
          (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y))
        ((volume : Measure R3).restrict X) :=
      hGm.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) :
          L2R 3)).restrict.mul (Lp.aestronglyMeasurable u))
    have hI : ∫⁻ y in X,
          ‖helmholtzGreen3D k (x - y) *
            (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y)‖ₑ ≤
        ENNReal.ofReal (R ^ 2 / 2 * ‖η‖ * ‖u‖) := by
      have hae_bd : ∀ᵐ y ∂((volume : Measure R3).restrict X),
          ‖helmholtzGreen3D k (x - y) *
            (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y)‖ₑ ≤
          ‖helmholtzGreen3D k (x - y)‖ₑ * ENNReal.ofReal (‖η‖ * ‖u‖) := by
        filter_upwards [hη_ae, hu_ae] with y hηy huy
        rw [eNorm_mul, eNorm_mul, ENNReal.ofReal_mul (norm_nonneg η)]
        gcongr
      calc ∫⁻ y in X, _
          ≤ ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ * ENNReal.ofReal (‖η‖ * ‖u‖) :=
            lintegral_mono_ae hae_bd
        _ = (∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ) * ENNReal.ofReal (‖η‖ * ‖u‖) :=
            lintegral_mul_const _ hGm.eNorm
        _ ≤ ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (‖η‖ * ‖u‖) := by
            have := lintegral_eNorm_helmholtzGreen3D_sub_le_tight k hR hXsub x
            gcongr
        _ = ENNReal.ofReal (R ^ 2 / 2 * ‖η‖ * ‖u‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hbd : ‖∫ y in X, helmholtzGreen3D k (x - y) *
          (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y)‖ ≤
        R ^ 2 / 2 * ‖η‖ * ‖u‖ :=
      (norm_integral_le_integral_norm _).trans <| by
        rw [integral_norm_eq_lintegral_eNorm hprod_m]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hI).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    calc k ^ 2 * ‖∫ y in X, _‖
        ≤ k ^ 2 * (R ^ 2 / 2 * ‖η‖ * ‖u‖) := mul_le_mul_of_nonneg_left hbd (sq_nonneg k)
      _ = tightElemContrastLip3D k R * ‖η‖ * ‖u‖ := by unfold tightElemContrastLip3D; ring
  have hnorm_eq : ‖helmholtzVolumeOp k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ =
      (eLpNormEssSup (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u)
        ((volume : Measure R3).restrict X)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae_eq, eLpNorm_exponent_top hmeas]
  rw [hnorm_eq]
  have hle := eLpNormEssSup_le_of_ae_bound hpt
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by have := tightElemContrastLip3D_nonneg k R; positivity))

/-- **Tight Neumann resolvent bound** using `tightElemContrastLip3D k R = k² R² / 2`. -/
theorem isUnit_and_norm_lsResolvent_le_tight_neumann {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {q : ℝ}
    (hq1 : q < 1) (hηq : tightElemContrastLip3D k R * ‖η‖ ≤ q) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ (1 - q)⁻¹ :=
  isUnit_and_norm_lsResolvent_le_neumann hX hR hXsub η hq1
    ((norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub η).trans hηq)

/-- Tight active radius around any passive background `η₀` (`‖η₀‖ ≤ M`). -/
def tightElemActivePassiveRadius3D (k R M : ℝ) : ℝ :=
  (2 * tightElemContrastLip3D k R * tightElemResolventBound3D k R M + 1)⁻¹

/-- Tight active radius around any strictly damped background `η₀` (`γ ≤ Im η₀`). -/
def tightElemActiveDampedRadius3D (k R M γ : ℝ) : ℝ :=
  (2 * tightElemContrastLip3D k R * dampedResolventBound k R M γ + 1)⁻¹

private theorem isUnit_sub_two_le_of_half {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {V₀ V : E →L[ℂ] E} {Λ₀ : ℝ}
    (hu₀ : IsUnit (1 - V₀)) (hres₀ : ‖Ring.inverse (1 - V₀)‖ ≤ Λ₀)
    (hsmall : Λ₀ * ‖V - V₀‖ ≤ 1 / 2) :
    IsUnit (1 - V) ∧ ‖Ring.inverse (1 - V)‖ ≤ 2 * Λ₀ := by
  have hmul : ‖Ring.inverse (1 - V₀)‖ * ‖V - V₀‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hres₀ (norm_nonneg _)).trans hsmall
  have hAB : 1 - (1 - V) * Ring.inverse (1 - V₀) = (V - V₀) * Ring.inverse (1 - V₀) := by
    have h1 : 1 - V = (1 - V₀) - (V - V₀) := by abel
    rw [h1, sub_mul, Ring.mul_inverse_cancel (1 - V₀) hu₀]; abel
  have hBA : 1 - Ring.inverse (1 - V₀) * (1 - V) = Ring.inverse (1 - V₀) * (V - V₀) := by
    have h1 : 1 - V = (1 - V₀) - (V - V₀) := by abel
    rw [h1, mul_sub, Ring.inverse_mul_cancel (1 - V₀) hu₀]; abel
  have hRbd : ‖1 - (1 - V) * Ring.inverse (1 - V₀)‖ ≤ 1 / 2 := by
    rw [hAB]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [mul_comm]; exact hmul)
  have hLbd : ‖1 - Ring.inverse (1 - V₀) * (1 - V)‖ ≤ 1 / 2 := by
    rw [hBA]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hmul
  obtain ⟨hu, hbd⟩ := isUnit_and_norm_inverse_of_approxInv (q := 1 / 2) (by norm_num) hRbd hLbd
  have h2 : ‖Ring.inverse (1 - V₀)‖ / (1 - (1 / 2 : ℝ)) ≤ 2 * Λ₀ := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]; linarith
  exact ⟨hu, hbd.trans h2⟩

theorem isUnit_and_norm_lsResolvent_le_tight_nearPassive {k : ℝ} {X : Set R3} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M : ℝ} (hM : 0 ≤ M) (η₀ η : LInfR3 X)
    (hp₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M)
    (hη : ‖η - η₀‖ ≤ tightElemActivePassiveRadius3D k R M) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * tightElemResolventBound3D k R M := by
  have hu₀ := isUnit_of_passive hk hX hR hXsub η₀ hp₀
  have hΛ₀ := norm_lsResolvent_le_tightElem_3D hk hX hR hXsub hM η₀ hp₀ hη₀M
  have hV : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
      helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
      tightElemContrastLip3D k R * ‖η - η₀‖ := by
    rw [← map_sub, ← map_sub]
    exact norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub (η - η₀)
  have hΛt := tightElemResolventBound3D_pos hk hR hM
  have hc := tightElemContrastLip3D_nonneg k R
  have hden : 0 < 2 * tightElemContrastLip3D k R * tightElemResolventBound3D k R M + 1 := by
    positivity
  have hsmall : tightElemResolventBound3D k R M *
      (tightElemContrastLip3D k R * ‖η - η₀‖) ≤ 1 / 2 := by
    have hη0 : 0 ≤ ‖η - η₀‖ := norm_nonneg _
    have hm := mul_le_mul_of_nonneg_right hη hden.le
    rw [tightElemActivePassiveRadius3D, inv_mul_cancel₀ hden.ne'] at hm
    have hexp : ‖η - η₀‖ * (2 * tightElemContrastLip3D k R * tightElemResolventBound3D k R M + 1) =
        2 * (tightElemResolventBound3D k R M * (tightElemContrastLip3D k R * ‖η - η₀‖)) +
          ‖η - η₀‖ := by ring
    linarith
  have hsmall_V : tightElemResolventBound3D k R M *
      ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
        helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hV hΛt.le).trans hsmall
  exact isUnit_sub_two_le_of_half hu₀ hΛ₀ hsmall_V

theorem isUnit_and_norm_lsResolvent_le_tight_nearDamped {k : ℝ} {X : Set R3} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) (η₀ η : LInfR3 X)
    (hd₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M)
    (hη : ‖η - η₀‖ ≤ tightElemActiveDampedRadius3D k R M γ) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * dampedResolventBound k R M γ := by
  obtain ⟨hu₀, hΛ₀⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₀ hη₀M hd₀
  have hV : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
      helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
      tightElemContrastLip3D k R * ‖η - η₀‖ := by
    rw [← map_sub, ← map_sub]
    exact norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub (η - η₀)
  have hΛt : 0 ≤ dampedResolventBound k R M γ :=
    by linarith [two_le_dampedResolventBound k hR.le hM hγ.le]
  have hc := tightElemContrastLip3D_nonneg k R
  have hden : 0 < 2 * tightElemContrastLip3D k R * dampedResolventBound k R M γ + 1 := by
    positivity
  have hsmall : dampedResolventBound k R M γ *
      (tightElemContrastLip3D k R * ‖η - η₀‖) ≤ 1 / 2 := by
    have hη0 : 0 ≤ ‖η - η₀‖ := norm_nonneg _
    have hm := mul_le_mul_of_nonneg_right hη hden.le
    rw [tightElemActiveDampedRadius3D, inv_mul_cancel₀ hden.ne'] at hm
    have hexp : ‖η - η₀‖ * (2 * tightElemContrastLip3D k R * dampedResolventBound k R M γ + 1) =
        2 * (dampedResolventBound k R M γ * (tightElemContrastLip3D k R * ‖η - η₀‖)) +
          ‖η - η₀‖ := by ring
    linarith
  have hsmall_V : dampedResolventBound k R M γ *
      ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
        helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hV hΛt).trans hsmall
  exact isUnit_sub_two_le_of_half hu₀ hΛ₀ hsmall_V

end TightGreen

/-! ### Section 3: Tight Born remainder & Pythagorean high-frequency Sobolev stability -/

section TightBorn

/-- Monotonicity of `t ↦ (2 - t) / (1 - t)²` on `[0, 1)`. -/
theorem two_sub_div_one_sub_sq_mono {t q : ℝ} (_ht0 : 0 ≤ t) (htq : t ≤ q) (hq1 : q < 1) :
    (2 - t) / (1 - t) ^ 2 ≤ (2 - q) / (1 - q) ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  have h1q : 0 < 1 - q := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos h1t) (sq_pos_of_pos h1q)]
  have h : (2 - t) * (1 - q) ^ 2 - (2 - q) * (1 - t) ^ 2 =
      (t - q) * ((1 - t) * (1 - q) + (1 - t) + (1 - q)) := by ring
  have hfac : 0 ≤ (q - t) * ((1 - t) * (1 - q) + (1 - t) + (1 - q)) :=
    mul_nonneg (sub_nonneg.mpr htq) (by positivity)
  linarith

/-- **Tight multiple-scattering Lipschitz bound** retaining `(2 - q) / (1 - q)²` instead of `8`. -/
theorem norm_farField_sub_born_sub_le_tight (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (ω θ : R3) {r q : ℝ} (hr : 0 ≤ r) (hq1 : q < 1) (hgr : greenBound k R * r ≤ q)
    {η₁ η₂ : SupportedL2 X hX} (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r) :
    ‖(farField k hX hXfin hR hXsub η₁ ω θ - bornFarField k η₁ ω θ) -
        (farField k hX hXfin hR hXsub η₂ ω θ - bornFarField k η₂ ω θ)‖ ≤
      ((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r * ‖η₁ - η₂‖ := by
  set S := farFieldSystem k hX hXfin hR hXsub ω θ
  have hG : ‖S.G‖ ≤ greenBound k R := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM : ‖S.M‖ ≤ measBound k X := norm_farFieldBilin_le k hXfin ω
  have hu : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have htq : ‖S.G‖ * r ≤ q := (mul_le_mul_of_nonneg_right hG hr).trans hgr
  have hgr' : ‖S.G‖ * r < 1 := lt_of_le_of_lt htq hq1
  have h1 : ‖S.G‖ * ‖η₁‖ < 1 := lt_of_le_of_lt (by gcongr) hgr'
  have h2 : ‖S.G‖ * ‖η₂‖ < 1 := lt_of_le_of_lt (by gcongr) hgr'
  have hsplit : (farField k hX hXfin hR hXsub η₁ ω θ - bornFarField k η₁ ω θ) -
      (farField k hX hXfin hR hXsub η₂ ω θ - bornFarField k η₂ ω θ) =
      S.nonlinearPart η₁ - S.nonlinearPart η₂ := by
    simp only [farField, ← farFieldSystem_firstBorn k hXfin hR hXsub ω θ]
    rw [S.forwardMap_eq_firstBorn_add_nonlinearPart h1,
      S.forwardMap_eq_firstBorn_add_nonlinearPart h2]
    ring
  rw [hsplit]
  have hL := S.norm_nonlinearPart_sub_le hr hgr' h₁ h₂
  have hfac := two_sub_div_one_sub_sq_mono (by positivity) htq hq1
  have hqfac_nn : 0 ≤ (2 - q) / (1 - q) ^ 2 := by
    have : 0 ≤ 2 - q := by linarith
    positivity
  calc ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖
      ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := hL
    _ = ((2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2) * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * r * ‖η₁ - η₂‖ := by
        ring
    _ ≤ ((2 - q) / (1 - q) ^ 2) * measBound k X * 1 * greenBound k R * r * ‖η₁ - η₂‖ := by
        have hM0 := measBound_nonneg k X
        have hG0 := greenBound_nonneg k R
        have h1m : ((2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2) * ‖S.M‖ ≤
            ((2 - q) / (1 - q) ^ 2) * measBound k X :=
          mul_le_mul hfac hM (norm_nonneg S.M) hqfac_nn
        have h2m := mul_le_mul h1m hu (norm_nonneg S.u₀) (by positivity)
        have h3m := mul_le_mul h2m hG (norm_nonneg S.G) (by positivity)
        have h4m := mul_le_mul_of_nonneg_right h3m hr
        exact mul_le_mul_of_nonneg_right h4m (norm_nonneg (η₁ - η₂))
    _ = ((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r * ‖η₁ - η₂‖ := by ring

/-- Parameterized tight Born stability radius with contraction cap `q ∈ (0, 1)` and multiple
scattering share `θ ∈ (0, 1)`. -/
def tightElemBornRadius3D (k R q θ : ℝ) : ℝ :=
  min (q / greenBound k R)
    (3 * Real.pi * θ * (1 - q) ^ 2 /
      ((2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2))

theorem tightElemBornRadius3D_pos {k R q θ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ) :
    0 < tightElemBornRadius3D k R q θ := by
  have hpi := Real.pi_pos
  have hg : 0 < greenBound k R := by unfold greenBound; positivity
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  unfold tightElemBornRadius3D
  exact lt_min (by positivity) (by positivity)

theorem greenBound_mul_tightElemBornRadius3D_le {k R q θ : ℝ} (hk : 0 < k) (hR : 0 < R) :
    greenBound k R * tightElemBornRadius3D k R q θ ≤ q := by
  have hg : 0 < greenBound k R := by unfold greenBound; positivity
  calc greenBound k R * tightElemBornRadius3D k R q θ
      ≤ greenBound k R * (q / greenBound k R) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hg.le
    _ = q := mul_div_cancel₀ q hg.ne'

/-- **Pythagorean decomposition for `spectralProj`** on `L²(ℝ³)`:
`‖P_Y u‖² + ‖u - P_Y u‖² = ‖u‖²`. -/
theorem spectralProj_pythagorean_3D (Y : Set R3) (hY : MeasurableSet Y) (u : L2R 3) :
    ‖spectralProj Y hY u‖ ^ 2 + ‖u - spectralProj Y hY u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hcompl : u - spectralProj Y hY u = spectralProj Yᶜ hY.compl u := by
    have h := congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => T u) (spectralProj_add_compl Y hY)
    simp only [add_apply, one_apply_eq_self] at h
    exact sub_eq_of_eq_add' h.symm
  rw [hcompl, ← Lp.norm_fourier_eq (spectralProj Y hY u),
    ← Lp.norm_fourier_eq (spectralProj Yᶜ hY.compl u), ← Lp.norm_fourier_eq u,
    fourier_spectralProj, fourier_spectralProj]
  have hsq : ∀ f : L2R 3, ‖f‖ ^ 2 = (∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ)).toReal := fun f => by
    rw [Lp.norm_def,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [hsq, hsq, hsq]
  have h1 : ∫⁻ ξ, ‖(spatialProj Y hY (𝓕 u)) ξ‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ in Y, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_indicator hY]
    refine lintegral_congr_ae ?_
    filter_upwards [spatialProj_coeFn Y hY (𝓕 u)] with ξ hξ
    rw [hξ]
    by_cases hmem : ξ ∈ Y
    · simp [hmem]
    · simp [hmem]
  have h2 : ∫⁻ ξ, ‖(spatialProj Yᶜ hY.compl (𝓕 u)) ξ‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ in Yᶜ, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_indicator hY.compl]
    refine lintegral_congr_ae ?_
    filter_upwards [spatialProj_coeFn Yᶜ hY.compl (𝓕 u)] with ξ hξ
    rw [hξ]
    by_cases hmem : ξ ∈ Yᶜ
    · simp [hmem]
    · simp [hmem]
  have hfin : ∀ S : Set R3, ∫⁻ ξ in S, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℝ) ≠ ⊤ := fun S => by
    have hlt := (Lp.memLp (𝓕 u)).eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable (𝓕 u)),
      eLpNorm'_eq_lintegral_eNorm] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    have hall : ∫⁻ ξ, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    exact (ne_top_of_le_ne_top hall (setLIntegral_le_lintegral S _))
  rw [h1, h2, ← ENNReal.toReal_add (hfin Y) (hfin Yᶜ),
    ← lintegral_union hY.compl disjoint_compl_right, union_compl_self, Measure.restrict_univ]

/-- **Sharp `ℝ²` absorption lemma:** if `x² ≤ (a + θ x)² + b²` with `a, b, x ≥ 0` and `θ < 1`,
then `x ≤ (1 - θ)⁻¹ * √(a² + b²)`. -/
theorem sqrt_add_mul_sq_add_sq_le {x a b θ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (h : x ^ 2 ≤ (a + θ * x) ^ 2 + b ^ 2) :
    x ≤ (1 - θ)⁻¹ * Real.sqrt (a ^ 2 + b ^ 2) := by
  have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have hsq : x ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2) + θ * x) ^ 2 := by
    calc x ^ 2 ≤ (a + θ * x) ^ 2 + b ^ 2 := h
      _ = (a ^ 2 + b ^ 2) + 2 * a * (θ * x) + (θ * x) ^ 2 := by ring
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 +
            2 * Real.sqrt (a ^ 2 + b ^ 2) * (θ * x) + (θ * x) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [mul_nonneg hθ0 hx]
      _ = (Real.sqrt (a ^ 2 + b ^ 2) + θ * x) ^ 2 := by ring
  have hlin : x ≤ Real.sqrt (a ^ 2 + b ^ 2) + θ * x := by
    have hrt : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + θ * x := by positivity
    conv_lhs => rw [← Real.sqrt_sq hx]
    conv_rhs => rw [← Real.sqrt_sq hrt]
    exact Real.sqrt_le_sqrt hsq
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ1)]
  linarith

/-- **Tight zero-visibility nonlinear high-frequency Sobolev stability (3D):**
combining `norm_farField_sub_born_sub_le_tight`, Pythagorean orthogonality, and the `H^α` tail
eliminates the redundant factor of `2` and upgrades the `ℓ¹` sum to a quadrature `√(·² + ·²)`:
`‖u‖ ≤ (1 - θ)⁻¹ * √((8 / √(3k) * δ)² + (π^α * S_H * k^(-α))²)`. -/
theorem tight_highFreq_born_sobolev_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k q θ α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {η₁ η₂ : LInfR3 X}
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ tightElemBornRadius3D k R q θ)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ tightElemBornRadius3D k R q θ)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hdata : ∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀) ω‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ) ^ 2 +
        (Real.pi ^ α * S_H * k ^ (-α)) ^ 2) := by
  have hpi := Real.pi_pos
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  set r := tightElemBornRadius3D k R q θ
  have hr : 0 ≤ r := (tightElemBornRadius3D_pos hk hR hq0 hq1 hθ0).le
  have hgr : greenBound k R * r ≤ q := greenBound_mul_tightElemBornRadius3D_le hk hR
  have hsmall : ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r) ≤
      θ := by
    have h1q : 0 < 1 - q := by linarith
    have h2q : 0 < 2 - q := by linarith
    have hmg := measBound_mul_greenBound_le k hR hXsub
    have hcoef : ewaldConst k * (((2 - q) / (1 - q) ^ 2) *
          (Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi))) =
        (2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi * (1 - q) ^ 2) := by
      rw [ewaldConst_eq_elem hk, Real.sqrt_div zero_le_two 3,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) k]
      have hpow : k ^ 4 / Real.sqrt k = k ^ (7 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast k 4, ← Real.rpow_sub hk]; norm_num
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      have hkne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
      calc 8 / (Real.sqrt 3 * Real.sqrt k) *
            ((2 - q) / (1 - q) ^ 2 * (Real.sqrt 2 / Real.sqrt 3 * k ^ 4 * R ^ 2 / (4 * Real.pi)))
          = (2 - q) * 2 * Real.sqrt 2 * (k ^ 4 / Real.sqrt k) * R ^ 2 /
              ((Real.sqrt 3 * Real.sqrt 3) * Real.pi * (1 - q) ^ 2) := by
            field_simp [hpi.ne', h3ne, hkne, h1q.ne']; ring
        _ = (2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 /
              (3 * Real.pi * (1 - q) ^ 2) := by rw [hpow, hsq3]
    have hE := ewaldConst_nonneg k
    have hprod_le : ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R) ≤
        (2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi * (1 - q) ^ 2) := by
      calc ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R)
          = ewaldConst k * (((2 - q) / (1 - q) ^ 2) * (measBound k X * greenBound k R)) := by ring
        _ ≤ ewaldConst k * (((2 - q) / (1 - q) ^ 2) *
              (Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmg (by positivity)) hE
        _ = _ := hcoef
    have hrr : r ≤ 3 * Real.pi * θ * (1 - q) ^ 2 /
        ((2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2) := min_le_right _ _
    have hden_pos : 0 < (2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 := by positivity
    calc ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r)
        = (ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R)) * r := by
            ring
      _ ≤ ((2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 /
            (3 * Real.pi * (1 - q) ^ 2)) *
          (3 * Real.pi * θ * (1 - q) ^ 2 /
            ((2 - q) * 2 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2)) :=
          mul_le_mul hprod_le hrr hr (by positivity)
      _ = θ := by field_simp [hpi.ne', h1q.ne', hden_pos.ne']
  set u₁ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₁
  set u₂ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₂
  have hdiff_coe : ((u₁ - u₂ : SupportedL2 X hX) : L2R 3) = contrastExtL2 hX hR hXsub (η₁ - η₂) :=
    by rw [← map_sub (lInfToSupportedL2 hX hR hXsub), lInfToSupportedL2_coe]
  set u := contrastExtL2 hX hR hXsub (η₁ - η₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hdiff_norm : ‖u₁ - u₂‖ = ‖u‖ := by
    change ‖((u₁ - u₂ : SupportedL2 X hX) : L2R 3)‖ = _
    rw [hdiff_coe]
  set Lip := ((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r * ‖u₁ - u₂‖
  have hLip0 : 0 ≤ Lip := by
    have := measBound_nonneg k X; have := greenBound_nonneg k R; have : 0 ≤ 2 - q := by linarith
    positivity
  have hborn : ∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
      ‖bornFarField k (u₁ - u₂) ω θ₀‖ ≤ δ + Lip := by
    intro ω θ₀ hω hθ₀
    rw [bornFarField_sub k hXfin u₁ u₂ ω θ₀]
    have hgu₁ : greenBound k R * ‖u₁‖ < 1 := lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left h₁ (greenBound_nonneg k R)).trans hgr) hq1
    have hgu₂ : greenBound k R * ‖u₂‖ < 1 := lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left h₂ (greenBound_nonneg k R)).trans hgr) hq1
    have hff₁ := farField_eq_physical k hXfin hR hXsub u₁ ω θ₀ hgu₁
    have hff₂ := farField_eq_physical k hXfin hR hXsub u₂ ω θ₀ hgu₂
    have hR1 := norm_farField_sub_born_sub_le_tight k hX hXfin hR hXsub ω θ₀ hr hq1 hgr h₁ h₂
    have heq : bornFarField k u₁ ω θ₀ - bornFarField k u₂ ω θ₀ =
        (farField k hX hXfin hR hXsub u₁ ω θ₀ - farField k hX hXfin hR hXsub u₂ ω θ₀) -
          ((farField k hX hXfin hR hXsub u₁ ω θ₀ - bornFarField k u₁ ω θ₀) -
            (farField k hX hXfin hR hXsub u₂ ω θ₀ - bornFarField k u₂ ω θ₀)) := by ring
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hR1)
    rw [hff₁, hff₂]
    exact hdata ω θ₀ hω hθ₀
  have hspec := norm_spectralProj_ewaldBall_le hk.ne' hXfin (u₁ - u₂) (by positivity) hborn
  rw [hdiff_coe] at hspec
  have hP : ‖P‖ ≤ 8 / Real.sqrt (3 * k) * δ + θ * ‖u‖ := by
    have hEL : ewaldConst k * Lip ≤ θ * ‖u‖ := by
      dsimp only [Lip]; rw [hdiff_norm]
      calc ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r * ‖u‖)
          = (ewaldConst k * (((2 - q) / (1 - q) ^ 2) * measBound k X * greenBound k R * r)) *
              ‖u‖ := by ring
        _ ≤ θ * ‖u‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
    calc ‖P‖ ≤ ewaldConst k * (δ + Lip) := hspec
      _ = ewaldConst k * δ + ewaldConst k * Lip := mul_add _ _ _
      _ ≤ 8 / Real.sqrt (3 * k) * δ + θ * ‖u‖ :=
          add_le_add (le_of_eq (by rw [ewaldConst_eq_elem hk])) hEL
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (η₁ - η₂) hα hSH hsob
  have hpyth := spectralProj_pythagorean_3D (ewaldBall k) (measurableSet_ewaldBall k) u
  have hsq : ‖u‖ ^ 2 ≤ (8 / Real.sqrt (3 * k) * δ + θ * ‖u‖) ^ 2 +
      (Real.pi ^ α * S_H * k ^ (-α)) ^ 2 := by
    rw [← hpyth]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg P) hP 2)
      (pow_le_pow_left₀ (norm_nonneg (u - P)) htail 2)
  exact sqrt_add_mul_sq_add_sq_le (norm_nonneg u) (by positivity) hθ0.le hθ1 hsq

end TightBorn

/-! ### Section 4: Tight Schrödinger optimal-`k(δ)` collapse & lab-noise certificates -/

section TightSchrodinger

/-- Optimal quadrature probing wavenumber minimizing `(8/√3)² k³ δ² + (π^α S_H)² k^(-2α)`. -/
def tightOptFreqSchrodinger (α S_H δ : ℝ) : ℝ :=
  (Real.sqrt (α / 32) * (Real.pi ^ α * S_H / δ)) ^ (2 / (2 * α + 3))

/-- Exact quadrature Hölder prefactor `√(1 + 2α/3) * (32/α)^(α/(2α+3))`. -/
def tightElemSchrodingerConst (α : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * α / 3) * (32 / α) ^ (α / (2 * α + 3))

theorem tightOptFreqSchrodinger_pos {α S_H δ : ℝ} (hα : 0 < α) (hSH : 0 < S_H) (hδ : 0 < δ) :
    0 < tightOptFreqSchrodinger α S_H δ := by
  have hpi := Real.pi_pos
  exact Real.rpow_pos_of_pos (by positivity) _

/-- **Quadrature Schrödinger Born high-frequency stability (3D, arbitrary amplitude).** -/
theorem tight_schrodinger_born_highFreq_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {q₁ q₂ : LInfR3 X}
    (hsob : HasSobolevBound α S_H (contrastExt X (q₁ - q₂)))
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₁) ω θ -
        bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₂) ω θ‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
      Real.sqrt ((8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ) ^ 2 +
        (Real.pi ^ α * S_H * k ^ (-α)) ^ 2) := by
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  let c : ℂ := (((k ^ 2)⁻¹ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = (k ^ 2)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k ^ 2)⁻¹)]
  set v₁ : SupportedL2 X hX := c • lInfToSupportedL2 hX hR hXsub q₁
  set v₂ : SupportedL2 X hX := c • lInfToSupportedL2 hX hR hXsub q₂
  have hspec := norm_spectralProj_ewaldBall_le hk.ne' hXfin (v₁ - v₂) hδ fun ω θ hω hθ => by
    rw [bornFarField_sub k hXfin v₁ v₂ ω θ]
    simpa only [v₁, v₂, c, Complex.ofReal_inv, Complex.ofReal_pow] using hdata ω θ hω hθ
  have hcoe : ((v₁ - v₂ : SupportedL2 X hX) : L2R 3) =
      c • contrastExtL2 hX hR hXsub (q₁ - q₂) := by
    have : v₁ - v₂ = c • lInfToSupportedL2 hX hR hXsub (q₁ - q₂) := by
      dsimp only [v₁, v₂]; rw [map_sub, smul_sub]
    rw [this]; rfl
  rw [hcoe, map_smul, norm_smul, hc_norm] at hspec
  set u := contrastExtL2 hX hR hXsub (q₁ - q₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hP : ‖P‖ ≤ 8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ := by
    have h1 := mul_le_mul_of_nonneg_left hspec (sq_nonneg k)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    calc ‖P‖ ≤ k ^ 2 * (ewaldConst k * δ) := h1
      _ = k ^ 2 * ewaldConst k * δ := by ring
      _ = 8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ := by rw [sq_mul_ewaldConst_eq hk]
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (q₁ - q₂) hα hSH hsob
  have hpyth := spectralProj_pythagorean_3D (ewaldBall k) (measurableSet_ewaldBall k) u
  rw [← Real.sqrt_sq (norm_nonneg u)]
  refine Real.sqrt_le_sqrt ?_
  rw [← hpyth]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg P) hP 2)
    (pow_le_pow_left₀ (norm_nonneg (u - P)) htail 2)

/-- **Tight optimal-`k(δ)` Hölder collapse (3D Schrödinger Born model):**
choosing `k = tightOptFreqSchrodinger α S_H δ` yields the exact minimized quadrature constant
`tightElemSchrodingerConst α = √(1 + 2α/3) * (32/α)^(α/(2α+3))` (`3.373` vs `5.619` at `α = 2`). -/
theorem tight_schrodinger_optFreq_holder_collapse_3D {X : Set R3} (hX : MeasurableSet X)
    {R α S_H δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 < S_H) (hδ : 0 < δ) {q₁ q₂ : LInfR3 X}
    (hsob : HasSobolevBound α S_H (contrastExt X (q₁ - q₂)))
    (hdata : let k := tightOptFreqSchrodinger α S_H δ
      ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₁) ω θ -
        bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₂) ω θ‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
      tightElemSchrodingerConst α * (Real.pi ^ α * S_H) ^ (3 / (2 * α + 3)) *
        δ ^ (2 * α / (2 * α + 3)) := by
  have hpi := Real.pi_pos
  set k := tightOptFreqSchrodinger α S_H δ with hkdef
  have hk_pos : 0 < k := tightOptFreqSchrodinger_pos hα hSH hδ
  have hmain := tight_schrodinger_born_highFreq_stability_3D hX hR hk_pos hXsub hα hSH.le hδ.le
    hsob hdata
  set A := Real.pi ^ α * S_H
  have hA_pos : 0 < A := by positivity
  have hden : (2 * α + 3 : ℝ) ≠ 0 := by linarith
  set B := (32 / α) ^ (2 * α / (2 * α + 3)) * A ^ (6 / (2 * α + 3)) *
    δ ^ (4 * α / (2 * α + 3))
  have hterm2 : (A * k ^ (-α)) ^ 2 = B := by
    have h1 : k ^ (-α) =
        (Real.sqrt (α / 32) * (A / δ)) ^ (-(2 * α / (2 * α + 3))) := by
      rw [hkdef, tightOptFreqSchrodinger, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp [hden]
    have h2 : (A * k ^ (-α)) ^ 2 =
        A ^ 2 * (Real.sqrt (α / 32) * (A / δ)) ^ (-(4 * α / (2 * α + 3))) := by
      rw [mul_pow, h1]
      congr 1
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [h2, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (4 * α / (2 * α + 3)) = 2 * α / (2 * α + 3) by ring,
      show (α / 32) ^ (2 * α / (2 * α + 3)) = ((32 / α) ^ (2 * α / (2 * α + 3)))⁻¹ from by
        rw [← Real.inv_rpow (by positivity), inv_div], inv_inv,
      Real.rpow_neg (by positivity), Real.div_rpow hA_pos.le hδ.le, inv_div]
    have hAexp : A ^ 2 / A ^ (4 * α / (2 * α + 3)) = A ^ (6 / (2 * α + 3)) := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_sub hA_pos]
      congr 1; field_simp [hden]; ring
    dsimp only [B]
    calc A ^ 2 * ((32 / α) ^ (2 * α / (2 * α + 3)) *
            (δ ^ (4 * α / (2 * α + 3)) / A ^ (4 * α / (2 * α + 3))))
        = (32 / α) ^ (2 * α / (2 * α + 3)) * (A ^ 2 / A ^ (4 * α / (2 * α + 3))) *
            δ ^ (4 * α / (2 * α + 3)) := by ring
      _ = _ := by rw [hAexp]
  have hterm1 : (8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ) ^ 2 = (2 * α / 3) * B := by
    have hkpow : k ^ (2 * α + 3) = (α / 32) * (A / δ) ^ 2 := by
      rw [hkdef, tightOptFreqSchrodinger, ← Real.rpow_mul (by positivity),
        show 2 / (2 * α + 3) * (2 * α + 3) = 2 by field_simp [hden], Real.rpow_two,
        mul_pow, Real.sq_sqrt (by positivity)]
    have hratio : (64 / 3) * k ^ 3 * δ ^ 2 = (2 * α / 3) * (A ^ 2 * k ^ (-(2 * α))) := by
      have h1 : k ^ (2 * α + 3) * k ^ (-(2 * α)) = k ^ (3 : ℝ) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      rw [show k ^ (3 : ℝ) = k ^ 3 from by norm_cast] at h1
      rw [← h1, hkpow]
      field_simp [hδ.ne']
      ring
    calc (8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ) ^ 2
        = (64 / Real.sqrt 3 ^ 2) * (k ^ (3 / 2 : ℝ)) ^ 2 * δ ^ 2 := by ring
      _ = (64 / 3) * k ^ 3 * δ ^ 2 := by
          rw [Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (k ^ _) 2,
            ← Real.rpow_mul hk_pos.le]
          norm_num
      _ = (2 * α / 3) * (A ^ 2 * k ^ (-(2 * α))) := hratio
      _ = (2 * α / 3) * (A * k ^ (-α)) ^ 2 := by
          have hk2 : k ^ (-(2 * α)) = (k ^ (-α)) ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_mul hk_pos.le]; congr 1; ring
          rw [hk2, ← mul_pow]
      _ = (2 * α / 3) * B := by rw [hterm2]
  refine hmain.trans (le_of_eq ?_)
  rw [hterm1, hterm2, show (2 * α / 3) * B + B = (1 + 2 * α / 3) * B by ring,
    Real.sqrt_mul (by positivity)]
  dsimp only [tightElemSchrodingerConst, B]
  rw [Real.sqrt_eq_rpow ((32 / α) ^ _ * _ * _),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hδ.le]
  rw [show 2 * α / (2 * α + 3) * (1 / 2) = α / (2 * α + 3) by ring,
    show 6 / (2 * α + 3) * (1 / 2) = 3 / (2 * α + 3) by ring,
    show 4 * α / (2 * α + 3) * (1 / 2) = 2 * α / (2 * α + 3) by ring]
  ring

/-- **Machine-checked lab benchmark at `k = 10`, `α = 2`, `S_H = 1`, `δ = 10⁻³`, `θ = 1/20`:**
tight high-`k` Born-Sobolev bound `< 11 / 100` (down from `0.2003` in `AH6`). -/
theorem lab_benchmark_k10_delta1e3 :
    (1 - (1 / 20 : ℝ))⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * 10) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (10 : ℝ) ^ (-(2 : ℝ))) ^ 2) < 11 / 100 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq30 : (5 : ℝ) ≤ Real.sqrt (3 * 10) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1 : 8 / Real.sqrt (3 * 10) * (1 / 1000) ≤ 8 / 5000 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hsq30
    linarith
  have h2 : Real.pi ^ (2 : ℝ) * 1 * (10 : ℝ) ^ (-(2 : ℝ)) ≤ 9.93 / 100 := by
    rw [show Real.pi ^ (2 : ℝ) = Real.pi ^ 2 from by norm_cast,
      show (10 : ℝ) ^ (-(2 : ℝ)) = 1 / 100 from by norm_num]
    nlinarith [Real.pi_pos]
  have hsum : (8 / Real.sqrt (3 * 10) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (10 : ℝ) ^ (-(2 : ℝ))) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    have := pow_le_pow_left₀ (by positivity) h2 2
    norm_num at this ⊢; linarith
  have hrt : Real.sqrt ((8 / Real.sqrt (3 * 10) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (10 : ℝ) ^ (-(2 : ℝ))) ^ 2) ≤ 1 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; exact Real.sqrt_le_sqrt hsum
  nlinarith

/-- **Machine-checked lab benchmark at `k = 20`, `α = 2`, `S_H = 1`, `δ = 10⁻³`, `θ = 1/20`:**
tight high-`k` Born-Sobolev bound `< 3 / 100` (down from `0.0514` in `AH6`). -/
theorem lab_benchmark_k20_delta1e3 :
    (1 - (1 / 20 : ℝ))⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * 20) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (20 : ℝ) ^ (-(2 : ℝ))) ^ 2) < 3 / 100 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq60 : (7 : ℝ) ≤ Real.sqrt (3 * 20) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1 : 8 / Real.sqrt (3 * 20) * (1 / 1000) ≤ 8 / 7000 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hsq60
    linarith
  have h2 : Real.pi ^ (2 : ℝ) * 1 * (20 : ℝ) ^ (-(2 : ℝ)) ≤ 9.93 / 400 := by
    rw [show Real.pi ^ (2 : ℝ) = Real.pi ^ 2 from by norm_cast,
      show (20 : ℝ) ^ (-(2 : ℝ)) = 1 / 400 from by norm_num]
    nlinarith [Real.pi_pos]
  have hsum : (8 / Real.sqrt (3 * 20) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (20 : ℝ) ^ (-(2 : ℝ))) ^ 2 ≤ (26 / 1000 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    have := pow_le_pow_left₀ (by positivity) h2 2
    norm_num at this ⊢; linarith
  have hrt : Real.sqrt ((8 / Real.sqrt (3 * 20) * (1 / 1000)) ^ 2 +
      (Real.pi ^ (2 : ℝ) * 1 * (20 : ℝ) ^ (-(2 : ℝ))) ^ 2) ≤ 26 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 1000)]; exact Real.sqrt_le_sqrt hsum
  nlinarith

/-- **Machine-checked Schrödinger optimal-`k` benchmark at `α = 2`, `S_H = 1`, `δ = 10⁻³`:**
tight Hölder collapse bound `< 18 / 100` (down from `0.2894` in `AH6`, `1.67×` tighter). -/
theorem lab_benchmark_schrodinger_delta1e3 :
    tightElemSchrodingerConst 2 * (Real.pi ^ (2 : ℝ) * 1) ^ (3 / (2 * (2 : ℝ) + 3)) *
      (1 / 1000 : ℝ) ^ (2 * (2 : ℝ) / (2 * (2 : ℝ) + 3)) < 18 / 100 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  set lhs := tightElemSchrodingerConst 2 * (Real.pi ^ (2 : ℝ) * 1) ^ (3 / (2 * (2 : ℝ) + 3)) *
    (1 / 1000 : ℝ) ^ (2 * (2 : ℝ) / (2 * (2 : ℝ) + 3))
  have hlhs_nn : 0 ≤ lhs := by
    dsimp only [lhs, tightElemSchrodingerConst]; positivity
  have h14 : lhs ^ (14 : ℕ) < (18 / 100 : ℝ) ^ (14 : ℕ) := by
    have hpow : lhs ^ (14 : ℕ) =
        (7 / 3 : ℝ) ^ 7 * (16 : ℝ) ^ 4 * Real.pi ^ 12 * (1 / 1000 : ℝ) ^ 8 := by
      dsimp only [lhs, tightElemSchrodingerConst]
      rw [show (1 + 2 * (2 : ℝ) / 3) = 7 / 3 by norm_num,
        show (32 / (2 : ℝ)) = 16 by norm_num,
        show (2 : ℝ) / (2 * 2 + 3) = 2 / 7 by norm_num,
        show (3 : ℝ) / (2 * 2 + 3) = 3 / 7 by norm_num,
        show 2 * (2 : ℝ) / (2 * 2 + 3) = 4 / 7 by norm_num,
        mul_one, show Real.pi ^ (2 : ℝ) = Real.pi ^ 2 from by norm_cast]
      rw [mul_pow, mul_pow, mul_pow,
        show Real.sqrt (7 / 3) ^ 14 = (Real.sqrt (7 / 3) ^ 2) ^ 7 by ring,
        Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast ((16 : ℝ) ^ _) 14, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((Real.pi ^ 2) ^ _) 14, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((1 / 1000 : ℝ) ^ _) 14, ← Real.rpow_mul (by norm_num),
        show (3 / 7 : ℝ) * ((14 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (Real.pi ^ 2) ^ 6 = Real.pi ^ 12 by ring]
      norm_num
    rw [hpow]
    have hpi12 : Real.pi ^ 12 < (3.15 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
    have hc : (0 : ℝ) < (7 / 3 : ℝ) ^ 7 * (16 : ℝ) ^ 4 * (1 / 1000 : ℝ) ^ 8 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hpi12 hc]
  by_contra hge
  push Not at hge
  exact not_lt.mpr (pow_le_pow_left₀ (by norm_num) hge 14) h14

end TightSchrodinger

/-! ### Section 5: Unified 5-clause capstone -/

section Capstone

/-- **AH9 Capstone: Tight practical lab-noise scattering bounds in 3D and 2D.** -/
theorem tight_lab_scattering_bounds_3D_capstone :
    (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ 3 ∧
      |deriv (deriv Real.smoothTransition) t| ≤ 60) ∧
    (∀ (k R M : ℝ), 0 < k → ∀ (hR : 0 < R), 0 ≤ M →
      explicitResolventBound k hR M ≤ tightElemResolventBound3D k R M ∧
      tightElemResolventBound3D k R M ≤ elemResolventBound3D k R M) ∧
    (∀ (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X),
      ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        tightElemContrastLip3D k R * ‖η‖) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R k q θ α S_H δ : ℝ}
      (hR : 0 < R) (_ : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
      (_ : 0 < q) (_ : q < 1) (_ : 0 < θ) (_ : θ < 1) (_ : 0 < α) (_ : 0 ≤ S_H) (_ : 0 ≤ δ)
      {η₁ η₂ : LInfR3 X},
      ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ tightElemBornRadius3D k R q θ →
      ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ tightElemBornRadius3D k R q θ →
      HasSobolevBound α S_H (contrastExt X (η₁ - η₂)) →
      (∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀) ω‖ ≤ δ) →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ) ^ 2 +
          (Real.pi ^ α * S_H * k ^ (-α)) ^ 2)) ∧
    (((1 - (1 / 20 : ℝ))⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * 10) * (1 / 1000)) ^ 2 +
        (Real.pi ^ (2 : ℝ) * 1 * (10 : ℝ) ^ (-(2 : ℝ))) ^ 2) < 11 / 100) ∧
      ((1 - (1 / 20 : ℝ))⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * 20) * (1 / 1000)) ^ 2 +
        (Real.pi ^ (2 : ℝ) * 1 * (20 : ℝ) ^ (-(2 : ℝ))) ^ 2) < 3 / 100) ∧
      (tightElemSchrodingerConst 2 * (Real.pi ^ (2 : ℝ) * 1) ^ (3 / (2 * (2 : ℝ) + 3)) *
        (1 / 1000 : ℝ) ^ (2 * (2 : ℝ) / (2 * (2 : ℝ) + 3)) < 18 / 100)) :=
  ⟨fun t => ⟨abs_deriv_smoothTransition_le_three t, abs_deriv_deriv_smoothTransition_le_sixty t⟩,
   fun _ _ _ hk hR hM => ⟨explicitResolventBound_le_tightElem hk hR hM,
     tightElemResolventBound3D_le_elem hk hR hM⟩,
   fun k _ hX _ hR hXsub η => norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub η,
   (by
     intro _ hX _ _ _ _ _ _ _ hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ _ _ h₁ h₂ hsob hdata
     exact tight_highFreq_born_sobolev_stability_3D hX hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ
       h₁ h₂ hsob hdata),
   ⟨lab_benchmark_k10_delta1e3, lab_benchmark_k20_delta1e3, lab_benchmark_schrodinger_delta1e3⟩⟩

end Capstone

end MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D
