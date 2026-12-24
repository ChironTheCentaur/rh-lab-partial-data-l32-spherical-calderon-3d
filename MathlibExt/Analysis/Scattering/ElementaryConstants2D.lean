/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-!
# 100% Elementary Closed-Form Constants for 2D Noisy Diffraction Tomography (Track AF rung `AF4a`)

Rungs AB4-R7/R8/R9 (`ExplicitResolventBound2D`, `NoisyPlaneWaveExplicitThreshold2D`,
`NoisyPlaneWaveExplicitConstant2D`) and AD4 (`LimitedAperture2DUniquenessAndStability`) established
named definitions for the 2D resolvent bound, full-aperture noise threshold and stability constant,
and limited-aperture open-arc noise threshold and stability constant. However, those named constants
still contained unevaluated analytic quantities:

1. the `ContDiffBump` derivative suprema `shellM₁2D`, `shellM₂2D` (now bounded via the explicit
   `C^∞` radial cutoff in `SmoothRadialCutoff2D` wired into `NoisyDualRungeDisc2D`);
2. the angular-spectrum integrals `valueIntegral2D k d` and `gradientIntegral2D k d`;
3. the Bukhgeim radial integral `radialConst = ∫ v : ℂ, ((‖v‖² + 1)²)⁻¹`;
4. indicator `L²` norms `‖oneLp _‖`, disc volumes `(volume (ballX ρ)).toReal ^ (1/2)`,
   `(measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ 2⁻¹`, and `‖farFieldCoeff2D k‖`;
5. the Lippmann–Schwinger operator norm `‖lsOp2D _ _ _ (oneLp _)‖` (involving `greenL2Mass` and
   `Real.Gamma (1 / 4)`); and
6. the integer step ceiling `patchStepCount` inside `arcExponent`.

This file proves elementary closed-form upper/lower bounds for every one of these quantities and
builds purely elementary functions of `(k, ρ, L, M)` (and `(ε, ε')` for limited aperture) using
ONLY rational arithmetic, `Real.pi`, `Real.sqrt`, `Real.exp`, `Real.log`, `max`, `min`, `|·|`, and
real powers — with no `⨆`, `⨅`, `∫`, `∫⁻`, `‖·‖`, `volume`, `Real.Gamma`, `ContDiffBump`, or
`Nat.ceil`.

## Main results

* `valueIntegral2D_le_elem`, `gradientIntegral2D_le_elem`: elementary bounds on the 2D angular
  spectrum integrals.
* `radialConst_le_pi_sq`: `radialConst ≤ π²`.
* `gamma_one_fourth_le_eight`, `norm_lsOp2D_oneLp_le_elem`: elementary bound on `‖V_k(1)‖`.
* `elemResolventBound2D`, `norm_lsResolvent2D_le_elem`: 100% elementary 2D resolvent bound.
* `elemNoiseLevel2D`, `elemStabilityConst2D`, **`integral_norm_sq_sub_le_log_rate_elementary`**:
  full-aperture 2D noisy log stability with 100% elementary closed-form `C` and `δ₀`.
* `elemArcNoiseLevel2D`, `elemArcStabilityConst2D`,
  **`integral_norm_sq_sub_le_log_of_arcs_elementary`**: limited-aperture open-arc 2D log stability
  with 100% elementary closed-form `C` and `δ₀`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal Laplacian ComplexConjugate
open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D
open MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

namespace MathlibExt.Analysis.Scattering.ElementaryConstants2D

/-! ### Section 1: Elementary bounds for `valueIntegral2D` and `gradientIntegral2D` -/

section AngularIntegrals

/-- Elementary upper bound for `valueIntegral2D k d`: `2/π + 1/(π d k)`. -/
def elemValueIntegral2D (k d : ℝ) : ℝ := 2 / Real.pi + 1 / (Real.pi * d * k)

/-- Elementary upper bound for `gradientIntegral2D k d`: `10 k / π + 5 / (π d)`. -/
def elemGradientIntegral2D (k d : ℝ) : ℝ := 10 * k / Real.pi + 5 / (Real.pi * d)

theorem elemValueIntegral2D_nonneg {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    0 ≤ elemValueIntegral2D k d := by
  have := Real.pi_pos; unfold elemValueIntegral2D; positivity

theorem elemGradientIntegral2D_nonneg {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    0 ≤ elemGradientIntegral2D k d := by
  have := Real.pi_pos; unfold elemGradientIntegral2D; positivity

/-- Integral of an even function over `ℝ` equals twice its integral over `(0, ∞)`. -/
theorem integral_univ_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have h1 : ∫ x : ℝ, f x = (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have h2 : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) f
    simp only [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => heven x
  linarith

/-- Integral of `exp (-a * r)` on `(c, ∞)` for `a > 0`: `exp (-a * c) / a`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ r in Ioi c, Real.exp (-a * r) = Real.exp (-a * c) / a := by
  have hderiv : ∀ x ∈ Ici c,
      HasDerivAt (fun r => -Real.exp (-a * r) / a) (Real.exp (-a * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun r => -a * r) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt (fun r => -Real.exp (-a * r)) (-(Real.exp (-a * x) * -a)) x :=
      (h1.exp).neg
    convert h2.div_const a using 1
    field_simp [ha.ne']
  have hint : IntegrableOn (fun r => Real.exp (-a * r)) (Ioi c) :=
    exp_neg_integrableOn_Ioi c ha
  have htend : Tendsto (fun r => -Real.exp (-a * r) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r => -a * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 : Tendsto (fun r => Real.exp (-a * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg.div_const a)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

theorem inv_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx]

theorem integral_Ioc_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioc (0 : ℝ) a, u ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt a := by
  rw [← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have h1 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

theorem integrableOn_inv_sqrt_left {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => (Real.sqrt (k - 2 * Real.pi * r))⁻¹)
      (Ioc 0 (k / (2 * Real.pi))) := by
  have hπ := Real.pi_pos
  have ha : 0 ≤ k / (2 * Real.pi) := by positivity
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  have hbase : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 k :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsub : IntervalIntegrable (fun u : ℝ => (k - u) ^ (-(1 / 2 : ℝ))) volume 0 k := by
    simpa using (hbase.comp_sub_left k).symm
  have hmul : IntervalIntegrable (fun r : ℝ => (k - 2 * Real.pi * r) ^ (-(1 / 2 : ℝ)))
      volume 0 (k / (2 * Real.pi)) := by
    have h := hsub.comp_mul_left (c := 2 * Real.pi)
    simpa [mul_zero, show 2 * Real.pi * (k / (2 * Real.pi)) = k by field_simp] using h
  refine hmul.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  refine Eventually.of_forall fun r hr => ?_
  rw [Set.uIoc_of_le ha] at hr
  have hnn : 0 ≤ k - 2 * Real.pi * r := by
    have h2 := mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 2 * Real.pi)
    have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
    linarith
  exact (inv_sqrt_eq_rpow_neg_half hnn).symm

/-- `∫_0^{k/(2π)} (k - 2πr)^{-1/2} dr = √k / π`. -/
theorem integral_inv_sqrt_left {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioc 0 (k / (2 * Real.pi)), (Real.sqrt (k - 2 * Real.pi * r))⁻¹ =
      Real.sqrt k / Real.pi := by
  have hπ := Real.pi_pos
  have ha : 0 ≤ k / (2 * Real.pi) := by positivity
  rw [← intervalIntegral.integral_of_le ha]
  have hcongr : ∫ r in (0 : ℝ)..(k / (2 * Real.pi)), (Real.sqrt (k - 2 * Real.pi * r))⁻¹ =
      ∫ r in (0 : ℝ)..(k / (2 * Real.pi)), (k - 2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le ha] at hr
    have hnn : 0 ≤ k - 2 * Real.pi * r := by
      have h2 := mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 2 * Real.pi)
      have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
      linarith
    exact inv_sqrt_eq_rpow_neg_half hnn
  rw [hcongr]
  have hmul := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => (k - u) ^ (-(1 / 2 : ℝ))) (a := 0) (b := k / (2 * Real.pi))
    (c := 2 * Real.pi) (by positivity)
  rw [hmul, mul_zero, show 2 * Real.pi * (k / (2 * Real.pi)) = k by field_simp,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) k,
    sub_self, sub_zero, intervalIntegral.integral_of_le hk.le, integral_Ioc_rpow_neg_half hk.le,
    smul_eq_mul]
  field_simp

theorem integrableOn_inv_sqrt_right {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => (Real.sqrt (2 * Real.pi * r - k))⁻¹)
      (Ioc (k / (2 * Real.pi)) (k / Real.pi)) := by
  have hπ := Real.pi_pos
  have hab : k / (2 * Real.pi) ≤ k / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) hπ]; nlinarith
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hbase : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 k :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsub : IntervalIntegrable (fun u : ℝ => (u - k) ^ (-(1 / 2 : ℝ))) volume k (2 * k) := by
    simpa [two_mul] using hbase.comp_sub_right k
  have hmul : IntervalIntegrable (fun r : ℝ => (2 * Real.pi * r - k) ^ (-(1 / 2 : ℝ)))
      volume (k / (2 * Real.pi)) (k / Real.pi) := by
    have h := hsub.comp_mul_left (c := 2 * Real.pi)
    rw [show 2 * k / (2 * Real.pi) = k / Real.pi by field_simp] at h
    exact h
  refine hmul.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  refine Eventually.of_forall fun r hr => ?_
  rw [Set.uIoc_of_le hab] at hr
  have hnn : 0 ≤ 2 * Real.pi * r - k := by
    have h2 := mul_le_mul_of_nonneg_left hr.1.le (by positivity : 0 ≤ 2 * Real.pi)
    have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
    linarith
  exact (inv_sqrt_eq_rpow_neg_half hnn).symm

/-- `∫_{k/(2π)}^{k/π} (2πr - k)^{-1/2} dr = √k / π`. -/
theorem integral_inv_sqrt_right {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioc (k / (2 * Real.pi)) (k / Real.pi), (Real.sqrt (2 * Real.pi * r - k))⁻¹ =
      Real.sqrt k / Real.pi := by
  have hπ := Real.pi_pos
  have hab : k / (2 * Real.pi) ≤ k / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) hπ]; nlinarith
  rw [← intervalIntegral.integral_of_le hab]
  have hcongr :
      ∫ r in (k / (2 * Real.pi))..(k / Real.pi), (Real.sqrt (2 * Real.pi * r - k))⁻¹ =
      ∫ r in (k / (2 * Real.pi))..(k / Real.pi), (2 * Real.pi * r - k) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le hab] at hr
    have hnn : 0 ≤ 2 * Real.pi * r - k := by
      have h2 := mul_le_mul_of_nonneg_left hr.1.le (by positivity : 0 ≤ 2 * Real.pi)
      have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
      linarith
    exact inv_sqrt_eq_rpow_neg_half hnn
  rw [hcongr]
  have hmul := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => (u - k) ^ (-(1 / 2 : ℝ))) (a := k / (2 * Real.pi)) (b := k / Real.pi)
    (c := 2 * Real.pi) (by positivity)
  rw [hmul, show 2 * Real.pi * (k / (2 * Real.pi)) = k by field_simp,
    show 2 * Real.pi * (k / Real.pi) = 2 * k by field_simp,
    intervalIntegral.integral_comp_sub_right (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) k,
    sub_self, show 2 * k - k = k by ring, intervalIntegral.integral_of_le hk.le,
    integral_Ioc_rpow_neg_half hk.le, smul_eq_mul]
  field_simp

/-- On `(0, k / π]`, the integral of `helmholtzBound2D k d` is at most `1 / π`. -/
theorem integral_Ioc_helmholtzBound2D_le {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∫ r in Ioc 0 (k / Real.pi), helmholtzBound2D k d r ≤ 1 / Real.pi := by
  have hπ := Real.pi_pos
  have h0r : (0 : ℝ) ≤ k / (2 * Real.pi) := by positivity
  have hrk : k / (2 * Real.pi) ≤ k / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) hπ]; nlinarith
  have hint := integrable_helmholtzBound2D hk hd.ne'
  have hsplit : Ioc (0 : ℝ) (k / Real.pi) =
      Ioc 0 (k / (2 * Real.pi)) ∪ Ioc (k / (2 * Real.pi)) (k / Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc h0r hrk).symm
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hint.integrableOn hint.integrableOn]
  have hL : ∫ r in Ioc 0 (k / (2 * Real.pi)), helmholtzBound2D k d r ≤ 1 / (2 * Real.pi) := by
    have hdom : ∫ r in Ioc 0 (k / (2 * Real.pi)), helmholtzBound2D k d r ≤
        ∫ r in Ioc 0 (k / (2 * Real.pi)),
          (2 * Real.sqrt k)⁻¹ * (Real.sqrt (k - 2 * Real.pi * r))⁻¹ := by
      refine setIntegral_mono_on hint.integrableOn
        ((integrableOn_inv_sqrt_left hk).const_mul _) measurableSet_Ioc fun r hr => ?_
      have h2πr : 2 * Real.pi * r ≤ k := by
        have := mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 2 * Real.pi)
        have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
        linarith
      rcases eq_or_lt_of_le h2πr with hEq | hLt
      · have hzero : 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 = 0 := by nlinarith
        rw [helmholtzBound2D, hzero, abs_zero, Real.sqrt_zero, mul_zero, mul_zero, div_zero]
        positivity
      · have hsr0 : 0 ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := Real.sqrt_nonneg _
        have hexp : Real.exp (-|d| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg d])
        have hpos_r : 0 < 2 * Real.pi * r := mul_pos (by positivity) hr.1
        have habs : k * (k - 2 * Real.pi * r) ≤ |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| := by
          have hneg : 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 < 0 := by nlinarith
          rw [abs_of_neg hneg]
          nlinarith
        have hsq : Real.sqrt k * Real.sqrt (k - 2 * Real.pi * r) ≤
            Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| := by
          rw [← Real.sqrt_mul hk.le]
          exact Real.sqrt_le_sqrt habs
        have hpos : 0 < 2 * (Real.sqrt k * Real.sqrt (k - 2 * Real.pi * r)) :=
          mul_pos two_pos (mul_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr (by linarith)))
        unfold helmholtzBound2D
        calc Real.exp (-|d| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
              (2 * Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)
            ≤ 1 / (2 * (Real.sqrt k * Real.sqrt (k - 2 * Real.pi * r))) :=
              div_le_div₀ zero_le_one hexp hpos (by linarith)
          _ = (2 * Real.sqrt k)⁻¹ * (Real.sqrt (k - 2 * Real.pi * r))⁻¹ := by
              field_simp
    refine hdom.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_inv_sqrt_left hk]
    have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    field_simp [hsk]
  have hR : ∫ r in Ioc (k / (2 * Real.pi)) (k / Real.pi), helmholtzBound2D k d r ≤
      1 / (2 * Real.pi) := by
    have hdom : ∫ r in Ioc (k / (2 * Real.pi)) (k / Real.pi), helmholtzBound2D k d r ≤
        ∫ r in Ioc (k / (2 * Real.pi)) (k / Real.pi),
          (2 * Real.sqrt k)⁻¹ * (Real.sqrt (2 * Real.pi * r - k))⁻¹ := by
      refine setIntegral_mono_on hint.integrableOn
        ((integrableOn_inv_sqrt_right hk).const_mul _) measurableSet_Ioc fun r hr => ?_
      have h2πr : k < 2 * Real.pi * r := by
        have := mul_lt_mul_of_pos_left hr.1 (by positivity : 0 < 2 * Real.pi)
        have h3 : 2 * Real.pi * (k / (2 * Real.pi)) = k := by field_simp
        linarith
      have hsr0 : 0 ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := Real.sqrt_nonneg _
      have hexp : Real.exp (-|d| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg d])
      have habs : k * (2 * Real.pi * r - k) ≤ |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| := by
        rw [abs_of_pos (by nlinarith : 0 < 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)]
        nlinarith
      have hsq : Real.sqrt k * Real.sqrt (2 * Real.pi * r - k) ≤
          Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| := by
        rw [← Real.sqrt_mul hk.le]
        exact Real.sqrt_le_sqrt habs
      have hpos : 0 < 2 * (Real.sqrt k * Real.sqrt (2 * Real.pi * r - k)) :=
        mul_pos two_pos (mul_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr (by linarith)))
      unfold helmholtzBound2D
      calc Real.exp (-|d| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
            (2 * Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)
          ≤ 1 / (2 * (Real.sqrt k * Real.sqrt (2 * Real.pi * r - k))) :=
            div_le_div₀ zero_le_one hexp hpos (by linarith)
        _ = (2 * Real.sqrt k)⁻¹ * (Real.sqrt (2 * Real.pi * r - k))⁻¹ := by
            field_simp
    refine hdom.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_inv_sqrt_right hk]
    have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    field_simp [hsk]
  calc (∫ r in Ioc 0 (k / (2 * Real.pi)), helmholtzBound2D k d r) +
        ∫ r in Ioc (k / (2 * Real.pi)) (k / Real.pi), helmholtzBound2D k d r
      ≤ 1 / (2 * Real.pi) + 1 / (2 * Real.pi) := add_le_add hL hR
    _ = 1 / Real.pi := by ring

/-- **Elementary bound for `valueIntegral2D`:** `valueIntegral2D k d ≤ 2/π + 1/(π d k)`. -/
theorem valueIntegral2D_le_elem {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    valueIntegral2D k d ≤ elemValueIntegral2D k d := by
  have hπ := Real.pi_pos
  have hint := integrable_helmholtzBound2D hk hd.ne'
  rw [valueIntegral2D, integral_univ_eq_two_mul_Ioi hint (fun x => by simp [helmholtzBound2D])]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (k / Real.pi) ∪ Ioi (k / Real.pi) :=
    (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have h1 := integral_Ioc_helmholtzBound2D_le hk hd
  have h2 : ∫ r in Ioi (k / Real.pi), helmholtzBound2D k d r ≤ 1 / (2 * Real.pi * d * k) := by
    have hdom : ∫ r in Ioi (k / Real.pi), helmholtzBound2D k d r ≤
        ∫ r in Ioi (k / Real.pi), (2 * k)⁻¹ * Real.exp (-(d * Real.pi) * r) := by
      refine setIntegral_mono_on hint.integrableOn
        ((exp_neg_integrableOn_Ioi (k / Real.pi) (by positivity : 0 < d * Real.pi)).const_mul _)
        measurableSet_Ioi fun r hr => ?_
      have hkr : k < Real.pi * r := by rwa [Set.mem_Ioi, div_lt_iff₀ hπ, mul_comm] at hr
      have hsq : Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.pi * r)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have habs : |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| = 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 :=
        abs_of_nonneg (by nlinarith)
      unfold helmholtzBound2D
      rw [habs, abs_of_pos hd]
      have hexp : Real.exp (-d * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
          Real.exp (-(d * Real.pi) * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hden : 2 * k ≤ 2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by linarith
      calc Real.exp (-d * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
            (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))
          ≤ Real.exp (-(d * Real.pi) * r) / (2 * k) :=
            div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hden
        _ = (2 * k)⁻¹ * Real.exp (-(d * Real.pi) * r) := by rw [div_eq_inv_mul]
    refine hdom.trans ?_
    rw [integral_const_mul, integral_Ioi_exp_neg_mul (by positivity : 0 < d * Real.pi)]
    have hexp1 : Real.exp (-(d * Real.pi) * (k / Real.pi)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : -(d * Real.pi) * (k / Real.pi) = -(d * k) := by field_simp
        rw [this]; nlinarith)
    calc (2 * k)⁻¹ * (Real.exp (-(d * Real.pi) * (k / Real.pi)) / (d * Real.pi))
        ≤ (2 * k)⁻¹ * (1 / (d * Real.pi)) := by gcongr
      _ = 1 / (2 * Real.pi * d * k) := by field_simp
  unfold elemValueIntegral2D
  calc 2 * ((∫ r in Ioc 0 (k / Real.pi), helmholtzBound2D k d r) +
        ∫ r in Ioi (k / Real.pi), helmholtzBound2D k d r)
      ≤ 2 * (1 / Real.pi + 1 / (2 * Real.pi * d * k)) := by linarith
    _ = 2 / Real.pi + 1 / (Real.pi * d * k) := by field_simp

/-- **Elementary bound for `gradientIntegral2D`:**
`gradientIntegral2D k d ≤ 10 k / π + 5 / (π d)`. -/
theorem gradientIntegral2D_le_elem {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    gradientIntegral2D k d ≤ elemGradientIntegral2D k d := by
  have hπ := Real.pi_pos
  have hint := integrable_weight_mul_helmholtzBound2D hk hd
  rw [gradientIntegral2D, integral_univ_eq_two_mul_Ioi hint (fun x => by simp [helmholtzBound2D])]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (k / Real.pi) ∪ Ioi (k / Real.pi) :=
    (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have h1 : ∫ r in Ioc 0 (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r ≤
      5 * k / Real.pi := by
    have hdom : ∫ r in Ioc 0 (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r ≤
        ∫ r in Ioc 0 (k / Real.pi), (5 * k) * helmholtzBound2D k d r := by
      refine setIntegral_mono_on hint.integrableOn
        ((integrable_helmholtzBound2D hk hd.ne').integrableOn.const_mul _)
        measurableSet_Ioc fun r hr => ?_
      have hb0 : 0 ≤ helmholtzBound2D k d r := by unfold helmholtzBound2D; positivity
      rw [abs_of_pos hr.1]
      have hπr : Real.pi * r ≤ k := by
        have := mul_le_mul_of_nonneg_left hr.2 hπ.le
        have h3 : Real.pi * (k / Real.pi) = k := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_right (by linarith) hb0
    refine hdom.trans ?_
    rw [integral_const_mul]
    calc 5 * k * ∫ r in Ioc 0 (k / Real.pi), helmholtzBound2D k d r
        ≤ 5 * k * (1 / Real.pi) :=
          mul_le_mul_of_nonneg_left (integral_Ioc_helmholtzBound2D_le hk hd) (by positivity)
      _ = 5 * k / Real.pi := by ring
  have h2 : ∫ r in Ioi (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r ≤
      5 / (2 * Real.pi * d) := by
    have hdom : ∫ r in Ioi (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r ≤
        ∫ r in Ioi (k / Real.pi), (5 / 2 : ℝ) * Real.exp (-(d * Real.pi) * r) := by
      refine setIntegral_mono_on hint.integrableOn
        ((exp_neg_integrableOn_Ioi (k / Real.pi) (by positivity : 0 < d * Real.pi)).const_mul _)
        measurableSet_Ioi fun r hr => ?_
      have hkr : k < Real.pi * r := by rwa [Set.mem_Ioi, div_lt_iff₀ hπ, mul_comm] at hr
      have hr0 : 0 < r := lt_trans (by positivity) hr
      have hsq : Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.pi * r)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have habs : |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| = 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 :=
        abs_of_nonneg (by nlinarith)
      unfold helmholtzBound2D
      rw [habs, abs_of_pos hd, abs_of_pos hr0]
      have hexp : Real.exp (-d * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
          Real.exp (-(d * Real.pi) * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hratio : (4 * Real.pi * r + k) / (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
          5 / 2 := by
        rw [div_le_div_iff₀ (by linarith) two_pos]
        nlinarith
      calc (4 * Real.pi * r + k) * (Real.exp (-d * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
            (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)))
          = (4 * Real.pi * r + k) / (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) *
            Real.exp (-d * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) := by ring
        _ ≤ (5 / 2) * Real.exp (-(d * Real.pi) * r) :=
            mul_le_mul hratio hexp (Real.exp_pos _).le (by norm_num)
    refine hdom.trans ?_
    rw [integral_const_mul, integral_Ioi_exp_neg_mul (by positivity : 0 < d * Real.pi)]
    have hexp1 : Real.exp (-(d * Real.pi) * (k / Real.pi)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : -(d * Real.pi) * (k / Real.pi) = -(d * k) := by field_simp
        rw [this]; nlinarith)
    calc (5 / 2 : ℝ) * (Real.exp (-(d * Real.pi) * (k / Real.pi)) / (d * Real.pi))
        ≤ (5 / 2 : ℝ) * (1 / (d * Real.pi)) := by gcongr
      _ = 5 / (2 * Real.pi * d) := by field_simp
  unfold elemGradientIntegral2D
  calc 2 * ((∫ r in Ioc 0 (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r) +
        ∫ r in Ioi (k / Real.pi), (4 * Real.pi * |r| + k) * helmholtzBound2D k d r)
      ≤ 2 * (5 * k / Real.pi + 5 / (2 * Real.pi * d)) := by linarith
    _ = 10 * k / Real.pi + 5 / (Real.pi * d) := by field_simp; ring

end AngularIntegrals

/-! ### Section 2: Elementary bound for `radialConst` -/

section RadialConst

/-- **Elementary bound for `BukhgeimRemainderDecay2D.radialConst`**:
`∫ v : ℂ, ((‖v‖² + 1)²)⁻¹ ≤ π²`. -/
theorem radialConst_le_pi_sq : radialConst ≤ Real.pi ^ 2 := by
  have hprod : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have hcomp : Integrable (fun v : ℂ => (1 + v.re ^ 2)⁻¹ * (1 + v.im ^ 2)⁻¹) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  have hmono : radialConst ≤ ∫ v : ℂ, (1 + v.re ^ 2)⁻¹ * (1 + v.im ^ 2)⁻¹ := by
    refine integral_mono integrable_radial_one hcomp fun v => ?_
    have hnorm : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, sq_nonneg (v.re * v.im)]
  refine hmono.trans (le_of_eq ?_)
  have heq : (∫ v : ℂ, (1 + v.re ^ 2)⁻¹ * (1 + v.im ^ 2)⁻¹) =
      ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ :=
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
  rw [heq, Measure.volume_eq_prod,
    integral_prod_mul (f := fun x : ℝ => (1 + x ^ 2)⁻¹) (g := fun y : ℝ => (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, sq]

theorem sqrt_radialConst_le_pi : Real.sqrt radialConst ≤ Real.pi := by
  rw [← Real.sqrt_sq Real.pi_pos.le]
  exact Real.sqrt_le_sqrt radialConst_le_pi_sq

end RadialConst

/-! ### Section 3: Exact disc volumes and indicator `L²` norms -/

section IndicatorNorms

theorem volume_ballX_toReal {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume (ballX ρ)).toReal = Real.pi * ρ ^ 2 := by
  have h := volume_real_closedBall hρ
  rwa [measureReal_def] at h

theorem volume_ballX_toReal_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) = Real.sqrt Real.pi * ρ := by
  rw [volume_ballX_toReal hρ, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq hρ]

theorem measureUnivNNReal_volX_ballX_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt Real.pi * ρ := by
  have h1 : (measureUnivNNReal (volX (ballX ρ)) : ℝ) = (volume (ballX ρ)).toReal := by
    change ((volX (ballX ρ)) univ).toReal = _
    rw [volX, Measure.restrict_apply_univ]
  rw [h1, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, volume_ballX_toReal_rpow hρ]

theorem norm_oneLp_ballX {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖RungeDensity2D.oneLp (ballX_subset ρ)‖ = Real.sqrt Real.pi * ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρpos
  · have hμ0 : volX (ballX 0) = 0 := by
      rw [Measure.measure_univ_eq_zero.symm, volX, Measure.restrict_apply_univ, ballX,
        Metric.closedBall_zero, measure_singleton]
    rw [RungeDensity2D.oneLp, Lp.norm_toLp, hμ0, eLpNorm_measure_zero]
    simp
  · have hμ : volX (ballX ρ) ≠ 0 := by
      intro h0
      have hpos : 0 < volume (ballX ρ) := by
        rw [ballX, EuclideanSpace.volume_closedBall_fin_two]
        positivity
      have hzero : volume (ballX ρ) = 0 := by
        have := congrArg (fun m : Measure R2 => m univ) h0
        simpa [volX, Measure.restrict_apply_univ] using this
      exact hpos.ne' hzero
    rw [RungeDensity2D.oneLp, Lp.norm_toLp,
      eLpNorm_const (c := (1 : ℂ)) (by norm_num) hμ]
    simp only [volX, Measure.restrict_apply_univ, eNorm_one, one_mul, ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, volume_ballX_toReal_rpow hρ]

theorem norm_oneLp_disc {R : ℝ} (hR : 0 ≤ R) :
    ‖BukhgeimCGOWeakPDE2D.oneLp R‖ = Real.sqrt Real.pi * R := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hμ0 : μD 0 = 0 := by
      rw [Measure.measure_univ_eq_zero.symm, μD, disc, Measure.restrict_apply_univ,
        Metric.ball_zero, measure_empty]
    rw [BukhgeimCGOWeakPDE2D.oneLp, Lp.norm_toLp, hμ0, eLpNorm_measure_zero]
    simp
  · have hμ : μD R ≠ 0 := by
      intro h0
      have hpos : 0 < volume (disc R) := by
        rw [disc, Complex.volume_ball]
        have : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hRpos
        have : (0 : ℝ≥0∞) < (NNReal.pi : ℝ≥0∞) := by
          exact_mod_cast (show (0 : ℝ≥0) < NNReal.pi from Real.pi_pos)
        positivity
      have hzero : volume (disc R) = 0 := by
        have := congrArg (fun m : Measure ℂ => m univ) h0
        simpa [μD, Measure.restrict_apply_univ] using this
      exact hpos.ne' hzero
    rw [BukhgeimCGOWeakPDE2D.oneLp, Lp.norm_toLp,
      eLpNorm_const (c := (1 : ℂ)) (by norm_num) hμ]
    simp only [μD, disc, Measure.restrict_apply_univ, Complex.volume_ball, eNorm_one, one_mul,
      ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
      ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR]

end IndicatorNorms

/-! ### Section 4: Elementary bound for `Real.Gamma (1 / 4)` and `‖lsOp2D _ (oneLp _)‖` -/

section LsOpBound

/-- Elementary bound `Real.Gamma (1 / 4) ≤ 8`. -/
theorem gamma_one_fourth_le_eight : Real.Gamma (1 / 4) ≤ 8 := by
  have hrec := Real.Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
  have h54 : Real.Gamma (5 / 4) = (1 / 4) * Real.Gamma (1 / 4) := by
    convert hrec using 2; norm_num
  have hI : Real.Gamma (5 / 4) ≤ 2 := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 4)]
    have hconv := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 4)
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hA : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤ 1 := by
      have hdom : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤
          ∫ _x in Ioc (0 : ℝ) 1, (1 : ℝ) := by
        refine setIntegral_mono_on (hconv.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
        have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
        have h2 : x ^ ((5 / 4 : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one hx.1.le hx.2 (by norm_num)
        nlinarith [Real.exp_pos (-x), Real.rpow_nonneg hx.1.le ((5 / 4 : ℝ) - 1)]
      refine hdom.trans (le_of_eq ?_)
      simp
    have hB : ∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤ 1 := by
      have hint_te : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 1) := by
        have h := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
        refine (h.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
      have hdom : ∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤
          ∫ x in Ioi (1 : ℝ), x * Real.exp (-x) := by
        refine setIntegral_mono_on (hconv.mono_set (Ioi_subset_Ioi zero_le_one))
          hint_te measurableSet_Ioi fun x hx => ?_
        have h1x : (1 : ℝ) ≤ x := hx.out.le
        have hrp : x ^ ((5 / 4 : ℝ) - 1) ≤ x := by
          calc x ^ ((5 / 4 : ℝ) - 1) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
            _ = x := Real.rpow_one x
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le
      have heval : ∫ x in Ioi (1 : ℝ), x * Real.exp (-x) = 2 * Real.exp (-1) := by
        have hderiv : ∀ x ∈ Ici (1 : ℝ),
            HasDerivAt (fun t : ℝ => -((t + 1) * Real.exp (-t))) (x * Real.exp (-x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
          have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          convert (h1.fun_mul h2).neg using 1
          ring
        have htend : Tendsto (fun t : ℝ => -((t + 1) * Real.exp (-t))) atTop (𝓝 0) := by
          have hp := (Polynomial.X + 1 : Polynomial ℝ).tendsto_div_exp_atTop
          have hcomp : Tendsto (fun t : ℝ => (t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
            refine hp.congr fun t => ?_
            simp [Real.exp_neg, div_eq_mul_inv]
          simpa using hcomp.neg
        rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_te htend]
        ring
      have hexp2 : 2 * Real.exp (-1) ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
        exact h2e
      linarith
    linarith
  linarith

/-- Elementary upper bound for `hankelSmallConst (1 / 4)`. -/
def elemHankelQuarter : ℝ :=
  Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) * 8 / Real.sqrt Real.pi

theorem elemHankelQuarter_nonneg : 0 ≤ elemHankelQuarter := by
  have := Real.pi_pos; unfold elemHankelQuarter; positivity

theorem hankelSmallConst_quarter_le : hankelSmallConst (1 / 4) ≤ elemHankelQuarter := by
  have := Real.pi_pos
  unfold hankelSmallConst elemHankelQuarter
  rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num]
  have hg := gamma_one_fourth_le_eight
  gcongr

/-- Elementary upper bound for `greenL2Mass k ρ` (in `ℝ`). -/
def elemGreenL2Mass2D (k ρ : ℝ) : ℝ :=
  (1 / 4 * elemHankelQuarter * k ^ (-(1 / 4 : ℝ))) ^ 2 *
    (8 * (2 * ρ + 1) * Real.sqrt (2 * ρ + 1))

theorem elemGreenL2Mass2D_nonneg {k ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ elemGreenL2Mass2D k ρ := by
  have := elemHankelQuarter_nonneg
  unfold elemGreenL2Mass2D; positivity

/-- On `[-R', R']`, `∫⁻ x, ofReal (|x|^{-1/2}) = ofReal (4 √R')`. -/
theorem setLIntegral_abs_rpow_neg_half {R' : ℝ} (hR' : 0 ≤ R') :
    ∫⁻ x in Icc (-R') R', ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (4 * Real.sqrt R') := by
  have hL0 : IntervalIntegrable (fun x : ℝ => (-x) ^ (-(1 / 2 : ℝ))) volume (-R') 0 := by
    have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume R' 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 := h0.comp_mul_left (c := (-1 : ℝ))
    rw [show R' / (-1 : ℝ) = -R' by ring, zero_div] at h1
    simpa using h1
  have hR0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 R' :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hL : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) volume (-R') 0 := by
    refine hL0.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    dsimp only
    rw [abs_of_nonpos hx.2]
  have hR : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) volume 0 R' := by
    refine hR0.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hR'] at hx
    dsimp only
    rw [abs_of_nonneg hx.1.le]
  have hint : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-R') R') := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hL.trans hR
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg x) _)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hL hR]
  have hvalL : ∫ x in (-R')..(0 : ℝ), |x| ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt R' := by
    have hcongr : ∫ x in (-R')..(0 : ℝ), |x| ^ (-(1 / 2 : ℝ)) =
        ∫ x in (-R')..(0 : ℝ), (-x) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [abs_of_nonpos hx.2]
    rw [hcongr, intervalIntegral.integral_comp_neg (fun u : ℝ => u ^ (-(1 / 2 : ℝ))), neg_zero,
      neg_neg, intervalIntegral.integral_of_le hR', integral_Ioc_rpow_neg_half hR']
  have hvalR : ∫ x in (0 : ℝ)..R', |x| ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt R' := by
    have hcongr : ∫ x in (0 : ℝ)..R', |x| ^ (-(1 / 2 : ℝ)) =
        ∫ x in (0 : ℝ)..R', x ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le hR'] at hx
      rw [abs_of_nonneg hx.1.le]
    rw [hcongr, intervalIntegral.integral_of_le hR', integral_Ioc_rpow_neg_half hR']
  linarith

/-- Elementary upper bound for `∫⁻ z in ball 0 R', ofReal (‖z‖^{-1/2})` on `ℝ²`. -/
theorem lintegral_ball_norm_rpow_neg_half_le {R' : ℝ} (hR' : 0 ≤ R') :
    ∫⁻ z in Metric.ball (0 : R2) R', ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ))) ≤
      ENNReal.ofReal (8 * R' * Real.sqrt R') := by
  -- Transport from `R2` to `ℂ` via the linear isometry `toR2`
  have htoR2 : (∫⁻ z in Metric.ball (0 : R2) R', ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ)))) =
      ∫⁻ z in Metric.ball (0 : ℂ) R', ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ))) := by
    have hpre : toR2 ⁻¹' Metric.ball (0 : R2) R' = Metric.ball (0 : ℂ) R' := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    rw [← measurePreserving_toR2.setLIntegral_comp_preimage_emb
      toR2.toHomeomorph.measurableEmbedding, hpre]
    refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
    rw [norm_toR2]
  rw [htoR2]
  -- Transport to `ℝ × ℝ` via `Complex.measurableEquivRealProd`
  set e := Complex.measurableEquivRealProd
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hbox : Metric.ball (0 : ℂ) R' ⊆ e ⁻¹' (Icc (-R') R' ×ˢ Icc (-R') R') := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : |z.re| ≤ R' := (Complex.abs_re_le_norm z).trans hz.le
    have h2 : |z.im| ≤ R' := (Complex.abs_im_le_norm z).trans hz.le
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hzero : volume {z : ℂ | z.re = 0} = 0 := by
    have hset : {z : ℂ | z.re = 0} = e ⁻¹' (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
      ext z; simp [e]
    have hms : MeasurableSet (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
      (measurableSet_singleton 0).prod MeasurableSet.univ
    rw [hset, hmp.measure_preimage hms.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z.re ≠ 0 := by
    rw [ae_iff]; simpa using hzero
  have hmono : (∫⁻ z in Metric.ball (0 : ℂ) R', ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ)))) ≤
      ∫⁻ z in e ⁻¹' (Icc (-R') R' ×ˢ Icc (-R') R'), ENNReal.ofReal (|z.re| ^ (-(1 / 2 : ℝ))) := by
    refine (lintegral_mono_set hbox).trans' ?_
    refine setLIntegral_mono_ae' measurableSet_ball ?_
    filter_upwards [hae] with z hzne _
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hzne) (Complex.abs_re_le_norm z) (by norm_num)
  refine hmono.trans (le_of_eq ?_)
  have htr : (∫⁻ z in e ⁻¹' (Icc (-R') R' ×ˢ Icc (-R') R'),
        ENNReal.ofReal (|z.re| ^ (-(1 / 2 : ℝ)))) =
      ∫⁻ p in Icc (-R') R' ×ˢ Icc (-R') R', ENNReal.ofReal (|p.1| ^ (-(1 / 2 : ℝ))) := by
    exact hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| ^ (-(1 / 2 : ℝ))))
      (Icc (-R') R' ×ˢ Icc (-R') R')
  rw [htr, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by measurability)]
  dsimp only
  rw [lintegral_congr fun _ => lintegral_const _,
    lintegral_mul_const _ (by measurability), Measure.restrict_apply_univ,
    Real.volume_Icc, show R' - -R' = 2 * R' by ring, setLIntegral_abs_rpow_neg_half hR',
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Elementary upper bound for `greenL2Mass k ρ`. -/
theorem greenL2Mass_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ) :
    greenL2Mass k ρ ≤ ENNReal.ofReal (elemGreenL2Mass2D k ρ) := by
  have hR' : 0 ≤ 2 * ρ + 1 := by linarith
  set C := (1 / 4 * elemHankelQuarter * k ^ (-(1 / 4 : ℝ))) ^ 2 with hCdef
  have hC0 : 0 ≤ C := sq_nonneg _
  have hpt : ∀ z : R2, ‖green2D k z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal C * ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (norm_green2D_sq_le_rpow hk z).trans ?_
    have hH : 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) ≤
        1 / 4 * elemHankelQuarter * k ^ (-(1 / 4 : ℝ)) := by
      have hle := hankelSmallConst_quarter_le
      gcongr
    have hH0 : 0 ≤ 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) := by
      have := hankelSmallConst_nonneg (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH0 hH 2)
      (Real.rpow_nonneg (norm_nonneg z) _)
  unfold greenL2Mass
  calc ∫⁻ z in Metric.ball (0 : R2) (2 * ρ + 1), ‖green2D k z‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ z in Metric.ball (0 : R2) (2 * ρ + 1),
          ENNReal.ofReal C * ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal C *
          ∫⁻ z in Metric.ball (0 : R2) (2 * ρ + 1), ENNReal.ofReal (‖z‖ ^ (-(1 / 2 : ℝ))) :=
        lintegral_const_mul _ (by measurability)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (8 * (2 * ρ + 1) * Real.sqrt (2 * ρ + 1)) := by
        have := lintegral_ball_norm_rpow_neg_half_le hR'
        gcongr
    _ = ENNReal.ofReal (elemGreenL2Mass2D k ρ) := by
        rw [← ENNReal.ofReal_mul hC0, elemGreenL2Mass2D]

/-- Elementary upper bound for `‖lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (oneLp _)‖`. -/
def elemLsOpOneBound2D (k ρ : ℝ) : ℝ :=
  k ^ 2 * Real.sqrt (elemGreenL2Mass2D k ρ) * (Real.sqrt Real.pi * ρ)

theorem elemLsOpOneBound2D_nonneg {k ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ elemLsOpOneBound2D k ρ := by
  have := Real.pi_pos; unfold elemLsOpOneBound2D; positivity

/-- **Elementary upper bound on `‖V_k(1)‖`** on `L²(D_ρ)`. -/
theorem norm_lsOp2D_oneLp_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ) :
    ‖lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (RungeDensity2D.oneLp (ballX_subset ρ))‖ ≤ elemLsOpOneBound2D k ρ := by
  refine (norm_lsOp2D_le hk (measurableSet_ballX ρ) (ballX_subset ρ) _).trans ?_
  set K := lsKernel2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
    (RungeDensity2D.oneLp (ballX_subset ρ))
  have hsq : ‖K‖ ^ 2 ≤ (elemLsOpOneBound2D k ρ) ^ 2 := by
    have heLp : ‖K‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((elemLsOpOneBound2D k ρ) ^ 2) := by
      have hmem := memLp_lsKernelFun hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (RungeDensity2D.oneLp (ballX_subset ρ))
      have h1 : ‖K‖ₑ ^ (2 : ℝ) =
          ∫⁻ p, ‖lsKernelFun k (RungeDensity2D.oneLp (ballX_subset ρ)) p‖ₑ ^ (2 : ℝ)
            ∂(volX (ballX ρ)).prod (volX (ballX ρ)) := by
        rw [Lp.eNorm_def]
        dsimp only [K, lsKernel2D]
        rw [eLpNorm_congr_ae hmem.coeFn_toLp,
          LippmannSchwingerFredholm2D.eLpNorm_two_rpow_eq (aestronglyMeasurable_lsKernelFun _)]
      rw [h1]
      refine (lintegral_lsKernelFun_le hk (measurableSet_ballX ρ) (ballX_subset ρ) _).trans ?_
      have hk4 : ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (k ^ 4) := by
        rw [ENNReal.rpow_two, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k),
          ← ENNReal.ofReal_pow (sq_nonneg k)]
        congr 1; ring
      have hone : (∫⁻ y, ‖(RungeDensity2D.oneLp (ballX_subset ρ) : R2 → ℂ) y‖ₑ ^ (2 : ℝ)
          ∂volX (ballX ρ)) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
        have hae := oneLp_ae_eq (ballX_subset ρ)
        have hcongr : (∫⁻ y, ‖(RungeDensity2D.oneLp (ballX_subset ρ) : R2 → ℂ) y‖ₑ ^ (2 : ℝ)
            ∂volX (ballX ρ)) = ∫⁻ _y, (1 : ℝ≥0∞) ∂volX (ballX ρ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          rw [hy]; simp
        rw [hcongr, lintegral_const, one_mul, volX, Measure.restrict_apply_univ,
          ← volume_ballX_toReal hρ, ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)]
      rw [hk4, hone]
      have hG := greenL2Mass_le_elem hk hρ
      have hstep : ENNReal.ofReal (k ^ 4) * greenL2Mass k ρ * ENNReal.ofReal (Real.pi * ρ ^ 2) ≤
          ENNReal.ofReal (k ^ 4) * ENNReal.ofReal (elemGreenL2Mass2D k ρ) *
            ENNReal.ofReal (Real.pi * ρ ^ 2) := by gcongr
      refine hstep.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (elemGreenL2Mass2D_nonneg hρ))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      unfold elemLsOpOneBound2D
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (elemGreenL2Mass2D_nonneg hρ),
        Real.sq_sqrt Real.pi_pos.le]
      ring
    rw [ENNReal.rpow_two] at heLp
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
    rw [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_ofReal (sq_nonneg _)] at htoReal
    exact htoReal
  exact le_of_sq_le_sq hsq (elemLsOpOneBound2D_nonneg hρ)

end LsOpBound

/-! ### Section 5: Elementary Bukhgeim constants (eliminating `radialConst`) -/

section ElemBukhgeim

/-- Elementary replacement for `BukhgeimLipschitzDecay2D.decayConst` (with `√radialConst ≤ π`). -/
def elemDecayConst (ρ M M' : ℝ) : ℝ :=
  M / 4 * (Real.sqrt Real.pi * ρ) + Real.sqrt (24 * ρ) * M * Real.pi +
    4 * ρ * M * (Real.sqrt Real.pi * ρ) +
    2 * ρ * (M' * (Real.sqrt Real.pi * ρ) / 2 + M * Real.pi)

/-- Elementary replacement for `BukhgeimUniformConstants2D.stepConst`. -/
def elemStepConst (ρ C M : ℝ) : ℝ := elemDecayConst ρ (M + 1) C

/-- Elementary replacement for `BukhgeimUniformConstants2D.remConst`. -/
def elemRemConst (ρ C M : ℝ) : ℝ :=
  8 * ρ * elemStepConst ρ C M + elemStepConst ρ C M +
    4 * ρ * M * (8 * ρ * elemStepConst ρ C M)

/-- Elementary replacement for `BukhgeimUniformConstants2D.pairConst`. -/
def elemPairConst (ρ C M : ℝ) : ℝ :=
  elemDecayConst ρ (M + M + 1) (C + C) * elemRemConst ρ C M +
    elemDecayConst ρ (M + M + 1) (C + C) * elemRemConst ρ C M +
    (M + M) * elemRemConst ρ C M * elemRemConst ρ C M

/-- Elementary replacement for `BukhgeimExplicitThreshold2D.thresholdConst`. -/
def elemThresholdConst (ρ : ℝ) : ℝ :=
  16 * ρ + 4 * ρ ^ 3 +
    elemDecayConst ρ (ρ / Real.sqrt Real.pi + 1) ((2 * ρ + 4) / Real.sqrt Real.pi)

/-- Elementary replacement for `BukhgeimExplicitThreshold2D.cgoThreshold`. -/
def elemCgoThreshold (ρ M : ℝ) : ℝ := max 1 ((2 * elemThresholdConst ρ * M) ^ 11)

/-- Elementary replacement for `cutPotBound k M = k² (1 + M)`. -/
def elemCutPotBound (k M : ℝ) : ℝ := k ^ 2 * (1 + M)

/-- Elementary replacement for `linCutLip k L M = k² L + k² (1 + M)`. -/
def elemLinCutLip (k L M : ℝ) : ℝ := k ^ 2 * L + elemCutPotBound k M

/-- Elementary replacement for `noisyThreshold2D k ρ M`. -/
def elemNoisyThreshold2D (k ρ M : ℝ) : ℝ :=
  elemCgoThreshold (ρ + 3) (elemCutPotBound k M)

/-- Elementary replacement for `explicitPairD2D k ρ L M`. -/
def elemPairD2D (k ρ L M : ℝ) : ℝ :=
  elemPairConst (ρ + 3) (elemLinCutLip k L M) (elemCutPotBound k M)

/-- Elementary replacement for `explicitPairK2D k ρ L M`. -/
def elemPairK2D (k ρ L M : ℝ) : ℝ :=
  64 * Real.pi * (ρ + 3) ^ 3 * (2 * elemLinCutLip k L M) ^ 2 / Real.sqrt (2 / Real.pi)

theorem elemDecayConst_nonneg {ρ M M' : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    0 ≤ elemDecayConst ρ M M' := by
  have := Real.pi_pos; unfold elemDecayConst; positivity

theorem decayConst_le_elem {ρ M M' : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    decayConst ρ M M' ≤ elemDecayConst ρ M M' := by
  have hrad := sqrt_radialConst_le_pi
  unfold decayConst elemDecayConst
  have h1 : Real.sqrt (24 * ρ) * M * Real.sqrt radialConst ≤ Real.sqrt (24 * ρ) * M * Real.pi :=
    mul_le_mul_of_nonneg_left hrad (by positivity)
  have h2 : M * Real.sqrt radialConst ≤ M * Real.pi := mul_le_mul_of_nonneg_left hrad hM
  nlinarith

theorem stepConst_le_elem {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    stepConst ρ C M ≤ elemStepConst ρ C M :=
  decayConst_le_elem hρ (by linarith)

theorem remConst_le_elem {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    remConst ρ C M ≤ elemRemConst ρ C M := by
  have h := stepConst_le_elem hρ C hM
  unfold remConst elemRemConst
  have h1 : 8 * ρ * stepConst ρ C M ≤ 8 * ρ * elemStepConst ρ C M :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : 4 * ρ * M * (8 * ρ * stepConst ρ C M) ≤ 4 * ρ * M * (8 * ρ * elemStepConst ρ C M) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

theorem pairConst_le_elem {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    pairConst ρ C M ≤ elemPairConst ρ C M := by
  have hd := decayConst_le_elem hρ (M := M + M + 1) (M' := ((C + C : ℝ≥0) : ℝ)) (by linarith)
  have hr := remConst_le_elem hρ C hM
  have hd0 : 0 ≤ decayConst ρ (M + M + 1) ((C + C : ℝ≥0) : ℝ) :=
    decayConst_nonneg hρ (by linarith) (by positivity)
  have hr0 : 0 ≤ remConst ρ C M := remConst_nonneg hρ C hM
  have hed0 : 0 ≤ elemDecayConst ρ (M + M + 1) (C + C) :=
    elemDecayConst_nonneg hρ (by linarith) (by positivity)
  have her0 : 0 ≤ elemRemConst ρ C M := hr0.trans hr
  rw [NNReal.coe_add] at hd hd0
  unfold pairConst elemPairConst
  have h1 := mul_le_mul hd hr hr0 hed0
  have h2 : (M + M) * remConst ρ C M * remConst ρ C M ≤
      (M + M) * elemRemConst ρ C M * elemRemConst ρ C M := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hr (by linarith)) hr hr0 (by positivity)
  linarith

theorem thresholdConst_le_elem {ρ : ℝ} (hρ : 0 ≤ ρ) :
    thresholdConst ρ ≤ elemThresholdConst ρ := by
  have := Real.pi_pos
  unfold thresholdConst elemThresholdConst
  have h := decayConst_le_elem hρ (M := ρ / Real.sqrt Real.pi + 1)
    (M' := (2 * ρ + 4) / Real.sqrt Real.pi) (by positivity)
  linarith

theorem coe_cutPotBound {k : ℝ} (hk : 0 ≤ k) (M : ℝ≥0) :
    ((cutPotBound k M : ℝ≥0) : ℝ) = elemCutPotBound k M := by
  unfold cutPotBound elemCutPotBound
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hk]

theorem coe_linCutLip {k : ℝ} (hk : 0 ≤ k) (L M : ℝ≥0) :
    ((linCutLip k L M : ℝ≥0) : ℝ) = elemLinCutLip k L M := by
  unfold linCutLip elemLinCutLip
  simp only [NNReal.coe_add, NNReal.coe_mul, one_mul, coe_nnNorm, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hk, coe_cutPotBound hk M]

theorem noisyThreshold2D_le_elem {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (M : ℝ≥0) :
    noisyThreshold2D k ρ M ≤ elemNoisyThreshold2D k ρ M := by
  unfold noisyThreshold2D elemNoisyThreshold2D cgoThreshold elemCgoThreshold
  rw [show ρ + 1 + 2 = ρ + 3 by ring, coe_cutPotBound hk M]
  refine max_le_max_left 1 ?_
  have ht := thresholdConst_le_elem (show 0 ≤ ρ + 3 by linarith)
  have ht0 := thresholdConst_nonneg (show 0 ≤ ρ + 3 by linarith)
  have hM0 : 0 ≤ elemCutPotBound k M := by unfold elemCutPotBound; positivity
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 11

theorem explicitPairD2D_le_elem {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (L M : ℝ≥0) :
    explicitPairD2D k ρ L M ≤ elemPairD2D k ρ L M := by
  unfold explicitPairD2D elemPairD2D
  rw [show ρ + 1 + 2 = ρ + 3 by ring, ← coe_linCutLip hk L M, ← coe_cutPotBound hk M]
  exact pairConst_le_elem (by linarith) _ (cutPotBound k M).2

theorem explicitPairK2D_eq_elem {k ρ : ℝ} (hk : 0 ≤ k) (L M : ℝ≥0) :
    explicitPairK2D k ρ L M = elemPairK2D k ρ L M := by
  unfold explicitPairK2D elemPairK2D
  rw [show ρ + 1 + 2 = ρ + 3 by ring, NNReal.coe_add, coe_linCutLip hk L M]
  ring

theorem elemPairD2D_nonneg {k ρ L M : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ elemPairD2D k ρ L M := by
  have h1 : 0 ≤ elemCutPotBound k M := by unfold elemCutPotBound; positivity
  have h2 : 0 ≤ elemLinCutLip k L M := by unfold elemLinCutLip; positivity
  have hs : 0 ≤ elemStepConst (ρ + 3) (elemLinCutLip k L M) (elemCutPotBound k M) :=
    elemDecayConst_nonneg (by linarith) (by linarith) h2
  have hr : 0 ≤ elemRemConst (ρ + 3) (elemLinCutLip k L M) (elemCutPotBound k M) := by
    unfold elemRemConst; positivity
  have hd : 0 ≤ elemDecayConst (ρ + 3) (elemCutPotBound k M + elemCutPotBound k M + 1)
      (elemLinCutLip k L M + elemLinCutLip k L M) :=
    elemDecayConst_nonneg (by linarith) (by linarith) (by linarith)
  unfold elemPairD2D elemPairConst; positivity

theorem elemPairK2D_nonneg {k ρ L M : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ elemPairK2D k ρ L M := by
  have := Real.pi_pos; unfold elemPairK2D; positivity

end ElemBukhgeim

/-! ### Section 6: 100% Elementary 2D Resolvent Bound -/

section ElemResolvent

/-- Elementary upper bound for `mainCoef2D`. -/
def elemMainCoef2D (k R : ℝ) : ℝ :=
  4 * elemShellM₁2D R * elemGradientIntegral2D k (1 / 4) +
    elemValueIntegral2D k (1 / 4) * elemShellM₂2D R

/-- Elementary upper bound for `tailCoef2D`. -/
def elemTailCoef2D (k R : ℝ) : ℝ :=
  4 * elemShellM₁2D R * elemGradientIntegral2D k (1 / 8) +
    elemValueIntegral2D k (1 / 8) * elemShellM₂2D R

/-- Elementary upper bound for `tailZ2D`. -/
def elemTailZ2D (k R M : ℝ) : ℝ :=
  hahnerConst2D k M R * (4 * (R + 1 / 2)) * elemTailCoef2D k R * massBar2D k M R

/-- Elementary upper bound for `cutK2D`. -/
def elemCutK2D (k R M : ℝ) : ℝ :=
  max (k / Real.pi) (8 / Real.pi * Real.log (2 * elemTailZ2D k R M + 1))

/-- Elementary upper bound for `cutL2D`. -/
def elemCutL2D (k R M : ℝ) : ℝ :=
  Real.log (1 + 4 * Real.pi * elemCutK2D k R M / k)

/-- Elementary upper bound for `cutP2D`. -/
def elemCutP2D (k R M : ℝ) : ℝ :=
  massBar2D k M R * Real.exp (2 * k * R * Real.exp (2 * elemCutL2D k R M))

/-- Elementary upper bound for `mainE₀2D`. -/
def elemMainE₀2D (k R M : ℝ) : ℝ :=
  4 * hahnerConst2D k M R * (R + 1 / 2) * elemMainCoef2D k R * elemCutP2D k R M ^ (1 / 2 : ℝ) *
    (Real.sqrt (8 * Real.pi * k) ^ (1 / 2 : ℝ) * energyConst2D k M R ^ (1 / 8 : ℝ))

/-- Elementary upper bound for `totalC₀2D`. -/
def elemTotalC₀2D (k R M : ℝ) : ℝ :=
  1 + 2 * hahnerConst2D k M R * k ^ 2 * M + elemMainE₀2D k R M

/-- **100% elementary closed-form 2D resolvent bound** `Λ_elem(k, R, M) = (2 C₀_elem)⁸`:
no `⨆`, no `∫`, no `ContDiffBump`, no proof arguments. -/
def elemResolventBound2D (k R M : ℝ) : ℝ := (2 * elemTotalC₀2D k R M) ^ 8

theorem elemMainCoef2D_nonneg {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 ≤ elemMainCoef2D k R := by
  have := elemShellM₁2D_nonneg hR
  have := elemShellM₂2D_nonneg hR
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  unfold elemMainCoef2D; positivity

theorem elemTailCoef2D_nonneg {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 ≤ elemTailCoef2D k R := by
  have := elemShellM₁2D_nonneg hR
  have := elemShellM₂2D_nonneg hR
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold elemTailCoef2D; positivity

theorem mainCoef2D_le_elem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    mainCoef2D k hR ≤ elemMainCoef2D k R := by
  have hM1 := shellM₁2D_le_elem hR
  have hM2 := shellM₂2D_le_elem hR
  have hG := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hV := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hM10 := shellM₁2D_nonneg hR
  have hM20 := shellM₂2D_nonneg hR
  have hG0 := gradientIntegral2D_nonneg hk.le (1 / 4)
  have hV0 := valueIntegral2D_nonneg k (1 / 4)
  have heM1 := elemShellM₁2D_nonneg hR
  have heV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  unfold mainCoef2D elemMainCoef2D
  gcongr

theorem tailCoef2D_le_elem {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    tailCoef2D k hR ≤ elemTailCoef2D k R := by
  have hM1 := shellM₁2D_le_elem hR
  have hM2 := shellM₂2D_le_elem hR
  have hG := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hV := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hM10 := shellM₁2D_nonneg hR
  have hM20 := shellM₂2D_nonneg hR
  have hG0 := gradientIntegral2D_nonneg hk.le (1 / 8)
  have hV0 := valueIntegral2D_nonneg k (1 / 8)
  have heM1 := elemShellM₁2D_nonneg hR
  have heV := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold tailCoef2D elemTailCoef2D
  rw [show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num]
  gcongr

theorem totalC₀2D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    totalC₀2D k hR M ≤ elemTotalC₀2D k R M := by
  have hπ := Real.pi_pos
  have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
  have hS := massBar2D_nonneg hk hM R
  have hE := energyConst2D_nonneg hk hM R
  have htc : tailCoef2D k hR ≤ elemTailCoef2D k R := tailCoef2D_le_elem hk hR
  have hmc : mainCoef2D k hR ≤ elemMainCoef2D k R := mainCoef2D_le_elem hk hR
  have hemc : 0 ≤ elemMainCoef2D k R := elemMainCoef2D_nonneg hk hR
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
  have hZ : tailZ2D k hR M ≤ elemTailZ2D k R M := by
    unfold tailZ2D elemTailZ2D; gcongr
  have hZ0 : 0 ≤ tailZ2D k hR M := by
    unfold tailZ2D; positivity
  have hK : cutK2D k hR M ≤ elemCutK2D k R M := by
    unfold cutK2D elemCutK2D
    refine max_le_max_left _ ?_
    gcongr
  have hK0 : 0 ≤ cutK2D k hR M := le_trans (by positivity) (le_max_left _ _)
  have hL : cutL2D k hR M ≤ elemCutL2D k R M := by
    unfold cutL2D elemCutL2D
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hP : cutP2D k hR M ≤ elemCutP2D k R M := by
    unfold cutP2D elemCutP2D
    gcongr
  have hP0 : 0 ≤ cutP2D k hR M := by unfold cutP2D; positivity
  have hE0 : mainE₀2D k hR M ≤ elemMainE₀2D k R M := by
    unfold mainE₀2D elemMainE₀2D
    gcongr
  unfold totalC₀2D elemTotalC₀2D
  linarith

theorem one_le_elemTotalC₀2D {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    1 ≤ elemTotalC₀2D k R M := by
  have hH := (hahnerConst2D_pos (k := k) (M := M) R).le
  have hmc := elemMainCoef2D_nonneg hk hR
  have hS := massBar2D_nonneg hk hM R
  have hE := energyConst2D_nonneg hk hM R
  have hP0 : 0 ≤ elemCutP2D k R M := by unfold elemCutP2D; positivity
  have hE0 : 0 ≤ elemMainE₀2D k R M := by unfold elemMainE₀2D; positivity
  have hmid : 0 ≤ 2 * hahnerConst2D k M R * k ^ 2 * M := by positivity
  unfold elemTotalC₀2D; linarith

theorem elemResolventBound2D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemResolventBound2D k R M := by
  have h1 := one_le_elemTotalC₀2D hk hR hM
  unfold elemResolventBound2D; positivity

/-- `explicitResolventBound2D k hR M ≤ elemResolventBound2D k R M`. -/
theorem explicitResolventBound2D_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    explicitResolventBound2D k hR M ≤ elemResolventBound2D k R M := by
  have hC := totalC₀2D_le_elem hk hR hM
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
    refine min_eq_right ?_
    refine pow_le_one₀ (by positivity) ?_
    rw [inv_le_one_iff₀]; right; linarith
  rw [explicitResolventBound2D, hlow, inv_pow, inv_inv]
  unfold elemResolventBound2D
  exact pow_le_pow_left₀ (by linarith) (by linarith) 8

/-- **Elementary 2D explicit resolvent bound for passive media:**
`‖(1 - V_k(η))⁻¹‖ ≤ elemResolventBound2D k R M`. -/
theorem norm_lsResolvent2D_le_elem {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (hR : 0 < R) (η : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hηM : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hηp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ ≤ elemResolventBound2D k R M :=
  (norm_lsResolvent2D_le_explicit hk hX hXsub hR η hM hηM hηp).trans
    (explicitResolventBound2D_le_elem hk hR hM)

end ElemResolvent

/-! ### Section 7: 100% Elementary Full-Aperture 2D Noisy Log Stability -/

section ElemFullAperture

/-- Elementary upper bound for `unifSourceMass2D`. -/
def elemSourceMass2D (k ρ M Λ : ℝ) : ℝ :=
  Real.sqrt Real.pi * ρ * (1 + M * Λ * elemLsOpOneBound2D k ρ)

/-- Elementary upper bound for `innerMass2D`. -/
def elemInnerMass2D (k ρ M Λ : ℝ) : ℝ :=
  elemSourceMass2D k ρ M Λ * (2 * M * (Λ * (Real.sqrt Real.pi * ρ)))

/-- Elementary upper bound for `pairPre2D`. -/
def elemPairPre2D (k ρ : ℝ) : ℝ :=
  (4 * elemShellM₁2D ρ * (elemGradientIntegral2D k (1 / 4) + elemGradientIntegral2D k (1 / 8)) +
    elemShellM₂2D ρ * (elemValueIntegral2D k (1 / 4) + elemValueIntegral2D k (1 / 8))) *
    Real.exp (1 / 4 * k / 8)

/-- Elementary upper bound for `rateQ`. -/
def elemRateQ2D (k ρ M Λ : ℝ) : ℝ :=
  Real.log ((Real.sqrt Real.pi * (ρ + 3) * (2 * (Real.sqrt Real.pi * (ρ + 3))) + 1) *
    max 1 (elemInnerMass2D k ρ M Λ) * (elemPairPre2D k ρ + 1))

/-- Elementary upper bound for `rateB₀`. -/
def elemRateB₀2D (k ρ M Λ : ℝ) : ℝ :=
  Real.sqrt Real.pi * (ρ + 3) * (2 * (Real.sqrt Real.pi * (ρ + 3))) *
    max 1 (elemSourceMass2D k ρ M Λ * (2 * M * (2 * (Real.sqrt Real.pi * (ρ + 3))))) *
    elemPairPre2D k ρ

/-- Elementary upper bound for `rateY₀`. -/
def elemRateY₀2D (k ρ M Λ T : ℝ) : ℝ :=
  max (max (max (max 1 (T / rateGamma k ρ)) (25 * rateA k ρ ^ 2))
    (2 * ((3 * (ρ + 3)) ^ 2 * rateGamma k ρ + elemRateQ2D k ρ M Λ) / rateC k ρ (1 / 4)))
    (50 * rateA k ρ ^ 2 / rateC k ρ (1 / 4))

/-- Elementary upper bound for `rateLogThreshold`. -/
def elemRateLogThreshold2D (k ρ M Λ T : ℝ) : ℝ :=
  max (2 * elemRateY₀2D k ρ M Λ T ^ 4)
    (2 * |Real.log (Real.sqrt (8 * Real.pi * k) / k ^ 2)|) + 1

/-- Elementary upper bound for `rateCtot`. -/
def elemRateCtot2D (k ρ M Λ D K : ℝ) : ℝ :=
  48 * (ρ + 3) ^ 2 * k ^ 4 * elemRateB₀2D k ρ M Λ ^ 2 /
      (Real.pi ^ 2 * (2 * (3 * (ρ + 3)) ^ 2) ^ 3) +
    64 * (ρ + 3) ^ 2 * D ^ 2 / Real.pi ^ 2 + K

/-- **100% elementary closed-form 2D full-aperture noise threshold** `δ₀_elem(k, ρ, M)`. -/
def elemNoiseLevel2D (k ρ M : ℝ) : ℝ :=
  Real.exp (-elemRateLogThreshold2D k ρ M (elemResolventBound2D k ρ M)
    (elemNoisyThreshold2D k ρ M))

/-- **100% elementary closed-form 2D full-aperture stability constant** `C_elem(k, ρ, L, M)`. -/
def elemStabilityConst2D (k ρ L M : ℝ) : ℝ :=
  elemRateCtot2D k ρ M (elemResolventBound2D k ρ M) (elemPairD2D k ρ L M)
    (elemPairK2D k ρ L M) * rateGamma k ρ ^ (-(2 / 11 : ℝ)) * (2 : ℝ) ^ (1 / 22 : ℝ) / k ^ 4

theorem elemPairPre2D_nonneg {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) : 0 ≤ elemPairPre2D k ρ := by
  have := elemShellM₁2D_nonneg hρ
  have := elemShellM₂2D_nonneg hρ
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have := elemGradientIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 4)
  have := elemValueIntegral2D_nonneg hk (by norm_num : (0 : ℝ) < 1 / 8)
  unfold elemPairPre2D; positivity

theorem elemNoiseLevel2D_pos (k ρ M : ℝ) : 0 < elemNoiseLevel2D k ρ M := Real.exp_pos _

theorem elemNoiseLevel2D_lt_one (k ρ M : ℝ) : elemNoiseLevel2D k ρ M < 1 := by
  have hpos : 0 < elemRateLogThreshold2D k ρ M (elemResolventBound2D k ρ M)
      (elemNoisyThreshold2D k ρ M) := by
    unfold elemRateLogThreshold2D
    have : 0 ≤ max (2 * elemRateY₀2D k ρ M (elemResolventBound2D k ρ M)
        (elemNoisyThreshold2D k ρ M) ^ 4)
        (2 * |Real.log (Real.sqrt (8 * Real.pi * k) / k ^ 2)|) :=
      le_max_of_le_right (by positivity)
    linarith
  exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero

theorem elemStabilityConst2D_nonneg {k ρ L M : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) : 0 ≤ elemStabilityConst2D k ρ L M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound2D_pos hk hρ hM).le
  have hP := elemPairPre2D_nonneg hk hρ
  have hB0 : 0 ≤ elemRateB₀2D k ρ M (elemResolventBound2D k ρ M) := by
    have hmax : (0 : ℝ) ≤ max 1 (elemSourceMass2D k ρ M (elemResolventBound2D k ρ M) *
        (2 * M * (2 * (Real.sqrt Real.pi * (ρ + 3))))) := le_trans zero_le_one (le_max_left _ _)
    unfold elemRateB₀2D; positivity
  have hD := elemPairD2D_nonneg (k := k) hρ.le hL hM
  have hK := elemPairK2D_nonneg (k := k) (L := L) (M := M) hρ.le
  have hCtot : 0 ≤ elemRateCtot2D k ρ M (elemResolventBound2D k ρ M)
      (elemPairD2D k ρ L M) (elemPairK2D k ρ L M) := by
    unfold elemRateCtot2D; positivity
  have hγ := rateGamma_pos hk hρ
  unfold elemStabilityConst2D; positivity

theorem unifSourceMass2D_le_elem {k ρ M Λ Λ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Λ') :
    unifSourceMass2D hk ρ M Λ ≤ elemSourceMass2D k ρ M Λ' := by
  have hπ := Real.pi_pos
  have hΛ' : 0 ≤ Λ' := hΛ0.trans hΛ
  unfold unifSourceMass2D elemSourceMass2D
  rw [norm_oneLp_ballX hρ]
  have hls := norm_lsOp2D_oneLp_le_elem hk hρ
  gcongr

theorem innerMass2D_le_elem {k ρ M Λ Λ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Λ') :
    innerMass2D hk ρ M Λ ≤ elemInnerMass2D k ρ M Λ' := by
  have hπ := Real.pi_pos
  unfold innerMass2D elemInnerMass2D
  rw [measureUnivNNReal_volX_ballX_rpow hρ]
  have hu := unifSourceMass2D_le_elem hk hρ hM hΛ0 hΛ
  have hu0 := unifSourceMass2D_nonneg hk ρ hM hΛ0
  have heu0 : 0 ≤ elemSourceMass2D k ρ M Λ' := hu0.trans hu
  gcongr

theorem pairPre2D_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    pairPre2D (k := k) hρ ≤ elemPairPre2D k ρ := by
  unfold pairPre2D ratePre elemPairPre2D
  rw [show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num]
  have hM1 := shellM₁2D_le_elem hρ
  have hM2 := shellM₂2D_le_elem hρ
  have hM10 := shellM₁2D_nonneg hρ
  have hM20 := shellM₂2D_nonneg hρ
  have heM1 := elemShellM₁2D_nonneg hρ
  have heM2 := elemShellM₂2D_nonneg hρ
  have hG1 := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hG2 := gradientIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hV1 := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 4)
  have hV2 := valueIntegral2D_le_elem hk (by norm_num : (0 : ℝ) < 1 / 8)
  have hG10 := gradientIntegral2D_nonneg hk.le (1 / 4)
  have hG20 := gradientIntegral2D_nonneg hk.le (1 / 8)
  have hV10 := valueIntegral2D_nonneg k (1 / 4)
  have hV20 := valueIntegral2D_nonneg k (1 / 8)
  gcongr

theorem rateQ_le_elem {k ρ M Λ Λ' : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Λ') :
    rateQ hk hρ M Λ ≤ elemRateQ2D k ρ M Λ' := by
  have hπ := Real.pi_pos
  unfold rateQ elemRateQ2D
  rw [show ρ + 1 + 2 = ρ + 3 by ring, norm_oneLp_disc (by linarith)]
  have hin := innerMass2D_le_elem hk hρ.le hM hΛ0 hΛ
  have hP := pairPre2D_le_elem hk hρ
  have hP0 := pairPre2D_nonneg hk hρ
  have hm1 : (1 : ℝ) ≤ max 1 (innerMass2D hk ρ M Λ) := le_max_left _ _
  refine Real.log_le_log (by positivity) ?_
  gcongr

theorem rateB₀_le_elem {k ρ M Λ Λ' : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Λ') :
    rateB₀ hk hρ M Λ ≤ elemRateB₀2D k ρ M Λ' := by
  have hπ := Real.pi_pos
  unfold rateB₀ elemRateB₀2D
  rw [show ρ + 1 + 2 = ρ + 3 by ring, norm_oneLp_disc (by linarith)]
  have hu := unifSourceMass2D_le_elem hk hρ.le hM hΛ0 hΛ
  have hP := pairPre2D_le_elem hk hρ
  have hP0 := pairPre2D_nonneg hk hρ
  have hm0 : (0 : ℝ) ≤ max 1 (unifSourceMass2D hk ρ M Λ *
      (2 * M * (2 * (Real.sqrt Real.pi * (ρ + 3))))) := le_trans zero_le_one (le_max_left _ _)
  gcongr

/-- `elemNoiseLevel2D k ρ M ≤ explicitNoiseLevel2D hk hρ M`. -/
theorem elemNoiseLevel2D_le_explicit {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    elemNoiseLevel2D k ρ M ≤ explicitNoiseLevel2D hk hρ M := by
  unfold elemNoiseLevel2D explicitNoiseLevel2D logRateNoiseLevel2D
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hΛ0 := (explicitResolventBound2D_pos hρ hk M.2).le
  have hΛ := explicitResolventBound2D_le_elem hk hρ M.2
  have hT := noisyThreshold2D_le_elem hk.le hρ.le M
  have hQ := rateQ_le_elem hk hρ M.2 hΛ0 hΛ
  have hγ := rateGamma_pos hk hρ
  have hc := rateC_pos hk hρ (by norm_num : (0 : ℝ) < 1 / 4)
  have hY : rateY₀ hk hρ M (explicitResolventBound2D k hρ M) (noisyThreshold2D k ρ M) ≤
      elemRateY₀2D k ρ M (elemResolventBound2D k ρ M) (elemNoisyThreshold2D k ρ M) := by
    unfold rateY₀ elemRateY₀2D
    rw [show ρ + 1 + 2 = ρ + 3 by ring]
    gcongr
    exact hQ
  have hY0 : 0 ≤ rateY₀ hk hρ M (explicitResolventBound2D k hρ M) (noisyThreshold2D k ρ M) :=
    le_trans zero_le_one (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
      (le_max_left _ _))))
  unfold rateLogThreshold elemRateLogThreshold2D
  gcongr

/-- `explicitStabilityConst2D hk hρ L M ≤ elemStabilityConst2D k ρ L M`. -/
theorem explicitStabilityConst2D_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) :
    explicitStabilityConst2D hk hρ L M ≤ elemStabilityConst2D k ρ L M := by
  have hπ := Real.pi_pos
  have hΛ0 := (explicitResolventBound2D_pos hρ hk M.2).le
  have hΛ := explicitResolventBound2D_le_elem hk hρ M.2
  have hB := rateB₀_le_elem hk hρ M.2 hΛ0 hΛ
  have hB0 := rateB₀_nonneg hk hρ M (explicitResolventBound2D k hρ M)
  have hD := explicitPairD2D_le_elem hk.le hρ.le L M
  have hD0 := explicitPairD2D_nonneg (k := k) hρ L M
  have hK := explicitPairK2D_eq_elem hk.le L M (ρ := ρ)
  have hγ := rateGamma_pos hk hρ
  unfold explicitStabilityConst2D explicitRateConst2D elemStabilityConst2D
  have hCtot : rateCtot hk hρ M (explicitResolventBound2D k hρ M) (explicitPairD2D k ρ L M)
      (explicitPairK2D k ρ L M) ≤
      elemRateCtot2D k ρ M (elemResolventBound2D k ρ M) (elemPairD2D k ρ L M)
        (elemPairK2D k ρ L M) := by
    unfold rateCtot elemRateCtot2D
    rw [show ρ + 1 + 2 = ρ + 3 by ring, hK]
    gcongr
    exact hB
  gcongr

/-- **Headline (`AF4a`, full aperture): 2D noisy plane-wave log stability with 100% elementary
closed-form constant and noise threshold.** For `k > 0`, `ρ > 0`, `L, M ≥ 0`, all passive
Lipschitz contrasts `η₁, η₂` supported in `D_ρ` with `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, and far-field
patterns within `δ` on `S¹ × S¹`, where `0 < δ ≤ elemNoiseLevel2D k ρ M`:

  `∫ |η₁ - η₂|² ≤ elemStabilityConst2D k ρ L M · (log (1 / δ))^{-1/22}`.

Both `elemStabilityConst2D` and `elemNoiseLevel2D` are 100% elementary closed-form formulas in
`k, ρ, L, M` (zero `⨆`, `⨅`, `∫`, `‖·‖`, `ContDiffBump`, or `Gamma`). -/
theorem integral_norm_sq_sub_le_log_rate_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) {η₁ η₂ : ℂ → ℂ} (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂)
    (hL₁ : LipschitzWith L η₁) (hL₂ : LipschitzWith L η₂)
    (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M)
    (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M)
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
        δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hle := hδ₀.trans (elemNoiseLevel2D_le_explicit hk hρ M)
  have hmain := integral_norm_sq_sub_le_log_rate_explicit_const hk hρ L M η₁ η₂ h₁ h₂ hL₁ hL₂
    hM₁ hM₂ hp₁ hp₂ δ hδ hle hdata
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ₀ (elemNoiseLevel2D_lt_one k ρ M)
  have hlog : 0 ≤ Real.log δ⁻¹ := (Real.log_pos ((one_lt_inv₀ hδ).mpr hδ1)).le
  exact hmain.trans (mul_le_mul_of_nonneg_right (explicitStabilityConst2D_le_elem hk hρ L M)
    (Real.rpow_nonneg hlog _))

end ElemFullAperture

/-! ### Section 8: 100% Elementary Limited-Aperture (Open-Arc) 2D Log Stability -/

section ElemLimitedAperture

/-- Elementary lower bound for `arcExponent ε` (eliminating `Nat.ceil`). -/
def elemArcExponent (ε : ℝ) : ℝ := (2 : ℝ) ^ (-(4 * Real.pi / min (ε / 4) (1 / 4) + 1))

/-- Elementary lower bound for `arcExp2D ε ε'`. -/
def elemArcExp2D (ε ε' : ℝ) : ℝ := elemArcExponent ε' * elemArcExponent ε

/-- Elementary upper bound for `arcFarFieldBound2D`. -/
def elemArcFarFieldBound2D (k ρ M : ℝ) : ℝ :=
  2 * (Real.sqrt Real.pi * ρ * elemResolventBound2D k ρ M *
    (1 / Real.sqrt (8 * Real.pi * k) * k ^ 2 * (Real.sqrt Real.pi * ρ * M)))

/-- Elementary upper bound for `arcConst2D`. -/
def elemArcConst2D (k ρ M : ℝ) : ℝ := 1 + elemArcFarFieldBound2D k ρ M * stripConst k ρ

/-- **100% elementary closed-form 2D limited-aperture open-arc noise level**
`δ₀_arc_elem(k, ρ, M, ε, ε')`. -/
def elemArcNoiseLevel2D (k ρ M ε ε' : ℝ) : ℝ :=
  min ((elemNoiseLevel2D k ρ M / elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε')) ^
        (elemArcExp2D ε ε')⁻¹)
      ((elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε'))⁻¹ ^ (elemArcExp2D ε ε' / 2)⁻¹)

/-- **100% elementary closed-form 2D limited-aperture open-arc stability constant**
`C_arc_elem(k, ρ, L, M, ε, ε')`. -/
def elemArcStabilityConst2D (k ρ L M ε ε' : ℝ) : ℝ :=
  elemStabilityConst2D k ρ L M * (elemArcExp2D ε ε' / 2) ^ (-(1 / 22 : ℝ))

theorem elemArcExponent_pos (ε : ℝ) : 0 < elemArcExponent ε :=
  Real.rpow_pos_of_pos two_pos _

theorem elemArcExponent_le_arcExponent {ε : ℝ} (hε : 0 < ε) :
    elemArcExponent ε ≤ arcExponent ε := by
  have hπ := Real.pi_pos
  have hmin : 0 < min (ε / 4) (1 / 4) := lt_min (by positivity) (by norm_num)
  set X := 4 * Real.pi / min (ε / 4) (1 / 4) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hceil : (patchStepCount 0 (ε / 2) 1 : ℝ) ≤ X + 1 := by
    unfold patchStepCount
    have hEq : (ε / 2 - 0) / 2 = ε / 4 := by ring
    rw [hEq, ← hXdef]
    exact (Nat.ceil_lt_add_one hX0).le
  have harc : arcExponent ε = (2 : ℝ) ^ (-(patchStepCount 0 (ε / 2) 1 : ℝ)) := by
    unfold arcExponent
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [harc, elemArcExponent, ← hXdef]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem elemArcExp2D_pos (ε ε' : ℝ) : 0 < elemArcExp2D ε ε' :=
  mul_pos (elemArcExponent_pos _) (elemArcExponent_pos _)

theorem elemArcExp2D_le_arcExp2D {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    elemArcExp2D ε ε' ≤ arcExp2D ε ε' :=
  mul_le_mul (elemArcExponent_le_arcExponent hε') (elemArcExponent_le_arcExponent hε)
    (elemArcExponent_pos _).le (arcExponent_pos _).le

theorem elemArcExp2D_le_one {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    elemArcExp2D ε ε' ≤ 1 :=
  (elemArcExp2D_le_arcExp2D hε hε').trans (arcExp2D_le_one ε ε')

theorem arcFarFieldBound2D_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    arcFarFieldBound2D k hρ M ≤ elemArcFarFieldBound2D k ρ M := by
  have hπ := Real.pi_pos
  unfold arcFarFieldBound2D elemArcFarFieldBound2D
  rw [volume_ballX_toReal_rpow hρ.le, norm_farFieldCoeff2D k]
  have hΛ := explicitResolventBound2D_le_elem hk hρ M.2
  have hΛ0 := (explicitResolventBound2D_pos hρ hk M.2).le
  gcongr
  exact hΛ

theorem arcConst2D_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    arcConst2D k hρ M ≤ elemArcConst2D k ρ M := by
  unfold arcConst2D elemArcConst2D
  have h1 := arcFarFieldBound2D_le_elem hk hρ M
  have h2 := (stripConst_pos k ρ).le
  gcongr

theorem one_le_elemArcConst2D {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    1 ≤ elemArcConst2D k ρ M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound2D_pos hk hρ hM).le
  have hs := (stripConst_pos k ρ).le
  have hff : 0 ≤ elemArcFarFieldBound2D k ρ M := by unfold elemArcFarFieldBound2D; positivity
  unfold elemArcConst2D; nlinarith

theorem elemArcNoiseLevel2D_pos {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ε ε' : ℝ) : 0 < elemArcNoiseLevel2D k ρ M ε ε' := by
  have hN := elemNoiseLevel2D_pos k ρ M
  have hC : 0 < elemArcConst2D k ρ M := lt_of_lt_of_le one_pos (one_le_elemArcConst2D hk hρ hM)
  have hA : 0 < elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε') := Real.rpow_pos_of_pos hC _
  unfold elemArcNoiseLevel2D
  exact lt_min (Real.rpow_pos_of_pos (div_pos hN hA) _)
    (Real.rpow_pos_of_pos (inv_pos.mpr hA) _)

theorem elemArcStabilityConst2D_nonneg {k ρ L M : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (ε ε' : ℝ) : 0 ≤ elemArcStabilityConst2D k ρ L M ε ε' := by
  have hC := elemStabilityConst2D_nonneg hk hρ hL hM
  have hκ := elemArcExp2D_pos ε ε'
  unfold elemArcStabilityConst2D; positivity

/-- `elemArcNoiseLevel2D k ρ M ε ε' ≤ arcNoiseLevel2D hk hρ M ε ε'`. -/
theorem elemArcNoiseLevel2D_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    elemArcNoiseLevel2D k ρ M ε ε' ≤ arcNoiseLevel2D hk hρ M ε ε' := by
  set κ₀ := elemArcExp2D ε ε'
  set κ := arcExp2D ε ε'
  set C := arcConst2D k hρ M
  set C₀ := elemArcConst2D k ρ M
  set N₀ := elemNoiseLevel2D k ρ M
  set N := explicitNoiseLevel2D hk hρ M
  have hκ₀pos : 0 < κ₀ := elemArcExp2D_pos ε ε'
  have hκpos : 0 < κ := arcExp2D_pos ε ε'
  have hκle : κ₀ ≤ κ := elemArcExp2D_le_arcExp2D hε hε'
  have hκ1 : κ ≤ 1 := arcExp2D_le_one ε ε'
  have hC1 : 1 ≤ C := one_le_arcConst2D hk hρ M
  have hCle : C ≤ C₀ := arcConst2D_le_elem hk hρ M
  have hC₀1 : 1 ≤ C₀ := hC1.trans hCle
  have hN₀pos : 0 < N₀ := elemNoiseLevel2D_pos k ρ M
  have hNle : N₀ ≤ N := elemNoiseLevel2D_le_explicit hk hρ M
  have hN₀lt1 : N₀ < 1 := elemNoiseLevel2D_lt_one k ρ M
  have hAle : C ^ (1 - κ) ≤ C₀ ^ (1 - κ₀) := by
    calc C ^ (1 - κ) ≤ C₀ ^ (1 - κ) :=
          Real.rpow_le_rpow (by linarith) hCle (by linarith)
      _ ≤ C₀ ^ (1 - κ₀) := Real.rpow_le_rpow_of_exponent_le hC₀1 (by linarith)
  have hA1 : 1 ≤ C ^ (1 - κ) := Real.one_le_rpow hC1 (by linarith)
  have hA₀1 : 1 ≤ C₀ ^ (1 - κ₀) := hA1.trans hAle
  have hApos : 0 < C ^ (1 - κ) := lt_of_lt_of_le one_pos hA1
  have hA₀pos : 0 < C₀ ^ (1 - κ₀) := lt_of_lt_of_le one_pos hA₀1
  have hdiv_le1 : N₀ / C₀ ^ (1 - κ₀) ≤ 1 := by
    rw [div_le_one hA₀pos]; linarith
  have hdiv_le : N₀ / C₀ ^ (1 - κ₀) ≤ N / C ^ (1 - κ) :=
    div_le_div₀ (hN₀pos.trans_le hNle).le hNle hApos hAle
  have hinvκ : κ⁻¹ ≤ κ₀⁻¹ := inv_anti₀ hκ₀pos hκle
  have hinvκ2 : (κ / 2)⁻¹ ≤ (κ₀ / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hb1 : (N₀ / C₀ ^ (1 - κ₀)) ^ κ₀⁻¹ ≤ (N / C ^ (1 - κ)) ^ κ⁻¹ := by
    calc (N₀ / C₀ ^ (1 - κ₀)) ^ κ₀⁻¹
        ≤ (N₀ / C₀ ^ (1 - κ₀)) ^ κ⁻¹ :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hN₀pos hA₀pos) hdiv_le1 hinvκ
      _ ≤ (N / C ^ (1 - κ)) ^ κ⁻¹ :=
          Real.rpow_le_rpow (div_pos hN₀pos hA₀pos).le hdiv_le (inv_nonneg.mpr hκpos.le)
  have hinvA_le1 : (C₀ ^ (1 - κ₀))⁻¹ ≤ 1 := (inv_le_one₀ hA₀pos).mpr hA₀1
  have hinvA_le : (C₀ ^ (1 - κ₀))⁻¹ ≤ (C ^ (1 - κ))⁻¹ := inv_anti₀ hApos hAle
  have hb2 : (C₀ ^ (1 - κ₀))⁻¹ ^ (κ₀ / 2)⁻¹ ≤ (C ^ (1 - κ))⁻¹ ^ (κ / 2)⁻¹ := by
    calc (C₀ ^ (1 - κ₀))⁻¹ ^ (κ₀ / 2)⁻¹
        ≤ (C₀ ^ (1 - κ₀))⁻¹ ^ (κ / 2)⁻¹ :=
          Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hA₀pos) hinvA_le1 hinvκ2
      _ ≤ (C ^ (1 - κ))⁻¹ ^ (κ / 2)⁻¹ :=
          Real.rpow_le_rpow (inv_nonneg.mpr hA₀pos.le) hinvA_le (by positivity)
  exact min_le_min hb1 hb2

/-- `arcStabilityConst2D hk hρ L M ε ε' ≤ elemArcStabilityConst2D k ρ L M ε ε'`. -/
theorem arcStabilityConst2D_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    arcStabilityConst2D hk hρ L M ε ε' ≤ elemArcStabilityConst2D k ρ L M ε ε' := by
  have hC := explicitStabilityConst2D_le_elem hk hρ L M
  have hC0 := explicitStabilityConst2D_nonneg hk hρ L M
  have hκ0 := elemArcExp2D_pos ε ε'
  have hκle := elemArcExp2D_le_arcExp2D hε hε'
  have hrp : (arcExp2D ε ε' / 2) ^ (-(1 / 22 : ℝ)) ≤
      (elemArcExp2D ε ε' / 2) ^ (-(1 / 22 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  unfold arcStabilityConst2D elemArcStabilityConst2D
  exact mul_le_mul hC hrp (Real.rpow_nonneg (by linarith) _) (hC0.trans hC)

/-- **Headline (`AF4a`, limited aperture): 2D open-arc logarithmic stability with 100% elementary
closed-form constant and noise threshold.** For `k > 0`, `ρ > 0`, `L, M ≥ 0`, all passive
Lipschitz contrasts `η₁, η₂` supported in `D_ρ` with `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, if their far-field
patterns differ by at most `δ` on open incident/observation arcs `{|θ - p| < ε}` and
`{|θ' - p'| < ε'}` of `S¹`, where `0 < δ ≤ elemArcNoiseLevel2D k ρ M ε ε'`:

  `∫ |η₁ - η₂|² ≤ elemArcStabilityConst2D k ρ L M ε ε' · (log (1 / δ))^{-1/22}`.

Both `elemArcStabilityConst2D` and `elemArcNoiseLevel2D` are 100% elementary closed-form formulas
in `k, ρ, L, M, ε, ε'` (zero `⨆`, `⨅`, `∫`, `‖·‖`, `ContDiffBump`, `Gamma`, or `Nat.ceil`). -/
theorem integral_norm_sq_sub_le_log_of_arcs_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) {η₁ η₂ : ℂ → ℂ} (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂)
    (hL₁ : LipschitzWith L η₁) (hL₂ : LipschitzWith L η₂)
    (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M)
    (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδle : δ ≤ elemArcNoiseLevel2D k ρ M ε ε')
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ L M ε ε' * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hle := hδle.trans (elemArcNoiseLevel2D_le hk hρ M hε hε')
  have hmain := integral_norm_sq_sub_le_log_of_arcs hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂
    hp hp' hε hε' hδ hle harcs
  have hδ1 : δ < 1 := by
    have hA1 : 1 ≤ elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε') :=
      Real.one_le_rpow (one_le_elemArcConst2D hk hρ M.2) (by linarith [elemArcExp2D_le_one hε hε'])
    have hdiv : elemNoiseLevel2D k ρ M / elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε') < 1 := by
      rw [div_lt_one (lt_of_lt_of_le one_pos hA1)]
      exact (elemNoiseLevel2D_lt_one k ρ M).trans_le hA1
    have hrp : (elemNoiseLevel2D k ρ M / elemArcConst2D k ρ M ^ (1 - elemArcExp2D ε ε')) ^
        (elemArcExp2D ε ε')⁻¹ < 1 :=
      Real.rpow_lt_one (div_nonneg (elemNoiseLevel2D_pos k ρ M).le
        (lt_of_lt_of_le one_pos hA1).le) hdiv (inv_pos.mpr (elemArcExp2D_pos ε ε'))
    exact lt_of_le_of_lt (hδle.trans (min_le_left _ _)) hrp
  have hlog : 0 ≤ Real.log δ⁻¹ := (Real.log_pos ((one_lt_inv₀ hδ).mpr hδ1)).le
  exact hmain.trans (mul_le_mul_of_nonneg_right (arcStabilityConst2D_le_elem hk hρ L M hε hε')
    (Real.rpow_nonneg hlog _))

end ElemLimitedAperture

end MathlibExt.Analysis.Scattering.ElementaryConstants2D
