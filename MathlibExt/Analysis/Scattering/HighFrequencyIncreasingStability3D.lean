/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RefractiveIndexTomography
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D
public import MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D

/-!
# High-frequency increasing stability and Schrödinger Hölder collapse in 3D (AH6)

Fixed-frequency nonlinear inverse scattering is logarithmically ill-posed (`AH5`). Increasing the
probing wavenumber `k → ∞` expands the Ewald ball `ewaldBall k = closedBall 0 (|k| / π)` and
suppresses the unmeasured Sobolev tail algebraically in `k`. This module formalizes that
mechanism with 100% elementary closed-form constants and zero visibility or passivity assumptions
on the weak-scattering branch:

1. **Zero-visibility nonlinear high-frequency Sobolev stability (Section 1):**
   Combining the explicit Born-branch radius `elemBornRadius3D k R 1`, the physical far-field
   identity `farField_eq_physical`, the multiple-scattering Lipschitz bound
   `norm_farField_sub_born_sub_le`, and the `H^α` tail bound
   `norm_sub_spectralProj_closedBall_le_of_sobolev` at `ρ = |k| / π`, we prove
   `highFreq_born_sobolev_stability_3D`:
   `‖contrastExtL2 (η₁ - η₂)‖ ≤ (16 / √(3k)) * δ + 2 * π^α * S_H * k^(-α)`.
   We also prove `tendsto_highFreq_bound_zero` (algebraic decay to `0` as `k → ∞`) and
   `ewald_visibility_of_sobolev` (high frequency automatically forces Ewald visibility with
   margin `1/2` for every nonzero Sobolev contrast).
2. **Schrödinger potential scaling `q = k² η` and optimal-`k(δ)` Hölder collapse (Section 2):**
   For `ηᵢ = k⁻² qᵢ` (`Δu + (k² + q) u = 0`):
   - `schrodinger_born_highFreq_stability_3D` (exact Born model, arbitrary amplitude):
     `‖q₁ - q₂‖_{L²} ≤ (8 / √3) * k^(3/2) * δ + π^α * S_H * k^(-α)`.
   - `schrodinger_optFreq_holder_collapse_3D`: choosing
     `k = elemOptFreqSchrodinger α S_H δ = (π^α * S_H / δ)^(2/(2α+3))` upgrades the fixed-`k`
     logarithmic ceiling `2α/(2α+3)` (`AH5`) to the **Hölder** stability bound
     `‖q₁ - q₂‖_{L²} ≤ (8 / √3 + 1) * (π^α * S_H)^(3/(2α+3)) * δ^(2α/(2α+3))`.
   - `schrodinger_nonlinear_highFreq_stability_3D` (exact nonlinear Lippmann–Schwinger far fields
     on `‖qᵢ‖_{L²} ≤ elemSchrodingerBornRadius3D k R = k² * elemBornRadius3D k R 1`):
     `‖q₁ - q₂‖_{L²} ≤ (16 / √3) * k^(3/2) * δ + 2 * π^α * S_H * k^(-α)`.
3. **Global hybrid (high-`k` Born + passive CGO) and `Ḣ^s` stability (Section 3):**
   `hybrid_global_highFreq_stability_3D` joins the unconditional global passive CGO logarithmic
   bound (`ElementaryWiring3D`) with the algebraic high-`k` bound via `min`, and
   `highFreq_sobolev_Hs_stability_3D` interpolates into `Ḣ^s` (`0 ≤ s ≤ α`) at `t = k / π` with
   vanishing Sobolev tail for `0 ≤ s < α`.
4. **Closed-form capstone (Section 4):**
   The 4-clause `high_frequency_increasing_stability_closed_form_capstone`.

No existing file is modified. All results depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D

open MeasureTheory Filter Topology Metric Set FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.RefractiveIndexTomography

/-! ### Section 1: zero-visibility nonlinear high-frequency Sobolev stability -/

section HelmholtzHighFreq

/-- Any subset of `closedBall 0 R` in `ℝ³` has finite Lebesgue measure. -/
theorem volume_ne_top_of_subset_closedBall {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) : volume X ≠ ⊤ :=
  (measure_mono hXsub |>.trans_lt measure_closedBall_lt_top).ne

/-- Elementary algebraic identity: `2 * ewaldConst k = 16 / √(3k)` for `k > 0`. -/
theorem two_mul_ewaldConst_eq {k : ℝ} (hk : 0 < k) :
    2 * ewaldConst k = 16 / Real.sqrt (3 * k) := by
  rw [ewaldConst_eq_elem hk]; ring

/-- Elementary algebraic identity: `k² * ewaldConst k = (8 / √3) * k^(3/2)` for `k > 0`. -/
theorem sq_mul_ewaldConst_eq {k : ℝ} (hk : 0 < k) :
    k ^ 2 * ewaldConst k = 8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) := by
  rw [ewaldConst_eq_elem hk, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) k]
  have hpow : k ^ 2 / Real.sqrt k = k ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast k 2, ← Real.rpow_sub hk]
    norm_num
  calc k ^ 2 * (8 / (Real.sqrt 3 * Real.sqrt k))
      = 8 / Real.sqrt 3 * (k ^ 2 / Real.sqrt k) := by ring
    _ = 8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) := by rw [hpow]

/-- **Ewald-ball spectral bound from physical nonlinear far fields (zero visibility hypothesis):**
for `‖lInfToSupportedL2 ηᵢ‖ ≤ elemBornRadius3D k R 1` and physical far fields `δ`-close on
`S² × S²`, `‖P_{ewaldBall k}(contrastExtL2 (η₁ - η₂))‖ ≤ ewaldConst k * δ + (1/2) ‖η₁ - η₂‖`. -/
theorem norm_spectralProj_ewaldBall_sub_le_of_physical {X : Set R3} (hX : MeasurableSet X)
    {R k δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hδ : 0 ≤ δ) (hXsub : X ⊆ closedBall (0 : R3) R)
    {η₁ η₂ : LInfR3 X}
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) (contrastExtL2 hX hR hXsub (η₁ - η₂))‖
      ≤ ewaldConst k * δ + (1 / 2) * ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ := by
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  set r := elemBornRadius3D k R 1
  have hr : 0 ≤ r := (elemBornRadius3D_pos hk hR one_pos).le
  have hgr : 2 * (greenBound k R * r) ≤ 1 :=
    two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR
  have hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ 1 :=
    sixteen_ewaldConst_measBound_greenBound_elemBornRadius3D_le hk hR zero_le_one hXsub
  set u₁ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₁
  set u₂ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₂
  have hdiff_coe : ((u₁ - u₂ : SupportedL2 X hX) : L2R 3) = contrastExtL2 hX hR hXsub (η₁ - η₂) :=
    by rw [← map_sub (lInfToSupportedL2 hX hR hXsub), lInfToSupportedL2_coe]
  have hdiff_norm : ‖u₁ - u₂‖ = ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ := by
    change ‖((u₁ - u₂ : SupportedL2 X hX) : L2R 3)‖ = _
    rw [hdiff_coe]
  set Lip := 8 * measBound k X * greenBound k R * r * ‖u₁ - u₂‖ with hLipdef
  have hLip0 : 0 ≤ Lip := by
    have := measBound_nonneg k X; have := greenBound_nonneg k R; positivity
  have hborn : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k (u₁ - u₂) ω θ‖ ≤ δ + Lip := by
    intro ω θ hω hθ
    rw [bornFarField_sub k hXfin u₁ u₂ ω θ]
    have hff₁ := farField_eq_physical k hXfin hR hXsub u₁ ω θ (greenBound_mul_lt_one hgr h₁)
    have hff₂ := farField_eq_physical k hXfin hR hXsub u₂ ω θ (greenBound_mul_lt_one hgr h₂)
    have hR1 := norm_farField_sub_born_sub_le k hXfin hR hXsub ω θ hr hgr h₁ h₂
    have heq : bornFarField k u₁ ω θ - bornFarField k u₂ ω θ =
        (farField k hX hXfin hR hXsub u₁ ω θ - farField k hX hXfin hR hXsub u₂ ω θ) -
          ((farField k hX hXfin hR hXsub u₁ ω θ - bornFarField k u₁ ω θ) -
            (farField k hX hXfin hR hXsub u₂ ω θ - bornFarField k u₂ ω θ)) := by ring
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hR1)
    rw [hff₁, hff₂]
    exact hdata ω θ hω hθ
  have hspec := norm_spectralProj_ewaldBall_le hk.ne' hXfin (u₁ - u₂) (by positivity) hborn
  rw [hdiff_coe] at hspec
  have hE := ewaldConst_nonneg k
  have hEL : ewaldConst k * Lip ≤ (1 / 2) * ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ := by
    rw [hLipdef, hdiff_norm]
    have hd := norm_nonneg (contrastExtL2 hX hR hXsub (η₁ - η₂))
    calc ewaldConst k *
            (8 * measBound k X * greenBound k R * r * ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖)
        = (16 * ewaldConst k * measBound k X * greenBound k R * r) *
            ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ / 2 := by ring
      _ ≤ 1 * ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ / 2 := by gcongr
      _ = (1 / 2) * ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ := by ring
  linarith

/-- **Ewald-ball Sobolev tail bound:** instantiating
`norm_sub_spectralProj_closedBall_le_of_sobolev` at `ρ = |k| / π` (`ewaldBall k`). -/
theorem norm_sub_spectralProj_ewaldBall_le_of_sobolev {X : Set R3} (hX : MeasurableSet X)
    {R k α S_H : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob : HasSobolevBound α S_H (contrastExt X η)) :
    ‖contrastExtL2 hX hR hXsub η -
        spectralProj (ewaldBall k) (measurableSet_ewaldBall k) (contrastExtL2 hX hR hXsub η)‖ ≤
      Real.pi ^ α * S_H * k ^ (-α) := by
  have hpi := Real.pi_pos
  have hρ : 0 < |k| / Real.pi := by rw [abs_of_pos hk]; positivity
  have h := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob.1 hsob.2
  have heq : S_H / (|k| / Real.pi) ^ α = Real.pi ^ α * S_H * k ^ (-α) := by
    rw [abs_of_pos hk, Real.div_rpow hk.le hpi.le, div_div_eq_mul_div, Real.rpow_neg hk.le]
    ring
  change ‖contrastExtL2 hX hR hXsub η -
      spectralProj (closedBall (0 : R3) (|k| / Real.pi)) measurableSet_closedBall
        (contrastExtL2 hX hR hXsub η)‖ ≤ _ at h
  rw [heq] at h
  exact h

/-- **Zero-visibility nonlinear high-frequency Sobolev stability (Helmholtz, 3D):**
on the explicit Born ball `‖lInfToSupportedL2 ηᵢ‖ ≤ elemBornRadius3D k R 1`, with NO visibility,
NO passivity, and NO logarithm,
`‖contrastExtL2 (η₁ - η₂)‖ ≤ (16 / √(3k)) * δ + 2 * π^α * S_H * k^(-α)`. -/
theorem highFreq_born_sobolev_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {η₁ η₂ : LInfR3 X}
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α) := by
  set u := contrastExtL2 hX hR hXsub (η₁ - η₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hP := norm_spectralProj_ewaldBall_sub_le_of_physical hX hR hk hδ hXsub h₁ h₂ hdata
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (η₁ - η₂) hα hSH hsob
  have htri : ‖u‖ ≤ ‖P‖ + ‖u - P‖ := by
    calc ‖u‖ = ‖P + (u - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖u - P‖ := norm_add_le _ _
  change ‖P‖ ≤ ewaldConst k * δ + (1 / 2) * ‖u‖ at hP
  change ‖u - P‖ ≤ Real.pi ^ α * S_H * k ^ (-α) at htail
  have h1 : ‖u‖ ≤ 2 * ewaldConst k * δ + 2 * Real.pi ^ α * S_H * k ^ (-α) := by linarith
  rwa [two_mul_ewaldConst_eq hk] at h1

/-- **Increasing stability as `k → ∞`:** for fixed `α > 0`, `S_H ≥ 0`, `δ ≥ 0`, both the noise
factor `16 / √(3k)` and the Sobolev tail `2 * π^α * S_H * k^(-α)` vanish as `k → ∞`. -/
theorem tendsto_highFreq_bound_zero {α : ℝ} (hα : 0 < α) (S_H δ : ℝ) :
    Tendsto (fun k : ℝ => 16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ => 16 / Real.sqrt (3 * k) * δ) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℝ => Real.sqrt (3 * k)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2 / 3, fun k hk => by
        have hb : max 0 b ≤ Real.sqrt (3 * k) := by
          rw [← Real.sqrt_sq (le_max_left 0 b)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact (le_max_right 0 b).trans hb⟩
    have := (tendsto_const_nhds (x := (16 : ℝ)).div_atTop hsqrt).mul_const δ
    simpa only [zero_mul] using this
  have h2 : Tendsto (fun k : ℝ => 2 * Real.pi ^ α * S_H * k ^ (-α)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hα).const_mul (2 * Real.pi ^ α * S_H)
    simpa only [mul_zero] using this
  simpa only [add_zero] using h1.add h2

/-- **Automatic Ewald visibility at high frequency:** every nonzero `H^α` contrast `η` is
automatically visible through `ewaldBall k` with margin `1/2` once
`k ≥ π * (2 * S_H / ‖contrastExtL2 η‖) ^ α⁻¹`. -/
theorem ewald_visibility_of_sobolev {X : Set R3} (hX : MeasurableSet X) {R k α S_H : ℝ}
    (hR : 0 < R) (hk0 : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hsob : HasSobolevBound α S_H (contrastExt X η))
    (hu : 0 < ‖contrastExtL2 hX hR hXsub η‖)
    (hk : Real.pi * (2 * S_H / ‖contrastExtL2 hX hR hXsub η‖) ^ α⁻¹ ≤ k) :
    (1 / 2) * ‖contrastExtL2 hX hR hXsub η‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) (contrastExtL2 hX hR hXsub η)‖ := by
  set u := contrastExtL2 hX hR hXsub η
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hpi := Real.pi_pos
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk0 hXsub η hα hSH hsob
  have htail_half : Real.pi ^ α * S_H * k ^ (-α) ≤ (1 / 2) * ‖u‖ := by
    have hdiv : (2 * S_H / ‖u‖) ^ α⁻¹ ≤ k / Real.pi := by
      rw [le_div_iff₀ hpi]; linarith
    have hpow : 2 * S_H / ‖u‖ ≤ (k / Real.pi) ^ α := by
      have := Real.rpow_le_rpow (by positivity) hdiv hα.le
      rwa [Real.rpow_inv_rpow (by positivity) hα.ne'] at this
    have hmul : 2 * S_H ≤ (k / Real.pi) ^ α * ‖u‖ := (div_le_iff₀ hu).mp hpow
    have hkp : 0 < (k / Real.pi) ^ α := Real.rpow_pos_of_pos (by positivity) _
    have heq : Real.pi ^ α * S_H * k ^ (-α) = S_H / (k / Real.pi) ^ α := by
      rw [Real.div_rpow hk0.le hpi.le, div_div_eq_mul_div, Real.rpow_neg hk0.le]; ring
    rw [heq, div_le_iff₀ hkp]
    linarith
  have htri : ‖u‖ ≤ ‖P‖ + ‖u - P‖ := by
    calc ‖u‖ = ‖P + (u - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖u - P‖ := norm_add_le _ _
  linarith

end HelmholtzHighFreq

/-! ### Section 2: Schrödinger potential scaling (`q = k² η`) & optimal-`k(δ)` Hölder collapse -/

section SchrodingerHighFreq

/-- Explicit Schrödinger Born-branch radius `k² * elemBornRadius3D k R 1` for `q = k² η`. -/
def elemSchrodingerBornRadius3D (k R : ℝ) : ℝ := k ^ 2 * elemBornRadius3D k R 1

theorem elemSchrodingerBornRadius3D_pos {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 < elemSchrodingerBornRadius3D k R :=
  mul_pos (by positivity) (elemBornRadius3D_pos hk hR one_pos)

/-- Optimal probing wavenumber `k(δ) = (π^α * S_H / δ)^(2 / (2α + 3))` balancing the Born noise
growth `k^(3/2) * δ` against the Sobolev tail `π^α * S_H * k^(-α)`. -/
def elemOptFreqSchrodinger (α S_H δ : ℝ) : ℝ :=
  (Real.pi ^ α * S_H / δ) ^ (2 / (2 * α + 3))

theorem elemOptFreqSchrodinger_pos {α S_H δ : ℝ} (hSH : 0 < S_H) (hδ : 0 < δ) :
    0 < elemOptFreqSchrodinger α S_H δ := by
  have hpi := Real.pi_pos
  exact Real.rpow_pos_of_pos (by positivity) _

/-- **Schrödinger Born high-frequency stability (3D, arbitrary amplitude):**
for `ηᵢ = k⁻² qᵢ` (`Δu + (k² + q) u = 0`) with `HasSobolevBound α S_H (contrastExt X (q₁ - q₂))`
and Born far fields `δ`-close on `S² × S²`,
`‖q₁ - q₂‖_{L²} ≤ (8 / √3) * k^(3/2) * δ + π^α * S_H * k^(-α)`. -/
theorem schrodinger_born_highFreq_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {q₁ q₂ : LInfR3 X}
    (hsob : HasSobolevBound α S_H (contrastExt X (q₁ - q₂)))
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₁) ω θ -
        bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₂) ω θ‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
      8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ + Real.pi ^ α * S_H * k ^ (-α) := by
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  let c : ℂ := (((k ^ 2)⁻¹ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = (k ^ 2)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k ^ 2)⁻¹)]
  set v₁ : SupportedL2 X hX := c • lInfToSupportedL2 hX hR hXsub q₁
  set v₂ : SupportedL2 X hX := c • lInfToSupportedL2 hX hR hXsub q₂
  have hspec := norm_spectralProj_ewaldBall_le hk.ne' hXfin (v₁ - v₂) hδ fun ω θ hω hθ => by
    rw [bornFarField_sub k hXfin v₁ v₂ ω θ]
    simpa only [v₁, v₂, c, Complex.ofReal_inv, Complex.ofReal_pow] using hdata ω θ hω hθ
  have hcoe : ((v₁ - v₂ : SupportedL2 X hX) : L2R 3) = c • contrastExtL2 hX hR hXsub (q₁ - q₂) := by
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
  have htri : ‖u‖ ≤ ‖P‖ + ‖u - P‖ := by
    calc ‖u‖ = ‖P + (u - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖u - P‖ := norm_add_le _ _
  linarith

/-- **Optimal-`k(δ)` Hölder collapse (3D Schrödinger Born model):**
choosing `k = elemOptFreqSchrodinger α S_H δ` upgrades the fixed-`k` logarithmic ceiling
`2α / (2α + 3)` (`AH5`) to the **Hölder** stability exponent `2α / (2α + 3)`:
`‖q₁ - q₂‖_{L²} ≤ (8 / √3 + 1) * (π^α * S_H)^(3 / (2α + 3)) * δ^(2α / (2α + 3))`. -/
theorem schrodinger_optFreq_holder_collapse_3D {X : Set R3} (hX : MeasurableSet X)
    {R α S_H δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 < S_H) (hδ : 0 < δ) {q₁ q₂ : LInfR3 X}
    (hsob : HasSobolevBound α S_H (contrastExt X (q₁ - q₂)))
    (hdata : let k := elemOptFreqSchrodinger α S_H δ
      ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₁) ω θ -
        bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₂) ω θ‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
      (8 / Real.sqrt 3 + 1) * (Real.pi ^ α * S_H) ^ (3 / (2 * α + 3)) *
        δ ^ (2 * α / (2 * α + 3)) := by
  have hpi := Real.pi_pos
  set k := elemOptFreqSchrodinger α S_H δ with hkdef
  have hk_pos : 0 < k := elemOptFreqSchrodinger_pos hSH hδ
  have hmain := schrodinger_born_highFreq_stability_3D hX hR hk_pos hXsub hα hSH.le hδ.le hsob hdata
  set A := Real.pi ^ α * S_H with hAdef
  have hA_pos : 0 < A := by positivity
  have hden : (2 * α + 3 : ℝ) ≠ 0 := by linarith
  have hk_pos_term : k ^ (3 / 2 : ℝ) * δ =
      A ^ (3 / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
    rw [hkdef, elemOptFreqSchrodinger, ← hAdef, ← Real.rpow_mul (by positivity),
      show 2 / (2 * α + 3) * (3 / 2) = 3 / (2 * α + 3) by field_simp,
      Real.div_rpow hA_pos.le hδ.le]
    calc A ^ (3 / (2 * α + 3)) / δ ^ (3 / (2 * α + 3)) * δ
        = A ^ (3 / (2 * α + 3)) * (δ ^ (1 : ℝ) / δ ^ (3 / (2 * α + 3))) := by
          rw [Real.rpow_one]; ring
      _ = A ^ (3 / (2 * α + 3)) * δ ^ (1 - 3 / (2 * α + 3)) := by
          rw [← Real.rpow_sub hδ]
      _ = A ^ (3 / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
          congr 2; field_simp; ring
  have hk_neg_term : A * k ^ (-α) =
      A ^ (3 / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
    rw [hkdef, elemOptFreqSchrodinger, ← hAdef, ← Real.rpow_mul (by positivity),
      show 2 / (2 * α + 3) * (-α) = -(2 * α / (2 * α + 3)) by field_simp,
      Real.div_rpow hA_pos.le hδ.le, Real.rpow_neg hA_pos.le, Real.rpow_neg hδ.le]
    calc A * ((A ^ (2 * α / (2 * α + 3)))⁻¹ / (δ ^ (2 * α / (2 * α + 3)))⁻¹)
        = (A ^ (1 : ℝ) / A ^ (2 * α / (2 * α + 3))) * δ ^ (2 * α / (2 * α + 3)) := by
          rw [Real.rpow_one]; field_simp
      _ = A ^ (1 - 2 * α / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
          rw [← Real.rpow_sub hA_pos]
      _ = A ^ (3 / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
          congr 2; field_simp; ring
  calc ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖
      ≤ 8 / Real.sqrt 3 * (k ^ (3 / 2 : ℝ) * δ) + A * k ^ (-α) := by linarith
    _ = (8 / Real.sqrt 3 + 1) * A ^ (3 / (2 * α + 3)) * δ ^ (2 * α / (2 * α + 3)) := by
        rw [hk_pos_term, hk_neg_term]; ring

/-- **Schrödinger exact nonlinear high-frequency stability (3D):**
for `ηᵢ = k⁻² qᵢ` with `‖lInfToSupportedL2 qᵢ‖ ≤ elemSchrodingerBornRadius3D k R` and exact
nonlinear Lippmann–Schwinger far fields `δ`-close on `S² × S²`,
`‖q₁ - q₂‖_{L²} ≤ (16 / √3) * k^(3/2) * δ + 2 * π^α * S_H * k^(-α)`. -/
theorem schrodinger_nonlinear_highFreq_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {q₁ q₂ : LInfR3 X}
    (hq₁ : ‖lInfToSupportedL2 hX hR hXsub q₁‖ ≤ elemSchrodingerBornRadius3D k R)
    (hq₂ : ‖lInfToSupportedL2 hX hR hXsub q₂‖ ≤ elemSchrodingerBornRadius3D k R)
    (hsob : HasSobolevBound α S_H (contrastExt X (q₁ - q₂)))
    (hdata : let η₁ : LInfR3 X := (((k ^ 2)⁻¹ : ℝ) : ℂ) • q₁
      let η₂ : LInfR3 X := (((k ^ 2)⁻¹ : ℝ) : ℂ) • q₂
      ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
      16 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α) := by
  let c : ℂ := (((k ^ 2)⁻¹ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = (k ^ 2)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k ^ 2)⁻¹)]
  let η₁ : LInfR3 X := c • q₁
  let η₂ : LInfR3 X := c • q₂
  have hη₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1 := by
    rw [show η₁ = c • q₁ from rfl, map_smul, norm_smul, hc_norm]
    calc (k ^ 2)⁻¹ * ‖lInfToSupportedL2 hX hR hXsub q₁‖
        ≤ (k ^ 2)⁻¹ * (k ^ 2 * elemBornRadius3D k R 1) :=
          mul_le_mul_of_nonneg_left hq₁ (by positivity)
      _ = elemBornRadius3D k R 1 := by field_simp [hk.ne']
  have hη₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1 := by
    rw [show η₂ = c • q₂ from rfl, map_smul, norm_smul, hc_norm]
    calc (k ^ 2)⁻¹ * ‖lInfToSupportedL2 hX hR hXsub q₂‖
        ≤ (k ^ 2)⁻¹ * (k ^ 2 * elemBornRadius3D k R 1) :=
          mul_le_mul_of_nonneg_left hq₂ (by positivity)
      _ = elemBornRadius3D k R 1 := by field_simp [hk.ne']
  have hspec := norm_spectralProj_ewaldBall_sub_le_of_physical hX hR hk hδ hXsub hη₁ hη₂ hdata
  have hsub_eq : contrastExtL2 hX hR hXsub (η₁ - η₂) = c • contrastExtL2 hX hR hXsub (q₁ - q₂) :=
    by
      have : η₁ - η₂ = c • (q₁ - q₂) := (smul_sub c q₁ q₂).symm
      rw [this]
      exact contrastExtL2_smul hX hR hXsub c (q₁ - q₂)
  rw [hsub_eq, map_smul, norm_smul, norm_smul, hc_norm] at hspec
  set u := contrastExtL2 hX hR hXsub (q₁ - q₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hP : ‖P‖ ≤ k ^ 2 * ewaldConst k * δ + (1 / 2) * ‖u‖ := by
    have h1 := mul_le_mul_of_nonneg_left hspec (sq_nonneg k)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    have h2 : k ^ 2 * (ewaldConst k * δ + (1 / 2) * ((k ^ 2)⁻¹ * ‖u‖)) =
        k ^ 2 * ewaldConst k * δ + (1 / 2) * ‖u‖ := by
      field_simp [hk.ne']
    linarith
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (q₁ - q₂) hα hSH hsob
  have htri : ‖u‖ ≤ ‖P‖ + ‖u - P‖ := by
    calc ‖u‖ = ‖P + (u - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖u - P‖ := norm_add_le _ _
  change ‖u - P‖ ≤ Real.pi ^ α * S_H * k ^ (-α) at htail
  rw [sq_mul_ewaldConst_eq hk] at hP
  have h1 : ‖u‖ ≤ 2 * (8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ) +
      2 * Real.pi ^ α * S_H * k ^ (-α) := by linarith
  have h2 : 2 * (8 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ) =
      16 / Real.sqrt 3 * k ^ (3 / 2 : ℝ) * δ := by ring
  rwa [h2] at h1

end SchrodingerHighFreq

/-! ### Section 3: global hybrid (Born high-`k` + passive CGO) & `Ḣ^s` stability -/

section HybridAndHs

/-- **Global hybrid high-frequency stability (3D passive `H^α` class):**
1. Unconditionally (arbitrary contrast amplitude): global elementary CGO logarithmic bound.
2. In the weak-scattering regime `‖lInfToSupportedL2 ηᵢ‖ ≤ elemBornRadius3D k R 1`: the minimum of
   the algebraic high-frequency bound and the global CGO logarithmic bound. -/
theorem hybrid_global_highFreq_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {k R L M α S_H γ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    {η₁ η₂ : LInfR3 X} (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂)
    (hδ0 : 0 < δ) (hδle : δ ≤ elemFullNoiseLevel3D k R L M α γ)
    (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    (‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ)) ∧
    (‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1 →
      ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1 →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        min (16 / Real.sqrt (3 * k) * δ + 4 * Real.pi ^ α * S_H * k ^ (-α))
          (fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ))) := by
  have hlog : ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ) :=
    norm_sub_le_log_full3D_elementary hk hX hR hXsub hRL hα hSH hγ h₁ h₂ hδ0 hδle hdata
  refine ⟨hlog, fun hb₁ hb₂ => le_min ?_ hlog⟩
  have hsob := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have hhf := highFreq_born_sobolev_stability_3D hX hR hk hXsub hα (by positivity : 0 ≤ 2 * S_H)
    hδ0.le hb₁ hb₂ hsob (fun ω θ hω hθ => hdata θ ω hθ hω)
  linarith

/-- **High-frequency `Ḣ^s` stability (3D, `0 ≤ s ≤ α`):**
interpolating `highFreq_born_sobolev_stability_3D` against `HasSobolevBound α S_H` at `t = k / π`
yields an explicit algebraic `Ḣ^s` bound whose Sobolev tail `S_H² * (k / π)^(2(s - α)) → 0` for
every `0 ≤ s < α`. -/
theorem highFreq_sobolev_Hs_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k α s S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hα : 0 < α) (hs0 : 0 ≤ s) (hsα : s ≤ α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {η₁ η₂ : LInfR3 X}
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ∫ ζ : R3, ‖ζ‖ ^ (2 * s) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤
      (k / Real.pi) ^ (2 * s) *
        (16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α)) ^ 2 +
      (k / Real.pi) ^ (2 * (s - α)) * S_H ^ 2 := by
  have hpi := Real.pi_pos
  have ht : 0 < k / Real.pi := by positivity
  have hmem := memLp_two_contrastExt hX hR hXsub (η₁ - η₂)
  have h1 := integrable_contrastExt hX hR hXsub (η₁ - η₂)
  have hW := hsob.integral_weighted_le h1 hmem hs0 hsα ht
  have hL2 := highFreq_born_sobolev_stability_3D hX hR hk hXsub hα hSH hδ h₁ h₂ hsob hdata
  have hsq : ∫ x : R3, ‖contrastExt X (η₁ - η₂) x‖ ^ 2 ≤
      (16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α)) ^ 2 := by
    rw [← norm_toLp_sq_eq_integral hmem]
    exact pow_le_pow_left₀ (norm_nonneg _) hL2 2
  calc ∫ ζ : R3, ‖ζ‖ ^ (2 * s) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2
      ≤ (k / Real.pi) ^ (2 * s) * (∫ x : R3, ‖contrastExt X (η₁ - η₂) x‖ ^ 2) +
          (k / Real.pi) ^ (2 * (s - α)) * S_H ^ 2 := hW
    _ ≤ (k / Real.pi) ^ (2 * s) *
          (16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α)) ^ 2 +
          (k / Real.pi) ^ (2 * (s - α)) * S_H ^ 2 := by
        have hp : 0 ≤ (k / Real.pi) ^ (2 * s) := by positivity
        gcongr

/-- The `Ḣ^s` Sobolev tail `(k / π)^(2(s - α)) * S_H²` vanishes as `k → ∞` for `s < α`. -/
theorem tendsto_highFreq_Hs_tail_zero {s α : ℝ} (hsα : s < α) (S_H : ℝ) :
    Tendsto (fun k : ℝ => (k / Real.pi) ^ (2 * (s - α)) * S_H ^ 2) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have hpos : 0 < 2 * (α - s) := by linarith
  have hdiv : Tendsto (fun k : ℝ => k / Real.pi) atTop atTop :=
    tendsto_id.atTop_div_const hpi
  have h1 := ((tendsto_rpow_neg_atTop hpos).comp hdiv).mul_const (S_H ^ 2)
  have heq : (fun k : ℝ => (k / Real.pi) ^ (-(2 * (α - s))) * S_H ^ 2) =
      fun k : ℝ => (k / Real.pi) ^ (2 * (s - α)) * S_H ^ 2 := by
    funext k; congr 2; ring
  dsimp only [Function.comp_apply] at h1
  rw [heq, zero_mul] at h1
  exact h1

end HybridAndHs

/-! ### Section 4: high-frequency increasing stability 3D closed-form capstone -/

section Capstone

/-- **AH6 Capstone (`high_frequency_increasing_stability_closed_form_capstone`):**
1. Zero-visibility nonlinear high-frequency Sobolev stability (`16/√(3k) * δ + 2 π^α S_H k^(-α)`),
   vanishing limit as `k → ∞`, and automatic Ewald visibility margin `1/2` for high `k`.
2. Schrödinger potential scaling (`q = k² η`) — exact Born stability, optimal-`k(δ)` Hölder
   collapse at exponent `2α / (2α + 3)`, and exact nonlinear Lippmann–Schwinger stability.
3. Global hybrid stability (`min` of high-`k` Born bound and unconditional passive CGO log bound).
4. High-frequency `Ḣ^s` stability (`0 ≤ s ≤ α`) with vanishing Sobolev tail for `s < α`. -/
theorem high_frequency_increasing_stability_closed_form_capstone :
    (∀ {X : Set R3} (hX : MeasurableSet X) {R k α S_H δ : ℝ} (hR : 0 < R) (_hk : 0 < k)
      (hXsub : X ⊆ closedBall (0 : R3) R) (_hα : 0 < α) (_hSH : 0 ≤ S_H) (_hδ : 0 ≤ δ)
      {η₁ η₂ : LInfR3 X},
      ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1 →
      ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1 →
      HasSobolevBound α S_H (contrastExt X (η₁ - η₂)) →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α)) ∧
    (∀ {α : ℝ}, 0 < α → ∀ S_H δ : ℝ,
      Tendsto (fun k : ℝ => 16 / Real.sqrt (3 * k) * δ + 2 * Real.pi ^ α * S_H * k ^ (-α))
        atTop (𝓝 0)) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R α S_H δ : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (_hα : 0 < α) (_hSH : 0 < S_H) (_hδ : 0 < δ)
      {q₁ q₂ : LInfR3 X},
      HasSobolevBound α S_H (contrastExt X (q₁ - q₂)) →
      (let k := elemOptFreqSchrodinger α S_H δ
        ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₁) ω θ -
          bornFarField k (((k ^ 2 : ℝ)⁻¹ : ℂ) • lInfToSupportedL2 hX hR hXsub q₂) ω θ‖ ≤ δ) →
      ‖contrastExtL2 hX hR hXsub (q₁ - q₂)‖ ≤
        (8 / Real.sqrt 3 + 1) * (Real.pi ^ α * S_H) ^ (3 / (2 * α + 3)) *
          δ ^ (2 * α / (2 * α + 3))) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {k R L M α S_H γ δ : ℝ} (_hk : 0 < k) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (_hRL : 2 * R < L) (_hα : 0 < α) (_hSH : 0 ≤ S_H)
      (_hγ : 0 < γ) {η₁ η₂ : LInfR3 X},
      InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
      0 < δ → δ ≤ elemFullNoiseLevel3D k R L M α γ →
      FarFieldClose3D k hX hR hXsub η₁ η₂ δ →
      (‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ)) ∧
      (‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ elemBornRadius3D k R 1 →
        ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ elemBornRadius3D k R 1 →
        ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
          min (16 / Real.sqrt (3 * k) * δ + 4 * Real.pi ^ α * S_H * k ^ (-α))
            (fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ)))) :=
  ⟨fun {_} hX {_ _ _ _ _} hR hk hXsub hα hSH hδ {_ _} h₁ h₂ hsob hdata =>
      highFreq_born_sobolev_stability_3D hX hR hk hXsub hα hSH hδ h₁ h₂ hsob hdata,
    fun {_} hα S_H δ => tendsto_highFreq_bound_zero hα S_H δ,
    fun {_} hX {_ _ _ _} hR hXsub hα hSH hδ {_ _} hsob hdata =>
      schrodinger_optFreq_holder_collapse_3D hX hR hXsub hα hSH hδ hsob hdata,
    fun {_} hX {_ _ _ _ _ _ _ _} hk hR hXsub hRL hα hSH hγ {_ _} h₁ h₂ hδ0 hδle hdata =>
      hybrid_global_highFreq_stability_3D hX hk hR hXsub hRL hα hSH hγ h₁ h₂ hδ0 hδle hdata⟩

end Capstone

end MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D
