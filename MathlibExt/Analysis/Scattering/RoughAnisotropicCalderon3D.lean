/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# Rough 3D Anisotropic Calderón Inverse Conductivity Problem (AH36)

Extends `RealAnalyticAnisotropicCalderon3D` (AH33), `DKSUAnisotropicCalderon3D` (AH34), and
`RoughCalderonUnrestricted3D` (AH35) to **rough 3D anisotropic conductivities** across all three
provable regimes with **100% explicit closed-form constants** and zero existential parameters.

**Honest Mathematical Scope:** The general smooth (or rough `C^{0,α}` / Lipschitz) 3D anisotropic
Calderón uniqueness problem up to boundary-fixing diffeomorphism *without* real-analyticity or
CTA/product geometric structure remains a famous **open problem** in inverse problems. This module
formalizes the three major provable rough 3D anisotropic regimes:

1. **Rough `C^{0,α}` 3D Anisotropic Boundary Value Determination in Boundary Normal Gauge
   (`Section 1`, Brown 2001 / Alessandrini 1990):**
   - Requires **zero derivatives** on `A` (only `C^{0,α}` Hölder continuity at `p₀ = (x₀, -L/2)`
     and uniform ellipticity).
   - Uses a constructive 1-term real oscillatory boundary quasimode pair `(w_c, w_s)` built from
     `polyMollifier1D` (`C²`) and the degree-7 polynomial cutoff `smoothstep7` (`C³`), with exact
     pointwise `sin² + cos² = 1` cancellation of all phase cross-terms, elementary FTC exponential
     moment bounds, and single normal integration by parts (`H^{-1}` cancellation of the constant
     coefficient residual).
   - Proves the **explicit closed-form `C^{0,α}` boundary energy asymptotic**
     `rough_holder_aniso_bdry_energy_asymp_3D` (directly reusable for quantitative boundary
     stability in AH37) and **exact boundary value uniqueness**
     `rough_holder_aniso_bdry_determination_3D` (`A₁(p₀) = A₂(p₀)`).
2. **Rough `C^{0,α}` / `C^{1,α}` Conformal Factor Recovery on Curved 3D CTA Anisotropic Manifolds
   (`Section 2`):**
   - Combines `mollify3D` (`AH35`) with the curved 3D CTA operator `ctaAnisoMat μ c` (`AH34`)
     for `g_c = c(x)² (dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²))`.
   - Proves the explicit closed-form `L^∞` bound `norm_ctaPotential_mollify3D_le_holder`, the
     zero-smoothness curved weak-to-mollified perturbation estimate
     `cta_weak_to_mollified_alessandrini_perturb_3D`, unified explicit closed-form `L²(Q_L)`
     stability `rough_cta_curved_anisotropic_stability_3D` (covering both logarithmic and curved
     DKSU double-logarithmic schedules), and rough CTA uniqueness
     `rough_cta_curved_anisotropic_uniqueness_3D`.
3. **Kohn–Vogelius (1985) Piecewise Real-Analytic 3D Anisotropic Metrics with Jump Interfaces
   (`Section 3`):**
   - Defines `anisoJumpCond A_bg c D x := (1 + D.indicator (fun _ => c) x) • A_bg x`, proves
     uniform ellipticity preservation `isAnisoElliptic_anisoJumpCond`, exact anisotropic jump
     Alessandrini identity `aniso_jump_alessandrini_identity_3D`, jump-amplitude and nested
     uniqueness `aniso_jump_amplitude_and_nested_uniqueness_3D`, anisotropic Isakov singular
     Green-function blowup & exposed-inclusion uniqueness
     `aniso_isakov_exposed_inclusion_uniqueness_3D`, and the full Kohn–Vogelius piecewise
     real-analytic 3D anisotropic theorem `kohn_vogelius_piecewise_analytic_aniso_3D`.
4. **Capstone (`Section 4`):** `rough_anisotropic_calderon_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3

/-! ## Section 1: Rough `C^{0,α}` 3D anisotropic boundary value determination -/

section RoughAnisoBoundaryDetermination

/-! ### 1A. Elementary `C³` degree-7 polynomial cutoff & exponential moment bounds -/

/-- Degree-7 polynomial cutoff on `ℝ`: `1` on `(-∞, 0]`, `1 - 35 v⁴ + 84 v⁵ - 70 v⁶ + 20 v⁷`
on `(0, 1)`, and `0` on `[1, ∞)`. Globally `ContDiff ℝ 3` with explicit derivative bounds. -/
noncomputable def smoothstep7 (v : ℝ) : ℝ :=
  if v ≤ 0 then 1
  else if v < 1 then 1 - 35 * v ^ 4 + 84 * v ^ 5 - 70 * v ^ 6 + 20 * v ^ 7
  else 0

/-- First derivative `-140 v³ (1 - v)³` of `smoothstep7` on `(0, 1)` (`0` outside). -/
noncomputable def smoothstep7_d1 (v : ℝ) : ℝ :=
  if 0 < v ∧ v < 1 then -140 * v ^ 3 * (1 - v) ^ 3 else 0

/-- Second derivative `-420 v² (1 - v)² (1 - 2 v)` of `smoothstep7` on `(0, 1)` (`0` outside). -/
noncomputable def smoothstep7_d2 (v : ℝ) : ℝ :=
  if 0 < v ∧ v < 1 then -420 * v ^ 2 * (1 - v) ^ 2 * (1 - 2 * v) else 0

/-- Third derivative `-840 v (1 - v) (1 - 5 v + 5 v²)` of `smoothstep7` on `(0, 1)`. -/
noncomputable def smoothstep7_d3 (v : ℝ) : ℝ :=
  if 0 < v ∧ v < 1 then -840 * v * (1 - v) * (1 - 5 * v + 5 * v ^ 2) else 0

private lemma hasDerivAt_piecewise_01 {f f' p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ v, HasDerivAt p (p' v) v)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0)
    (hf : ∀ v, f v = if v ≤ 0 then c₀ else if v < 1 then p v else c₁)
    (hf' : ∀ v, f' v = if 0 < v ∧ v < 1 then p' v else 0) (v : ℝ) :
    HasDerivAt f (f' v) v := by
  by_cases hlt0 : v < 0
  · have hev : f =ᶠ[𝓝 v] fun _ => c₀ := by
      filter_upwards [isOpen_Iio.mem_nhds hlt0] with u hu
      have hu0 : u < 0 := hu
      rw [hf u, ite_eq_left (le_of_lt hu0)]
    have hv' : f' v = 0 := by rw [hf' v, ite_eq_right (by intro h; linarith [h.1])]
    rw [hv']; exact (hasDerivAt_const v c₀).congr_of_eventuallyEq hev
  · push Not at hlt0
    by_cases hgt1 : 1 < v
    · have hev : f =ᶠ[𝓝 v] fun _ => c₁ := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt1] with u hu
        have hu1 : 1 < u := hu
        rw [hf u, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have hv' : f' v = 0 := by rw [hf' v, ite_eq_right (by intro h; linarith [h.2])]
      rw [hv']; exact (hasDerivAt_const v c₁).congr_of_eventuallyEq hev
    · push Not at hgt1
      by_cases hv0 : v = 0
      · subst hv0
        have hv' : f' 0 = 0 := by rw [hf' 0, ite_eq_right (by intro h; linarith [h.1])]
        rw [hv', hasDerivAt_iff_tendsto_slope_zero]
        have hleft : Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t < 0 := ht
          simp [hf, ht0.le]
        have hright : Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 0) := by
          have hp0' := hasDerivAt_iff_tendsto_slope_zero.mp (hp 0)
          rw [hp0, hp'0] at hp0'
          refine (hp0'.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
          have ht0 : ¬ t ≤ 0 := not_le.mpr ht.1
          simp [hf, ht0, ht.2]
        have hjoin := hleft.sup hright
        rwa [← nhdsWithin_union, Set.Iio_union_Ioi] at hjoin
      · by_cases hv1 : v = 1
        · subst hv1
          have hv' : f' 1 = 0 := by rw [hf' 1, ite_eq_right (by intro h; linarith [h.2])]
          rw [hv', hasDerivAt_iff_tendsto_slope_zero]
          have h3 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
          have hright : Tendsto (fun t : ℝ => t⁻¹ • (f (1 + t) - f 1)) (𝓝[>] 0) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht0 : (0 : ℝ) < t := ht
            have h1 : ¬ (1 + t ≤ 0) := by linarith
            have h2 : ¬ (1 + t < 1) := by linarith
            simp [hf, h1, h2, h3]
          have hleft : Tendsto (fun t : ℝ => t⁻¹ • (f (1 + t) - f 1)) (𝓝[<] 0) (𝓝 0) := by
            have hp1' := hasDerivAt_iff_tendsto_slope_zero.mp (hp 1)
            rw [hp1, hp'1] at hp1'
            refine (hp1'.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_lt ht)).congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
            have h1 : ¬ (1 + t ≤ 0) := by linarith [ht.1]
            have h2 : 1 + t < 1 := by linarith [ht.2]
            simp [hf, h1, h2, h3]
          have hjoin := hleft.sup hright
          rwa [← nhdsWithin_union, Set.Iio_union_Ioi] at hjoin
        · have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hlt0 (Ne.symm hv0), lt_of_le_of_ne hgt1 hv1⟩
          have hev : f =ᶠ[𝓝 v] p := by
            filter_upwards [isOpen_Ioo.mem_nhds hv_mem] with u hu
            rw [hf u, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]
          have hv' : f' v = p' v := by rw [hf' v, ite_eq_left ⟨hv_mem.1, hv_mem.2⟩]
          rw [hv']; exact (hp v).congr_of_eventuallyEq hev

theorem hasDerivAt_smoothstep7 (v : ℝ) : HasDerivAt smoothstep7 (smoothstep7_d1 v) v := by
  refine hasDerivAt_piecewise_01
    (p := fun u => 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7)
    (p' := fun u => -140 * u ^ 3 * (1 - u) ^ 3)
    (c₀ := 1) (c₁ := 0)
    (fun u => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => rfl) (fun _ => rfl) v
  have h4 := (hasDerivAt_pow 4 u).const_mul 35
  have h5 := (hasDerivAt_pow 5 u).const_mul 84
  have h6 := (hasDerivAt_pow 6 u).const_mul 70
  have h7 := (hasDerivAt_pow 7 u).const_mul 20
  exact (((((hasDerivAt_const u (1 : ℝ)).sub h4).add h5).sub h6).add h7).congr_deriv (by ring)

theorem hasDerivAt_smoothstep7_d1 (v : ℝ) : HasDerivAt smoothstep7_d1 (smoothstep7_d2 v) v := by
  refine hasDerivAt_piecewise_01
    (p := fun u => -140 * u ^ 3 * (1 - u) ^ 3)
    (p' := fun u => -420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u))
    (c₀ := 0) (c₁ := 0)
    (fun u => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u => by
      unfold smoothstep7_d1
      by_cases h0 : u ≤ 0
      · rw [ite_eq_left h0, ite_eq_right (by intro h; linarith [h.1])]
      · push Not at h0
        rw [ite_eq_right (not_le.mpr h0)]
        by_cases h1 : u < 1
        · rw [ite_eq_left h1, ite_eq_left ⟨h0, h1⟩]
        · rw [ite_eq_right h1, ite_eq_right (by intro h; exact h1 h.2)])
    (fun _ => rfl) v
  have h1 := (hasDerivAt_pow 3 u).const_mul (-140 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    simpa [Nat.cast_ofNat] using ha.fun_pow 3
  exact (h1.fun_mul h2).congr_deriv (by ring)

theorem hasDerivAt_smoothstep7_d2 (v : ℝ) : HasDerivAt smoothstep7_d2 (smoothstep7_d3 v) v := by
  refine hasDerivAt_piecewise_01
    (p := fun u => -420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u))
    (p' := fun u => -840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2))
    (c₀ := 0) (c₁ := 0)
    (fun u => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u => by
      unfold smoothstep7_d2
      by_cases h0 : u ≤ 0
      · rw [ite_eq_left h0, ite_eq_right (by intro h; linarith [h.1])]
      · push Not at h0
        rw [ite_eq_right (not_le.mpr h0)]
        by_cases h1 : u < 1
        · rw [ite_eq_left h1, ite_eq_left ⟨h0, h1⟩]
        · rw [ite_eq_right h1, ite_eq_right (by intro h; exact h1 h.2)])
    (fun _ => rfl) v
  have h1 := (hasDerivAt_pow 2 u).const_mul (-420 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - u) * (-1)) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    simpa [Nat.cast_ofNat] using ha.fun_pow 2
  have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul (2 : ℝ))
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by ring)

theorem continuous_smoothstep7_d3 : Continuous smoothstep7_d3 := by
  rw [continuous_iff_continuousAt]
  intro v
  have hp : Continuous (fun u : ℝ => -840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2)) := by fun_prop
  by_cases hlt0 : v < 0
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) v).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt0] with u hu
    have hu0 : u < 0 := hu
    unfold smoothstep7_d3; rw [ite_eq_right (by intro h; linarith [h.1])]
  · push Not at hlt0
    by_cases hgt1 : 1 < v
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) v).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt1] with u hu
      have hu1 : 1 < u := hu
      unfold smoothstep7_d3; rw [ite_eq_right (by intro h; linarith [h.2])]
    · push Not at hgt1
      by_cases hv0 : v = 0
      · subst hv0
        rw [ContinuousAt, show smoothstep7_d3 0 = 0 by simp [smoothstep7_d3]]
        rw [Metric.tendsto_nhds_nhds]
        intro ε hε
        have hp0 : Tendsto (fun u : ℝ => -840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2))
            (𝓝 0) (𝓝 0) := by
          have h := hp.continuousAt (x := (0 : ℝ))
          rw [ContinuousAt, show (-840 : ℝ) * 0 * (1 - 0) * (1 - 5 * 0 + 5 * 0 ^ 2) = 0 by
            norm_num] at h
          exact h
        obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hp0 ε hε
        refine ⟨δ, hδ, fun u hu => ?_⟩
        unfold smoothstep7_d3
        split_ifs
        · exact hball hu
        · simpa using hε
      · by_cases hv1 : v = 1
        · subst hv1
          rw [ContinuousAt, show smoothstep7_d3 1 = 0 by simp [smoothstep7_d3]]
          rw [Metric.tendsto_nhds_nhds]
          intro ε hε
          have hp1 : Tendsto (fun u : ℝ => -840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2))
              (𝓝 1) (𝓝 0) := by
            have h := hp.continuousAt (x := (1 : ℝ))
            rw [ContinuousAt, show (-840 : ℝ) * 1 * (1 - 1) * (1 - 5 * 1 + 5 * 1 ^ 2) = 0 by
              norm_num] at h
            exact h
          obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hp1 ε hε
          refine ⟨δ, hδ, fun u hu => ?_⟩
          unfold smoothstep7_d3
          split_ifs
          · exact hball hu
          · simpa using hε
        · have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hlt0 (Ne.symm hv0), lt_of_le_of_ne hgt1 hv1⟩
          refine hp.continuousAt.congr ?_
          filter_upwards [isOpen_Ioo.mem_nhds hv_mem] with u hu
          unfold smoothstep7_d3; rw [ite_eq_left ⟨hu.1, hu.2⟩]

/-- `smoothstep7` is globally `ContDiff ℝ 3`. -/
theorem contDiff_smoothstep7 : ContDiff ℝ 3 smoothstep7 := by
  have hd3 : ContDiff ℝ 0 smoothstep7_d3 := contDiff_zero.mpr continuous_smoothstep7_d3
  have hd2 : ContDiff ℝ 1 smoothstep7_d2 :=
    (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨fun v => (hasDerivAt_smoothstep7_d2 v).differentiableAt, fun h => by simp at h, by
        rwa [show deriv smoothstep7_d2 = smoothstep7_d3 from
          funext fun v => (hasDerivAt_smoothstep7_d2 v).deriv]⟩
  have hd1 : ContDiff ℝ 2 smoothstep7_d1 :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun v => (hasDerivAt_smoothstep7_d1 v).differentiableAt, fun h => by simp at h, by
        rwa [show deriv smoothstep7_d1 = smoothstep7_d2 from
          funext fun v => (hasDerivAt_smoothstep7_d1 v).deriv]⟩
  exact (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun v => (hasDerivAt_smoothstep7 v).differentiableAt, fun h => by simp at h, by
      rwa [show deriv smoothstep7 = smoothstep7_d1 from
        funext fun v => (hasDerivAt_smoothstep7 v).deriv]⟩

theorem smoothstep7_eq_one_of_le_zero {v : ℝ} (hv : v ≤ 0) : smoothstep7 v = 1 := by
  unfold smoothstep7; rw [ite_eq_left hv]

theorem smoothstep7_eq_zero_of_ge_one {v : ℝ} (hv : 1 ≤ v) : smoothstep7 v = 0 := by
  unfold smoothstep7; rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hv)]

theorem smoothstep7_bounds (v : ℝ) : 0 ≤ smoothstep7 v ∧ smoothstep7 v ≤ 1 := by
  unfold smoothstep7
  split_ifs with h0 h1
  · exact ⟨by norm_num, le_rfl⟩
  · push Not at h0
    have ha : 0 ≤ v := h0.le
    have hb : 0 ≤ 1 - v := by linarith
    have hnonneg : 0 ≤ (1 - v) ^ 4 * (1 + 4 * v + 10 * v ^ 2 + 20 * v ^ 3) := by positivity
    have hle1 : 0 ≤ v ^ 4 * (35 * (1 - v) ^ 3 + 21 * v * (1 - v) ^ 2 +
        7 * v ^ 2 * (1 - v) + v ^ 3) := by positivity
    constructor <;> linarith
  · exact ⟨le_rfl, by norm_num⟩

theorem abs_smoothstep7_d1_le (v : ℝ) : |smoothstep7_d1 v| ≤ 35 / 16 := by
  unfold smoothstep7_d1
  split_ifs with h
  · have hq : 0 ≤ v * (1 - v) ∧ v * (1 - v) ≤ 1 / 4 :=
      ⟨by nlinarith [h.1, h.2], by nlinarith [sq_nonneg (v - 1 / 2)]⟩
    have hpow : (v * (1 - v)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hq.1 hq.2 3
    have heq : -140 * v ^ 3 * (1 - v) ^ 3 = -(140 * (v * (1 - v)) ^ 3) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq.1 3))]
    nlinarith
  · norm_num

theorem abs_smoothstep7_d2_le (v : ℝ) : |smoothstep7_d2 v| ≤ 105 / 4 := by
  unfold smoothstep7_d2
  split_ifs with h
  · have hq : 0 ≤ v * (1 - v) ∧ v * (1 - v) ≤ 1 / 4 :=
      ⟨by nlinarith [h.1, h.2], by nlinarith [sq_nonneg (v - 1 / 2)]⟩
    have hpow : (v * (1 - v)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
    have hlin : |1 - 2 * v| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    have heq : -420 * v ^ 2 * (1 - v) ^ 2 * (1 - 2 * v) =
        -(420 * (v * (1 - v)) ^ 2) * (1 - 2 * v) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq.1 2))]
    calc 420 * (v * (1 - v)) ^ 2 * |1 - 2 * v|
        ≤ 420 * (1 / 4 : ℝ) ^ 2 * 1 := mul_le_mul (by linarith) hlin (abs_nonneg _) (by positivity)
      _ = 105 / 4 := by norm_num
  · norm_num

theorem abs_smoothstep7_d3_le (v : ℝ) : |smoothstep7_d3 v| ≤ 210 := by
  unfold smoothstep7_d3
  split_ifs with h
  · have hq : 0 ≤ v * (1 - v) ∧ v * (1 - v) ≤ 1 / 4 :=
      ⟨by nlinarith [h.1, h.2], by nlinarith [sq_nonneg (v - 1 / 2)]⟩
    have hpoly : |1 - 5 * v + 5 * v ^ 2| ≤ 1 := by
      have heq : 1 - 5 * v + 5 * v ^ 2 = 1 - 5 * (v * (1 - v)) := by ring
      rw [heq, abs_le]; constructor <;> linarith [hq.1, hq.2]
    have heq : -840 * v * (1 - v) * (1 - 5 * v + 5 * v ^ 2) =
        -(840 * (v * (1 - v))) * (1 - 5 * v + 5 * v ^ 2) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hq.1)]
    calc 840 * (v * (1 - v)) * |1 - 5 * v + 5 * v ^ 2|
        ≤ 840 * (1 / 4 : ℝ) * 1 := mul_le_mul (by linarith) hpoly (abs_nonneg _) (by positivity)
      _ = 210 := by norm_num
  · norm_num

/-- Exact rational `L²` norm squared of `polyMollifier1D`:
`∫_{-1}^1 (polyMollifier1D t)² dt = 350 / 429`. -/
theorem integral_sq_polyMollifier1D_eq :
    ∫ t in (-1 : ℝ)..1, (polyMollifier1D t) ^ 2 = 350 / 429 := by
  have hcongr : Set.EqOn (fun t : ℝ => (polyMollifier1D t) ^ 2)
      (fun t : ℝ => (1225 / 1024 : ℝ) *
        (1 - 6 * t ^ 2 + 15 * t ^ 4 - 20 * t ^ 6 + 15 * t ^ 8 - 6 * t ^ 10 + t ^ 12))
      (Set.uIcc (-1 : ℝ) 1) := fun t ht => by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have habs : |t| ≤ 1 := abs_le.mpr ht
    dsimp only; unfold polyMollifier1D; rw [ite_eq_left habs]; ring
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t => (1225 / 1024 : ℝ) *
    (t - 2 * t ^ 3 + 3 * t ^ 5 - (20 / 7 : ℝ) * t ^ 7 + (5 / 3 : ℝ) * t ^ 9 -
      (6 / 11 : ℝ) * t ^ 11 + (1 / 13 : ℝ) * t ^ 13)
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F
      ((1225 / 1024 : ℝ) *
        (1 - 6 * t ^ 2 + 15 * t ^ 4 - 20 * t ^ 6 + 15 * t ^ 8 - 6 * t ^ 10 + t ^ 12)) t :=
    fun t _ => by
      dsimp only [F]
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).const_mul (3 : ℝ)
      have h7 := (hasDerivAt_pow 7 t).const_mul (20 / 7 : ℝ)
      have h9 := (hasDerivAt_pow 9 t).const_mul (5 / 3 : ℝ)
      have h11 := (hasDerivAt_pow 11 t).const_mul (6 / 11 : ℝ)
      have h13 := (hasDerivAt_pow 13 t).const_mul (1 / 13 : ℝ)
      exact (((((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13).const_mul
        (1225 / 1024 : ℝ)).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => (1225 / 1024 : ℝ) *
      (1 - 6 * t ^ 2 + 15 * t ^ 4 - 20 * t ^ 6 + 15 * t ^ 8 - 6 * t ^ 10 + t ^ 12)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
  dsimp only [F]; norm_num

/-- Exact elementary integral `∫_0^T e^{-c t} dt = (1 - e^{-c T}) / c`. -/
theorem integral_exp_neg_mul_eq {c T : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..T, Real.exp (-c * t) = (1 - Real.exp (-c * T)) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u => -Real.exp (-c * u) / c) (Real.exp (-c * t)) t := fun t _ => by
    have hlin : HasDerivAt (fun u : ℝ => -c * u) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h1 := hlin.exp
    exact (h1.fun_neg.div_const c).congr_deriv (by field_simp [hc.ne'])
  have hc_cont : Continuous (fun t : ℝ => Real.exp (-c * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_cont.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Elementary bound `∫_0^T e^{-c t} dt ≤ 1 / c` (`c > 0`, `T ≥ 0`). -/
theorem integral_exp_neg_mul_le {c T : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..T, Real.exp (-c * t) ≤ 1 / c := by
  rw [integral_exp_neg_mul_eq hc]
  have he : 0 < Real.exp (-c * T) := Real.exp_pos _
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Elementary bound `∫_0^T t e^{-c t} dt ≤ 1 / c²` (`c > 0`, `T ≥ 0`). -/
theorem integral_mul_exp_neg_mul_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t * Real.exp (-c * t) ≤ 1 / c ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u => -(c * u + 1) * Real.exp (-c * u) / c ^ 2)
        (t * Real.exp (-c * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => -(c * u + 1)) (-c) t := by
      simpa using (((hasDerivAt_id t).const_mul c).add_const 1).fun_neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-c * u)) (Real.exp (-c * t) * (-c)) t := by
      have hl : HasDerivAt (fun u : ℝ => -c * u) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact hl.exp
    exact ((h1.fun_mul h2).div_const (c ^ 2)).congr_deriv (by field_simp [hc.ne']; ring)
  have hc_cont : Continuous (fun t : ℝ => t * Real.exp (-c * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_cont.intervalIntegrable _ _)]
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  have hnn : 0 ≤ (c * T + 1) * Real.exp (-c * T) := by positivity
  have heq : -(c * T + 1) * Real.exp (-c * T) / c ^ 2 - -1 / c ^ 2 =
      (1 - (c * T + 1) * Real.exp (-c * T)) / c ^ 2 := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Elementary bound `∫_0^T t² e^{-c t} dt ≤ 2 / c³` (`c > 0`, `T ≥ 0`). -/
theorem integral_sq_mul_exp_neg_mul_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-c * t) ≤ 2 / c ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u => -((c * u) ^ 2 + 2 * c * u + 2) * Real.exp (-c * u) / c ^ 3)
        (t ^ 2 * Real.exp (-c * t)) t := fun t _ => by
    have hlin : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hlin2 : HasDerivAt (fun u : ℝ => 2 * c * u) (2 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * c)
    have h1 : HasDerivAt (fun u : ℝ => -((c * u) ^ 2 + 2 * c * u + 2))
        (-(2 * (c * t) * c + 2 * c)) t := by
      simpa [Nat.cast_ofNat] using (((hlin.fun_pow 2).fun_add hlin2).add_const 2).fun_neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-c * u)) (Real.exp (-c * t) * (-c)) t := by
      have hl : HasDerivAt (fun u : ℝ => -c * u) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact hl.exp
    exact ((h1.fun_mul h2).div_const (c ^ 3)).congr_deriv (by field_simp [hc.ne']; ring)
  have hc_cont : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-c * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_cont.intervalIntegrable _ _)]
  simp only [mul_zero, zero_pow two_ne_zero, zero_add, Real.exp_zero, mul_one]
  have hnn : 0 ≤ ((c * T) ^ 2 + 2 * c * T + 2) * Real.exp (-c * T) := by positivity
  have heq : -((c * T) ^ 2 + 2 * c * T + 2) * Real.exp (-c * T) / c ^ 3 - -2 / c ^ 3 =
      (2 - ((c * T) ^ 2 + 2 * c * T + 2) * Real.exp (-c * T)) / c ^ 3 := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Exact real 3D box Fubini formula for `boxSetND b3 L`. -/
theorem integral_boxSetND_3D_real {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ u₀ in (-L / 2)..(L / 2), ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2),
        f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) := by
  have hfc : Continuous (fun x : R3 => ((f x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf
  have hC := congrArg Complex.re (integral_boxSetND_3D_eq hL hfc)
  have hL_pull : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)).re = ∫ x in boxSetND b3 L, f x := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrableOn_boxSetND_of_continuous b3 L hfc)]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => rfl
  have hf3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      f (pt3 (p.1.1 • e2 0 + p.1.2 • e2 1) p.2)) := by
    refine hf.comp ?_; unfold pt3; fun_prop
  have hf3c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ((f (pt3 (p.1.1 • e2 0 + p.1.2 • e2 1) p.2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hf3
  have hcy : Continuous (fun p : ℝ × ℝ =>
      ∫ z in (-L / 2)..(L / 2), ((f (pt3 (p.1 • e2 0 + p.2 • e2 1) z) : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf3c _ _
  have hcx : Continuous (fun u₀ : ℝ => ∫ u₁ in (-L / 2)..(L / 2),
      ∫ z in (-L / 2)..(L / 2), ((f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcy _ _
  rw [hL_pull] at hC
  rw [hC, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (hcx.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u₀ _ => ?_
  have hy_int : IntervalIntegrable (fun u₁ : ℝ =>
      ∫ z in (-L / 2)..(L / 2), ((f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ))
      volume (-L / 2) (L / 2) :=
    (hcy.comp ((continuous_const (y := u₀)).prodMk continuous_id)).intervalIntegrable _ _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hy_int]
  refine intervalIntegral.integral_congr fun u₁ _ => ?_
  have hz_int : IntervalIntegrable (fun z : ℝ =>
      ((f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ)) volume (-L / 2) (L / 2) :=
    (hf3c.comp
      ((continuous_const (y := (u₀, u₁))).prodMk continuous_id)).intervalIntegrable _ _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hz_int]
  exact intervalIntegral.integral_congr fun _ _ => rfl

/-! ### 1B. Weak real anisotropic Dirichlet energy & 1-term oscillatory boundary quasimode pair -/

/-- Real weak anisotropic Dirichlet bilinear form on `Q_L`:
`∫_{Q_L} (∇u)ᵀ A(x) (∇v) dx` (requires zero differentiability on `A`). -/
noncomputable def anisoWeakBilin (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℝ) : ℝ :=
  anisoWeakEnergy (boxSetND b3 L) A u v

/-- Predicate asserting a real function `e : R3 → ℝ` vanishes on all 6 faces of `∂Q_L`. -/
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Predicate asserting real functions `u, v : R3 → ℝ` share identical traces on `∂Q_L`. -/
def HasSameBdryTraceR (L : ℝ) (u v : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = v (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = v (boxPoint b3 j (-L / 2) y)

/-- Weak `A`-harmonicity on `Q_L` (zero differentiability required on `A`):
`∫_{Q_L} (∇u)ᵀ A (∇e) dx = 0` for every `C²` test function `e` vanishing on `∂Q_L`. -/
def IsWeakAnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (u : R3 → ℝ) : Prop :=
  ∀ e : R3 → ℝ, ContDiff ℝ 2 e → VanishesBoxBdryR L e → anisoWeakBilin L A u e = 0

/-- Equal weak anisotropic DtN quadratic forms on `Q_L` (zero differentiability required on
`A₁, A₂`): every `C²` boundary datum `g` admits `C²` weak solutions `u₁, u₂` with matching
traces on `∂Q_L` and `anisoWeakBilin L A₁ u₁ u₁ = anisoWeakBilin L A₂ u₂ u₂`. -/
def HasEqualWeakAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ g : R3 → ℝ, ContDiff ℝ 2 g →
    ∃ u₁ u₂ : R3 → ℝ, ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧
      IsWeakAnisoHarmonic L A₁ u₁ ∧ IsWeakAnisoHarmonic L A₂ u₂ ∧
      HasSameBdryTraceR L u₁ g ∧ HasSameBdryTraceR L u₂ g ∧
      anisoWeakBilin L A₁ u₁ u₁ = anisoWeakBilin L A₂ u₂ u₂

private lemma continuous_gradVec_coord {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 3) :
    Continuous (fun x => gradVec u x i) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

private lemma integrableOn_anisoWeakBilin {L : ℝ} {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    IntegrableOn (fun x => dotProduct (gradVec u x) ((A x).mulVec (gradVec v x)))
      (boxSetND b3 L) volume := by
  have hcont : Continuous (fun x => dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))) := by
    have heq : (fun x => dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3, gradVec u x i * (A x i j * gradVec v x j) := by
      funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_gradVec_coord hu i).mul ((hA i j).mul (continuous_gradVec_coord hv j))
  exact Complex.reCLM.integrable_comp
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcont))

/-- **Exact Weak Dirichlet Energy Gap Identity (Dirichlet Minimization Principle):**
for any continuous symmetric `A`, if `u` is `C²` weak `A`-harmonic and `w` is `C²` with
`HasSameBdryTraceR L u w`, then setting `e := w - u`:
`anisoWeakBilin L A w w - anisoWeakBilin L A u u = anisoWeakBilin L A e e`
and `anisoWeakBilin L A e e = anisoWeakBilin L A w e`. -/
theorem weak_aniso_dirichlet_energy_gap {L : ℝ} {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hA_sym : ∀ x, (A x).IsSymm)
    {u w : R3 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hharm : IsWeakAnisoHarmonic L A u) (htrace : HasSameBdryTraceR L u w) :
    anisoWeakBilin L A w w - anisoWeakBilin L A u u =
        anisoWeakBilin L A (w - u) (w - u) ∧
      anisoWeakBilin L A (w - u) (w - u) = anisoWeakBilin L A w (w - u) := by
  let e : R3 → ℝ := w - u
  have he : ContDiff ℝ 2 e := hw.sub hu
  have he_bdry : VanishesBoxBdryR L e := fun j y hy => by
    obtain ⟨hp, hn⟩ := htrace j y hy
    exact ⟨by simp [e, hp], by simp [e, hn]⟩
  have h0 : anisoWeakBilin L A u e = 0 := hharm e he he_bdry
  have hgrad_e : ∀ x, gradVec e x = gradVec w x - gradVec u x := fun x => by
    ext i
    have h1 := (hw.differentiable (by norm_num) x).hasFDerivAt
    have h2 := (hu.differentiable (by norm_num) x).hasFDerivAt
    change fderiv ℝ (w - u) x (EuclideanSpace.single i 1) =
      fderiv ℝ w x (EuclideanSpace.single i 1) - fderiv ℝ u x (EuclideanSpace.single i 1)
    rw [(h1.sub h2).fderiv, h1.fderiv, h2.fderiv]; rfl
  have hsym_pt : ∀ x, dotProduct (gradVec e x) ((A x).mulVec (gradVec u x)) =
      dotProduct (gradVec u x) ((A x).mulVec (gradVec e x)) := fun x => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hA_sym x).eq, dotProduct_comm]
  have hwe_eq : anisoWeakBilin L A e e = anisoWeakBilin L A w e := by
    have hpt : ∀ x, dotProduct (gradVec e x) ((A x).mulVec (gradVec e x)) =
        dotProduct (gradVec w x) ((A x).mulVec (gradVec e x)) -
        dotProduct (gradVec u x) ((A x).mulVec (gradVec e x)) := fun x => by
      rw [hgrad_e x, sub_dotProduct]
    unfold anisoWeakBilin anisoWeakEnergy
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt x),
      integral_sub (integrableOn_anisoWeakBilin hA_cont (hw.of_le (by norm_num))
        (he.of_le (by norm_num)))
        (integrableOn_anisoWeakBilin hA_cont (hu.of_le (by norm_num)) (he.of_le (by norm_num)))]
    change anisoWeakBilin L A w e - anisoWeakBilin L A u e = anisoWeakBilin L A w e
    rw [h0, sub_zero]
  have hgap : anisoWeakBilin L A w w - anisoWeakBilin L A u u = anisoWeakBilin L A e e := by
    have hpt : ∀ x, dotProduct (gradVec w x) ((A x).mulVec (gradVec w x)) -
        dotProduct (gradVec u x) ((A x).mulVec (gradVec u x)) =
        dotProduct (gradVec e x) ((A x).mulVec (gradVec e x)) +
        2 * dotProduct (gradVec u x) ((A x).mulVec (gradVec e x)) := fun x => by
      have hw_eq : gradVec w x = gradVec u x + gradVec e x := by rw [hgrad_e x]; abel
      rw [hw_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_pt x]
      ring
    unfold anisoWeakBilin anisoWeakEnergy
    rw [← integral_sub
      (integrableOn_anisoWeakBilin hA_cont (hw.of_le (by norm_num)) (hw.of_le (by norm_num)))
      (integrableOn_anisoWeakBilin hA_cont (hu.of_le (by norm_num)) (hu.of_le (by norm_num))),
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt x),
      integral_add
        (integrableOn_anisoWeakBilin hA_cont (he.of_le (by norm_num)) (he.of_le (by norm_num)))
        ((integrableOn_anisoWeakBilin hA_cont (hu.of_le (by norm_num))
          (he.of_le (by norm_num))).const_mul 2),
      integral_const_mul]
    change anisoWeakBilin L A e e + 2 * anisoWeakBilin L A u e = anisoWeakBilin L A e e
    rw [h0, mul_zero, add_zero]
  exact ⟨hgap, hwe_eq⟩

/-- **Exact Pointwise `sin² + cos² = 1` Quadratic Form Cancellation:**
for any symmetric `3×3` matrix `M`, any vectors `a, b : Fin 3 → ℝ`, and any angle `θ : ℝ`,
`(cos θ • a - sin θ • b)ᵀ M (cos θ • a - sin θ • b) +
 (sin θ • a + cos θ • b)ᵀ M (sin θ • a + cos θ • b) = aᵀ M a + bᵀ M b`! -/
theorem quadForm_cos_sin_pair_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (a b : Fin 3 → ℝ) (θ : ℝ) :
    dotProduct (Real.cos θ • a - Real.sin θ • b)
        (M.mulVec (Real.cos θ • a - Real.sin θ • b)) +
      dotProduct (Real.sin θ • a + Real.cos θ • b)
        (M.mulVec (Real.sin θ • a + Real.cos θ • b)) =
      dotProduct a (M.mulVec a) + dotProduct b (M.mulVec b) := by
  have hsym : dotProduct b (M.mulVec a) = dotProduct a (M.mulVec b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (a ⬝ᵥ M *ᵥ a + b ⬝ᵥ M *ᵥ b) * hsc

/-- Constructive `C²` tangential tensor bump `φ(y) = polyMollifier1D ((y₀ - x₀,₀)/s) *
polyMollifier1D ((y₁ - x₀,₁)/s)` supported in `[x₀,₀ - s, x₀,₀ + s] × [x₀,₁ - s, x₀,₁ + s]`. -/
noncomputable def roughTanBump (x₀ : R2) (s : ℝ) (x : R3) : ℝ :=
  polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s)

/-- Constructive `C³` normal cutoff `η(x) = smoothstep7 (2 (x₂ + L/2) / r₀ - 1)`:
identically `1` for `0 ≤ x₂ + L/2 ≤ r₀/2` and identically `0` for `x₂ + L/2 ≥ r₀`. -/
noncomputable def roughNormCut (L r₀ : ℝ) (x : R3) : ℝ :=
  smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)

/-- Real oscillatory boundary quasimode envelope `φ(x) · η(x) · exp(-ρ (x₂ + L/2) / s²)`. -/
noncomputable def roughWkbEnv (L r₀ : ℝ) (x₀ : R2) (s ρ : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)

/-- Cosine member of the real 1-term oscillatory boundary quasimode pair. -/
noncomputable def roughWkbCos (L r₀ : ℝ) (x₀ ξ : R2) (s ρ : ℝ) (x : R3) : ℝ :=
  roughWkbEnv L r₀ x₀ s ρ x * Real.cos ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

/-- Sine member of the real 1-term oscillatory boundary quasimode pair. -/
noncomputable def roughWkbSin (L r₀ : ℝ) (x₀ ξ : R2) (s ρ : ℝ) (x : R3) : ℝ :=
  roughWkbEnv L r₀ x₀ s ρ x * Real.sin ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

/-- Purely boundary-supported cosine datum `φ(x) · η(x) · cos(⟨ξ, x' - x₀⟩ / s²)` (independent of
`ρ` and `A`!). -/
noncomputable def roughWkbCosBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.cos ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

/-- Purely boundary-supported sine datum `φ(x) · η(x) · sin(⟨ξ, x' - x₀⟩ / s²)` (independent of
`ρ` and `A`!). -/
noncomputable def roughWkbSinBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.sin ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

theorem contDiff_roughTanBump (x₀ : R2) (s : ℝ) : ContDiff ℝ 2 (roughTanBump x₀ s) := by
  unfold roughTanBump
  have hp0 : ContDiff ℝ 2 (fun x : R3 => (x 0 - x₀ 0) / s) :=
    (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
      contDiff_const).div_const s
  have hp1 : ContDiff ℝ 2 (fun x : R3 => (x 1 - x₀ 1) / s) :=
    (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
      contDiff_const).div_const s
  exact (contDiff_polyMollifier1D.comp hp0).mul (contDiff_polyMollifier1D.comp hp1)

theorem contDiff_roughNormCut (L r₀ : ℝ) : ContDiff ℝ 3 (roughNormCut L r₀) := by
  unfold roughNormCut
  have hp : ContDiff ℝ 3 (fun x : R3 => 2 * (x 2 + L / 2) / r₀ - 1) :=
    ((contDiff_const.mul
      (((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).add
        contDiff_const)).div_const r₀).sub contDiff_const
  exact contDiff_smoothstep7.comp hp

theorem contDiff_roughWkbEnv (L r₀ : ℝ) (x₀ : R2) (s ρ : ℝ) :
    ContDiff ℝ 2 (roughWkbEnv L r₀ x₀ s ρ) := by
  unfold roughWkbEnv
  have hexp : ContDiff ℝ 2 (fun x : R3 => Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) :=
    ((contDiff_const.mul
      (((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).add
        contDiff_const)).div_const (s ^ 2)).exp
  exact ((contDiff_roughTanBump x₀ s).mul ((contDiff_roughNormCut L r₀).of_le (by norm_num))).mul
    hexp

theorem contDiff_roughWkbCos (L r₀ : ℝ) (x₀ ξ : R2) (s ρ : ℝ) :
    ContDiff ℝ 2 (roughWkbCos L r₀ x₀ ξ s ρ) := by
  unfold roughWkbCos
  have hθ : ContDiff ℝ 2 (fun x : R3 => (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2) :=
    ((contDiff_const.mul
        (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
          contDiff_const)).add
      (contDiff_const.mul
        (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
          contDiff_const))).div_const (s ^ 2)
  exact (contDiff_roughWkbEnv L r₀ x₀ s ρ).mul (Real.contDiff_cos.of_le le_top |>.comp hθ)

theorem contDiff_roughWkbSin (L r₀ : ℝ) (x₀ ξ : R2) (s ρ : ℝ) :
    ContDiff ℝ 2 (roughWkbSin L r₀ x₀ ξ s ρ) := by
  unfold roughWkbSin
  have hθ : ContDiff ℝ 2 (fun x : R3 => (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2) :=
    ((contDiff_const.mul
        (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
          contDiff_const)).add
      (contDiff_const.mul
        (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).sub
          contDiff_const))).div_const (s ^ 2)
  exact (contDiff_roughWkbEnv L r₀ x₀ s ρ).mul (Real.contDiff_sin.of_le le_top |>.comp hθ)

theorem contDiff_roughWkbCosBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) :
    ContDiff ℝ 2 (roughWkbCosBdry L r₀ x₀ ξ s) := by
  have h : roughWkbCosBdry L r₀ x₀ ξ s = roughWkbCos L r₀ x₀ ξ s 0 := by
    funext x; simp [roughWkbCosBdry, roughWkbCos, roughWkbEnv]
  rw [h]; exact contDiff_roughWkbCos L r₀ x₀ ξ s 0

theorem contDiff_roughWkbSinBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) :
    ContDiff ℝ 2 (roughWkbSinBdry L r₀ x₀ ξ s) := by
  have h : roughWkbSinBdry L r₀ x₀ ξ s = roughWkbSin L r₀ x₀ ξ s 0 := by
    funext x; simp [roughWkbSinBdry, roughWkbSin, roughWkbEnv]
  rw [h]; exact contDiff_roughWkbSin L r₀ x₀ ξ s 0

/-- **Boundary-Trace Independence of `ρ`:** when `|x₀,₀| + s < L/2`, `|x₀,₁| + s < L/2`, and
`0 < r₀ < L`, the traces of `roughWkbCos` and `roughWkbSin` on all 6 faces of `∂Q_L` match
`roughWkbCosBdry` and `roughWkbSinBdry` identically (completely independent of `ρ` and `A`!). -/
theorem roughWkb_bdry_trace_indep {L r₀ s ρ : ℝ} (_hL : 0 < L) (hr₀ : 0 < r₀) (hr₀L : r₀ < L)
    (hs : 0 < s) {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2) :
    HasSameBdryTraceR L (roughWkbCos L r₀ x₀ ξ s ρ) (roughWkbCosBdry L r₀ x₀ ξ s) ∧
    HasSameBdryTraceR L (roughWkbSin L r₀ x₀ ξ s ρ) (roughWkbSinBdry L r₀ x₀ ξ s) := by
  have h_env : ∀ x : R3, (|x 0| = L / 2 ∨ |x 1| = L / 2 ∨ x 2 = L / 2 ∨ x 2 = -L / 2) →
      roughWkbEnv L r₀ x₀ s ρ x = roughTanBump x₀ s x * roughNormCut L r₀ x := by
    intro x hface
    unfold roughWkbEnv
    rcases hface with h0 | h1 | h2p | h2n
    · have hgt : 1 < |(x 0 - x₀ 0) / s| := by
        rw [abs_div, abs_of_pos hs, one_lt_div hs]
        have htri : |x 0| - |x₀ 0| ≤ |x 0 - x₀ 0| := abs_sub_abs_le_abs_sub (x 0) (x₀ 0)
        linarith
      have h0p : polyMollifier1D ((x 0 - x₀ 0) / s) = 0 := by
        unfold polyMollifier1D; rw [ite_eq_right (not_le.mpr hgt)]
      simp [roughTanBump, h0p]
    · have hgt : 1 < |(x 1 - x₀ 1) / s| := by
        rw [abs_div, abs_of_pos hs, one_lt_div hs]
        have htri : |x 1| - |x₀ 1| ≤ |x 1 - x₀ 1| := abs_sub_abs_le_abs_sub (x 1) (x₀ 1)
        linarith
      have h1p : polyMollifier1D ((x 1 - x₀ 1) / s) = 0 := by
        unfold polyMollifier1D; rw [ite_eq_right (not_le.mpr hgt)]
      simp [roughTanBump, h1p]
    · have hcut : roughNormCut L r₀ x = 0 := by
        unfold roughNormCut
        refine smoothstep7_eq_zero_of_ge_one ?_
        rw [h2p, show L / 2 + L / 2 = L by ring, le_sub_iff_add_le,
          show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hr₀]
        linarith
      simp [hcut]
    · rw [h2n, show -L / 2 + L / 2 = 0 by ring]; simp
  have hface_bp : ∀ (j : Fin 3) (y : Fin 2 → ℝ),
      (|boxPoint b3 j (L / 2) y 0| = L / 2 ∨ |boxPoint b3 j (L / 2) y 1| = L / 2 ∨
        boxPoint b3 j (L / 2) y 2 = L / 2 ∨ boxPoint b3 j (L / 2) y 2 = -L / 2) ∧
      (|boxPoint b3 j (-L / 2) y 0| = L / 2 ∨ |boxPoint b3 j (-L / 2) y 1| = L / 2 ∨
        boxPoint b3 j (-L / 2) y 2 = L / 2 ∨ boxPoint b3 j (-L / 2) y 2 = -L / 2) := by
    intro j y
    have hcoord : ∀ (k : Fin 3) (t : ℝ), boxPoint b3 k t y k = t := fun k t => by
      have hi : ⟪b3 k, boxPoint b3 k t y⟫ = boxPoint b3 k t y k := by
        simp [b3, EuclideanSpace.inner_single_left]
      rw [← hi, boxPoint_inner_same]
    have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
    have hLn2 : |-L / 2| = L / 2 := by rw [show -L / 2 = -(L / 2) by ring, abs_neg, hL2]
    match j with
    | 0 => exact ⟨Or.inl (by rw [hcoord 0, hL2]), Or.inl (by rw [hcoord 0, hLn2])⟩
    | 1 => exact ⟨Or.inr (Or.inl (by rw [hcoord 1, hL2])), Or.inr (Or.inl (by rw [hcoord 1, hLn2]))⟩
    | 2 => exact ⟨Or.inr (Or.inr (Or.inl (hcoord 2 _))), Or.inr (Or.inr (Or.inr (hcoord 2 _)))⟩
  constructor <;> intro j y _
  · obtain ⟨hp, hn⟩ := hface_bp j y
    exact ⟨by simp [roughWkbCos, roughWkbCosBdry, h_env _ hp],
      by simp [roughWkbCos, roughWkbCosBdry, h_env _ hn]⟩
  · obtain ⟨hp, hn⟩ := hface_bp j y
    exact ⟨by simp [roughWkbSin, roughWkbSinBdry, h_env _ hp],
      by simp [roughWkbSin, roughWkbSinBdry, h_env _ hn]⟩

/-! ### 1C. Exact gradients, `C^{0,α}` boundary energy asymptotics & boundary determination -/

private lemma hasDerivAt_polyMollifier1D_scaled {c s : ℝ} (_hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => polyMollifier1D ((u - c) / s))
      (s⁻¹ * polyMollifier1D_d1 ((t - c) / s)) t := by
  have hl : HasDerivAt (fun u : ℝ => (u - c) / s) (1 / s) t :=
    ((hasDerivAt_id t).sub_const c).div_const s
  have hc := HasDerivAt.comp (h₂ := polyMollifier1D) (h := fun u : ℝ => (u - c) / s) t
    (hasDerivAt_polyMollifier1D ((t - c) / s)) hl
  exact hc.congr_deriv (by rw [one_div, mul_comm])

private lemma hasDerivAt_polyMollifier1D_d1_scaled {c s : ℝ} (_hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => polyMollifier1D_d1 ((u - c) / s))
      (s⁻¹ * polyMollifier1D_d2 ((t - c) / s)) t := by
  have hl : HasDerivAt (fun u : ℝ => (u - c) / s) (1 / s) t :=
    ((hasDerivAt_id t).sub_const c).div_const s
  have hc := HasDerivAt.comp (h₂ := polyMollifier1D_d1) (h := fun u : ℝ => (u - c) / s) t
    (hasDerivAt_polyMollifier1D_d1 ((t - c) / s)) hl
  exact hc.congr_deriv (by rw [one_div, mul_comm])

private lemma gradVec_eq_deriv_line {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) {d : ℝ} (hd : HasDerivAt (fun t : ℝ => f (x + t • b3 j)) d 0) :
    gradVec f x j = d := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • b3 j) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have h3 := h2.comp_hasDerivAt 0 h1
  have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [b3, EuclideanSpace.basisFun_apply]
  unfold gradVec
  rw [← hb3]
  exact h3.unique hd

private lemma coord_add_smul_b3 (x : R3) (t : ℝ) (j k : Fin 3) :
    (x + t • b3 j) k = x k + (if k = j then t else 0) := by
  simp [b3, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- Explicit coordinate gradient of `roughWkbEnv` (`a(x) = ∇(φ η E)(x)`). -/
noncomputable def roughWkbEnvGrad (L r₀ : ℝ) (x₀ : R2) (s ρ : ℝ) (x : R3) : Fin 3 → ℝ :=
  let u₀ := (x 0 - x₀ 0) / s
  let u₁ := (x 1 - x₀ 1) / s
  let v := 2 * (x 2 + L / 2) / r₀ - 1
  let E := Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)
  ![s⁻¹ * polyMollifier1D_d1 u₀ * polyMollifier1D u₁ * smoothstep7 v * E,
    s⁻¹ * polyMollifier1D u₀ * polyMollifier1D_d1 u₁ * smoothstep7 v * E,
    roughTanBump x₀ s x * ((2 / r₀) * smoothstep7_d1 v - (ρ / s ^ 2) * smoothstep7 v) * E]

/-- Explicit tangential-phase gradient vector `b(x) = (ξ₀ / s² · ψ, ξ₁ / s² · ψ, 0)`. -/
noncomputable def roughWkbPhaseGrad (L r₀ : ℝ) (x₀ ξ : R2) (s ρ : ℝ) (x : R3) : Fin 3 → ℝ :=
  ![(ξ 0 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x,
    (ξ 1 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x,
    0]

theorem gradVec_roughWkbEnv_eq {L r₀ s ρ : ℝ} (_hr₀ : r₀ ≠ 0) (hs : s ≠ 0)
    (x₀ : R2) (x : R3) :
    gradVec (roughWkbEnv L r₀ x₀ s ρ) x = roughWkbEnvGrad L r₀ x₀ s ρ x := by
  have hd : DifferentiableAt ℝ (roughWkbEnv L r₀ x₀ s ρ) x :=
    (contDiff_roughWkbEnv L r₀ x₀ s ρ).differentiable (by norm_num) x
  ext j
  match j with
  | 0 =>
    refine gradVec_eq_deriv_line hd 0 ?_
    have hfun : (fun t : ℝ => roughWkbEnv L r₀ x₀ s ρ (x + t • b3 0)) =
        fun t => polyMollifier1D ((x 0 + t - x₀ 0) / s) *
          (polyMollifier1D ((x 1 - x₀ 1) / s) * roughNormCut L r₀ x *
            Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      dsimp only [roughWkbEnv, roughTanBump, roughNormCut]
      simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hl : HasDerivAt (fun t : ℝ => (x 0 + t - x₀ 0) / s) (1 / s) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).sub_const (x₀ 0)).div_const s
    have h1 := (HasDerivAt.comp (h₂ := polyMollifier1D)
      (h := fun t : ℝ => (x 0 + t - x₀ 0) / s) (0 : ℝ)
      (hasDerivAt_polyMollifier1D ((x 0 + 0 - x₀ 0) / s)) hl).mul_const
      (polyMollifier1D ((x 1 - x₀ 1) / s) * roughNormCut L r₀ x *
        Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))
    refine h1.congr_deriv ?_
    have hr0 : roughWkbEnvGrad L r₀ x₀ s ρ x 0 =
        s⁻¹ * polyMollifier1D_d1 ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s) *
          roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
    rw [hr0]; simp only [add_zero]; field_simp [hs]
  | 1 =>
    refine gradVec_eq_deriv_line hd 1 ?_
    have hfun : (fun t : ℝ => roughWkbEnv L r₀ x₀ s ρ (x + t • b3 1)) =
        fun t => polyMollifier1D ((x 1 + t - x₀ 1) / s) *
          (polyMollifier1D ((x 0 - x₀ 0) / s) * roughNormCut L r₀ x *
            Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      dsimp only [roughWkbEnv, roughTanBump, roughNormCut]
      simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hl : HasDerivAt (fun t : ℝ => (x 1 + t - x₀ 1) / s) (1 / s) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).sub_const (x₀ 1)).div_const s
    have h1 := (HasDerivAt.comp (h₂ := polyMollifier1D)
      (h := fun t : ℝ => (x 1 + t - x₀ 1) / s) (0 : ℝ)
      (hasDerivAt_polyMollifier1D ((x 1 + 0 - x₀ 1) / s)) hl).mul_const
      (polyMollifier1D ((x 0 - x₀ 0) / s) * roughNormCut L r₀ x *
        Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))
    refine h1.congr_deriv ?_
    have hr1 : roughWkbEnvGrad L r₀ x₀ s ρ x 1 =
        s⁻¹ * polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D_d1 ((x 1 - x₀ 1) / s) *
          roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
    rw [hr1]; simp only [add_zero]; field_simp [hs]
  | 2 =>
    refine gradVec_eq_deriv_line hd 2 ?_
    have hfun : (fun t : ℝ => roughWkbEnv L r₀ x₀ s ρ (x + t • b3 2)) =
        fun t => roughTanBump x₀ s x *
          (smoothstep7 (2 * (x 2 + t + L / 2) / r₀ - 1) *
            Real.exp (-ρ * (x 2 + t + L / 2) / s ^ 2)) := by
      funext t
      dsimp only [roughWkbEnv, roughTanBump, roughNormCut]
      simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hv : HasDerivAt (fun t : ℝ => 2 * (x 2 + t + L / 2) / r₀ - 1) (2 / r₀) 0 := by
      have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).add_const (L / 2)).const_mul 2)
      exact ((h1.div_const r₀).sub_const 1).congr_deriv (by ring)
    have hη := HasDerivAt.comp (h₂ := smoothstep7)
      (h := fun t : ℝ => 2 * (x 2 + t + L / 2) / r₀ - 1) (0 : ℝ)
      (hasDerivAt_smoothstep7 (2 * (x 2 + 0 + L / 2) / r₀ - 1)) hv
    have he_arg : HasDerivAt (fun t : ℝ => -ρ * (x 2 + t + L / 2) / s ^ 2) (-ρ / s ^ 2) 0 := by
      have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).add_const (L / 2)).const_mul (-ρ))
      exact (h1.div_const (s ^ 2)).congr_deriv (by ring)
    have hE := he_arg.exp
    have hprod := (hη.fun_mul hE).const_mul (roughTanBump x₀ s x)
    refine hprod.congr_deriv ?_
    have hr2 : roughWkbEnvGrad L r₀ x₀ s ρ x 2 =
        roughTanBump x₀ s x *
          ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
            (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
    rw [hr2]
    simp only [Function.comp_apply, add_zero]; ring

theorem gradVec_roughWkbPair_eq {L r₀ s ρ : ℝ} (hr₀ : r₀ ≠ 0) (hs : s ≠ 0)
    (x₀ ξ : R2) (x : R3) :
    let θ := (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2
    gradVec (roughWkbCos L r₀ x₀ ξ s ρ) x =
      Real.cos θ • roughWkbEnvGrad L r₀ x₀ s ρ x -
        Real.sin θ • roughWkbPhaseGrad L r₀ x₀ ξ s ρ x ∧
    gradVec (roughWkbSin L r₀ x₀ ξ s ρ) x =
      Real.sin θ • roughWkbEnvGrad L r₀ x₀ s ρ x +
        Real.cos θ • roughWkbPhaseGrad L r₀ x₀ ξ s ρ x := by
  intro θ
  have hd_env := (contDiff_roughWkbEnv L r₀ x₀ s ρ).differentiable (by norm_num) x
  have hd_c := (contDiff_roughWkbCos L r₀ x₀ ξ s ρ).differentiable (by norm_num) x
  have hd_s := (contDiff_roughWkbSin L r₀ x₀ ξ s ρ).differentiable (by norm_num) x
  have hθ_d : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => (ξ 0 * ((x + t • b3 j) 0 - x₀ 0) +
        ξ 1 * ((x + t • b3 j) 1 - x₀ 1)) / s ^ 2)
      (match j with | 0 => ξ 0 / s ^ 2 | 1 => ξ 1 / s ^ 2 | 2 => 0) 0 := fun j => by
    match j with
    | 0 =>
      have hf : (fun t : ℝ => (ξ 0 * ((x + t • b3 0) 0 - x₀ 0) +
            ξ 1 * ((x + t • b3 0) 1 - x₀ 1)) / s ^ 2) =
          fun t => θ + (ξ 0 / s ^ 2) * t := by
        funext t; simp only [θ, coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
      rw [hf]; exact (((hasDerivAt_id (0 : ℝ)).const_mul (ξ 0 / s ^ 2)).const_add θ).congr_deriv
        (by ring)
    | 1 =>
      have hf : (fun t : ℝ => (ξ 0 * ((x + t • b3 1) 0 - x₀ 0) +
            ξ 1 * ((x + t • b3 1) 1 - x₀ 1)) / s ^ 2) =
          fun t => θ + (ξ 1 / s ^ 2) * t := by
        funext t; simp only [θ, coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
      rw [hf]; exact (((hasDerivAt_id (0 : ℝ)).const_mul (ξ 1 / s ^ 2)).const_add θ).congr_deriv
        (by ring)
    | 2 =>
      have hf : (fun t : ℝ => (ξ 0 * ((x + t • b3 2) 0 - x₀ 0) +
            ξ 1 * ((x + t • b3 2) 1 - x₀ 1)) / s ^ 2) = fun _ => θ := by
        funext t; simp only [θ, coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [hf]; exact hasDerivAt_const 0 θ
  have henv_line : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => roughWkbEnv L r₀ x₀ s ρ (x + t • b3 j))
      (roughWkbEnvGrad L r₀ x₀ s ρ x j) 0 := fun j => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have h2 : HasFDerivAt (roughWkbEnv L r₀ x₀ s ρ) (fderiv ℝ (roughWkbEnv L r₀ x₀ s ρ) x)
        (x + (0 : ℝ) • b3 j) := by simpa only [zero_smul, add_zero] using hd_env.hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    have hge := congrFun (gradVec_roughWkbEnv_eq (L := L) (ρ := ρ) hr₀ hs x₀ x) j
    exact h3.congr_deriv (by rw [hb3]; exact hge)
  constructor
  · ext j; match j with
    | 0 =>
      refine gradVec_eq_deriv_line hd_c 0 ?_
      have hc := (henv_line 0).fun_mul ((hθ_d 0).cos)
      refine hc.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring
    | 1 =>
      refine gradVec_eq_deriv_line hd_c 1 ?_
      have hc := (henv_line 1).fun_mul ((hθ_d 1).cos)
      refine hc.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring
    | 2 =>
      refine gradVec_eq_deriv_line hd_c 2 ?_
      have hc := (henv_line 2).fun_mul ((hθ_d 2).cos)
      refine hc.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring
  · ext j; match j with
    | 0 =>
      refine gradVec_eq_deriv_line hd_s 0 ?_
      have hs' := (henv_line 0).fun_mul ((hθ_d 0).sin)
      refine hs'.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring
    | 1 =>
      refine gradVec_eq_deriv_line hd_s 1 ?_
      have hs' := (henv_line 1).fun_mul ((hθ_d 1).sin)
      refine hs'.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring
    | 2 =>
      refine gradVec_eq_deriv_line hd_s 2 ?_
      have hs' := (henv_line 2).fun_mul ((hθ_d 2).sin)
      refine hs'.congr_deriv ?_; simp [θ, roughWkbPhaseGrad]; ring

/-- Tangential `L²` norm squared of `roughTanBump x₀ 1`: `(350 / 429)²`. -/
noncomputable def roughTanMass : ℝ := (350 / 429 : ℝ) ^ 2

theorem roughTanMass_pos : 0 < roughTanMass := by unfold roughTanMass; positivity

/-- Elementary super-polynomial decay `exp(-a) ≤ 2 / a²` for `a > 0`. -/
theorem exp_neg_le_two_div_sq {a : ℝ} (ha : 0 < a) : Real.exp (-a) ≤ 2 / a ^ 2 := by
  have h1 := Real.pow_div_factorial_le_exp a ha.le 2
  rw [Nat.factorial, Nat.factorial, Nat.factorial_zero] at h1
  norm_num at h1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos a), div_mul_eq_mul_div,
    one_le_div (sq_pos_of_pos ha)]
  linarith

/-- Elementary super-polynomial decay `exp(-a) ≤ 6 / a³` for `a > 0`. -/
theorem exp_neg_le_six_div_cube {a : ℝ} (ha : 0 < a) : Real.exp (-a) ≤ 6 / a ^ 3 := by
  have h1 := Real.pow_div_factorial_le_exp a ha.le 3
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos a), div_mul_eq_mul_div,
    one_le_div (pow_pos ha 3)]
  linarith

private lemma intervalIntegral_scaled_compact {L x_c s : ℝ} (hs : 0 < s)
    (hx : |x_c| + s < L / 2) {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    ∫ u in (-L / 2)..(L / 2), g ((u - x_c) / s) = s * ∫ t in (-1 : ℝ)..1, g t := by
  have hab := abs_le.mp (show |x_c| ≤ L / 2 - s by linarith)
  have hlo : -L / 2 ≤ x_c - s := by linarith [hab.1]
  have hhi : x_c + s ≤ L / 2 := by linarith [hab.2]
  have hgc : Continuous (fun u : ℝ => g ((u - x_c) / s)) :=
    hg.comp ((continuous_id.sub continuous_const).div_const s)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) (-L / 2) (x_c - s))
    (hgc.intervalIntegrable (μ := volume) (x_c - s) (x_c + s))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) (-L / 2) (x_c + s))
    (hgc.intervalIntegrable (μ := volume) (x_c + s) (L / 2))
  have hzL : ∫ u in (-L / 2)..(x_c - s), g ((u - x_c) / s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le hlo] at hu
      refine hsupp _ ?_
      rw [abs_div, abs_of_pos hs, one_le_div hs]
      have : u - x_c ≤ -s := by linarith [hu.2]
      rw [abs_of_nonpos (by linarith)]; linarith
  have hzR : ∫ u in (x_c + s)..(L / 2), g ((u - x_c) / s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le hhi] at hu
      refine hsupp _ ?_
      rw [abs_div, abs_of_pos hs, one_le_div hs]
      have : s ≤ u - x_c := by linarith [hu.1]
      rw [abs_of_nonneg (by linarith)]; linarith
  have hmid : ∫ u in (-L / 2)..(L / 2), g ((u - x_c) / s) =
      ∫ u in (x_c - s)..(x_c + s), g ((u - x_c) / s) := by linarith
  rw [hmid]
  have hsub := intervalIntegral.smul_integral_comp_mul_add (f := fun u => g ((u - x_c) / s))
    (a := (-1 : ℝ)) (b := 1) s x_c
  rw [smul_eq_mul, show s * (-1 : ℝ) + x_c = x_c - s by ring,
    show s * (1 : ℝ) + x_c = x_c + s by ring] at hsub
  rw [← hsub]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  congr 1; field_simp [hs.ne']; ring

/-- Explicit closed-form `O(s²)` error constant for the constant-coefficient oscillatory pair. -/
noncomputable def roughConstErrC (r₀ C_max ρ : ℝ) : ℝ :=
  roughTanMass * C_max / (2 * r₀) +
    4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ +
    192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) / (ρ ^ 4 * r₀ ^ 3)

theorem roughConstErrC_nonneg {r₀ C_max ρ : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C_max) (hρ : 0 < ρ) :
    0 ≤ roughConstErrC r₀ C_max ρ := by
  unfold roughConstErrC roughTanMass; positivity

private lemma box_mem_closure_ball {L u₀ u₁ z δ : ℝ} (hL : 0 < L)
    (hu₀ : u₀ ∈ Set.Icc (-L / 2) (L / 2)) (hu₁ : u₁ ∈ Set.Icc (-L / 2) (L / 2))
    (hz : z ∈ Set.Icc (-L / 2) (L / 2)) (hδ : 0 < δ) :
    pt3 (u₀ • e2 0 + u₁ • e2 1) z ∈
      closure (boxSetND b3 L ∩ Metric.ball (pt3 (u₀ • e2 0 + u₁ • e2 1) z) δ) := by
  let p : R3 := pt3 (u₀ • e2 0 + u₁ • e2 1) z
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  set t : ℝ := min (min (ε / 4) (δ / 4)) (L / 4)
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let q : R3 := pt3 ((u₀ + t * (if u₀ ≤ 0 then 1 else -1)) • e2 0 +
    (u₁ + t * (if u₁ ≤ 0 then 1 else -1)) • e2 1) (z + t * (if z ≤ 0 then 1 else -1))
  have hstep : ∀ w : ℝ, w ∈ Set.Icc (-L / 2) (L / 2) →
      w + t * (if w ≤ 0 then 1 else -1) ∈ Set.Ioc (-L / 2) (L / 2) := fun w hw => by
    have htL : t ≤ L / 4 := min_le_right _ _
    split_ifs with hw0 <;> constructor <;> linarith [hw.1, hw.2]
  have hq_box : q ∈ boxSetND b3 L := fun k => by
    have hi : ⟪b3 k, q⟫ = q k := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hi]
    fin_cases k <;> dsimp only
    · simpa [q, pt3, e2, b3, EuclideanSpace.basisFun_apply] using hstep u₀ hu₀
    · simpa [q, pt3, e2, b3, EuclideanSpace.basisFun_apply] using hstep u₁ hu₁
    · simpa [q, pt3, e2, b3, EuclideanSpace.basisFun_apply] using hstep z hz
  have hdist : dist p q < min ε δ := by
    rw [dist_eq_norm]
    have hsq : ‖p - q‖ ^ 2 = 3 * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : p 0 - q 0 = -(t * (if u₀ ≤ 0 then 1 else -1)) := by
        simp [p, q, pt3, e2, b3, EuclideanSpace.basisFun_apply]
      have h1 : p 1 - q 1 = -(t * (if u₁ ≤ 0 then 1 else -1)) := by
        simp [p, q, pt3, e2, b3, EuclideanSpace.basisFun_apply]
      have h2 : p 2 - q 2 = -(t * (if z ≤ 0 then 1 else -1)) := by
        simp [p, q, pt3, e2, b3, EuclideanSpace.basisFun_apply]
      have hsq_if : ∀ c : Prop, [Decidable c] → (-(t * (if c then (1 : ℝ) else -1))) ^ 2 =
          t ^ 2 := fun c _ => by split_ifs <;> ring
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h0, h1, h2, hsq_if]; ring
    have ht1 : t ≤ min ε δ / 4 := by
      have ha : t ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hb : t ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
      rcases le_total ε δ with h | h
      · rw [min_eq_left h]; exact ha
      · rw [min_eq_right h]; exact hb
    have hm : 0 < min ε δ := lt_min hε hδ
    nlinarith [norm_nonneg (p - q)]
  have hq_ball : q ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  exact ⟨q, ⟨hq_box, hq_ball⟩, lt_of_lt_of_le hdist (min_le_left _ _)⟩

private lemma integral_box_le_of_supp_z {L x₀_0 x₀_1 s : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hx0 : |x₀_0| + s < L / 2) (hx1 : |x₀_1| + s < L / 2)
    {f : R3 → ℝ} (hf : Continuous f) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦ_nn : ∀ z : ℝ, -L / 2 ≤ z → z ≤ L / 2 → 0 ≤ Φ z)
    (hbd : ∀ x : R3, x ∈ boxSetND b3 L →
      |f x| ≤ if |x 0 - x₀_0| ≤ s ∧ |x 1 - x₀_1| ≤ s then Φ (x 2) else 0) :
    ∫ x in boxSetND b3 L, |f x| ≤ 4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), Φ z := by
  have hbox_pt : ∀ u₀ u₁ z : ℝ, u₀ ∈ Set.Icc (-L / 2) (L / 2) → u₁ ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      |f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)| ≤
        (if |u₀ - x₀_0| ≤ s then (1 : ℝ) else 0) *
        (if |u₁ - x₀_1| ≤ s then (1 : ℝ) else 0) * Φ z := by
    intro u₀ u₁ z hu₀ hu₁ hz
    let p : R3 := pt3 (u₀ • e2 0 + u₁ • e2 1) z
    have hp0 : p 0 = u₀ := by simp [p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
    have hp1 : p 1 = u₁ := by simp [p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
    have hp2 : p 2 = z := by simp [p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
    by_cases h0s : |u₀ - x₀_0| ≤ s
    · by_cases h1s : |u₁ - x₀_1| ≤ s
      · rw [ite_eq_left h0s, ite_eq_left h1s, one_mul, one_mul]
        have hbd_box : ∀ q ∈ boxSetND b3 L ∩ Metric.ball p 1, |f q| ≤ Φ (q 2) := fun q hq => by
          have h := hbd q hq.1
          have hq2 := hq.1 2
          have hi : ⟪b3 2, q⟫ = q 2 := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hq2
          split_ifs at h
          · exact h
          · exact h.trans (hΦ_nn (q 2) hq2.1.le hq2.2)
        have hΦ3 : Continuous (fun q : R3 => Φ (q 2)) :=
          hΦ.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
        have hle := (isClosed_le hf.abs hΦ3).closure_subset_iff.mpr hbd_box
          (box_mem_closure_ball hL hu₀ hu₁ hz zero_lt_one)
        simpa [p, hp2] using hle
      · rw [ite_eq_right h1s, mul_zero, zero_mul]
        have hlt : s < |u₁ - x₀_1| := not_le.mp h1s
        have hopen : IsOpen {q : R3 | s < |q 1 - x₀_1|} :=
          isOpen_lt continuous_const
            (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.sub continuous_const).abs)
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p (by simpa [hp1] using hlt)
        have h0_near : ∀ q ∈ boxSetND b3 L ∩ Metric.ball p δ, |f q| ≤ 0 := fun q hq => by
          have h := hbd q hq.1
          rw [ite_eq_right (fun h' => not_le.mpr (hball hq.2) h'.2)] at h; exact h
        exact (isClosed_le hf.abs continuous_const).closure_subset_iff.mpr h0_near
          (box_mem_closure_ball hL hu₀ hu₁ hz hδ)
    · rw [ite_eq_right h0s, zero_mul, zero_mul]
      have hlt : s < |u₀ - x₀_0| := not_le.mp h0s
      have hopen : IsOpen {q : R3 | s < |q 0 - x₀_0|} :=
        isOpen_lt continuous_const
          (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous.sub continuous_const).abs)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p (by simpa [hp0] using hlt)
      have h0_near : ∀ q ∈ boxSetND b3 L ∩ Metric.ball p δ, |f q| ≤ 0 := fun q hq => by
        have h := hbd q hq.1
        rw [ite_eq_right (fun h' => not_le.mpr (hball hq.2) h'.1)] at h; exact h
      exact (isClosed_le hf.abs continuous_const).closure_subset_iff.mpr h0_near
        (box_mem_closure_ball hL hu₀ hu₁ hz hδ)
  rw [integral_boxSetND_3D_real hL hf.abs]
  have h1d_ind : ∀ x_c : ℝ, |x_c| + s < L / 2 →
      ∫ u in (-L / 2)..(L / 2), (if |u - x_c| ≤ s then (1 : ℝ) else 0) = 2 * s := fun x_c hxc => by
    have heq : (fun u : ℝ => if |u - x_c| ≤ s then (1 : ℝ) else 0) =
        (Set.Icc (x_c - s) (x_c + s)).indicator (fun _ => (1 : ℝ)) := by
      funext u; by_cases hu : u ∈ Set.Icc (x_c - s) (x_c + s)
      · rw [Set.indicator_of_mem hu,
          ite_eq_left (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
      · rw [Set.indicator_of_notMem hu, ite_eq_right (fun h => hu ⟨by linarith [(abs_le.mp h).1],
          by linarith [(abs_le.mp h).2]⟩)]
    rw [heq, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Icc]
    have hab := abs_lt.mp (show |x_c| < L / 2 - s by linarith)
    have hsub : Set.Icc (x_c - s) (x_c + s) ⊆ Set.Ioc (-L / 2) (L / 2) := fun u hu =>
      ⟨by linarith [hu.1, hab.1], by linarith [hu.2, hab.2]⟩
    rw [Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hint_ind : ∀ x_c : ℝ,
      IntervalIntegrable (fun u : ℝ => if |u - x_c| ≤ s then (1 : ℝ) else 0)
        volume (-L / 2) (L / 2) := fun x_c => by
    have heq : (fun u : ℝ => if |u - x_c| ≤ s then (1 : ℝ) else 0) =
        (Set.Icc (x_c - s) (x_c + s)).indicator (fun _ => (1 : ℝ)) := by
      funext u; by_cases hu : u ∈ Set.Icc (x_c - s) (x_c + s)
      · rw [Set.indicator_of_mem hu,
          ite_eq_left (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
      · rw [Set.indicator_of_notMem hu, ite_eq_right (fun h => hu ⟨by linarith [(abs_le.mp h).1],
          by linarith [(abs_le.mp h).2]⟩)]
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      (hC := by finiteness)).indicator measurableSet_Icc
  have hf3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      |f (pt3 (q.1.1 • e2 0 + q.1.2 • e2 1) q.2)|) := by
    refine hf.abs.comp ?_; unfold pt3; fun_prop
  have hcy : Continuous (fun p : ℝ × ℝ =>
      ∫ z in (-L / 2)..(L / 2), |f (pt3 (p.1 • e2 0 + p.2 • e2 1) z)|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf3 _ _
  have hcx : Continuous (fun u₀ : ℝ => ∫ u₁ in (-L / 2)..(L / 2),
      ∫ z in (-L / 2)..(L / 2), |f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcy _ _
  set Z : ℝ := ∫ z in (-L / 2)..(L / 2), Φ z
  have hmono : (∫ u₀ in (-L / 2)..(L / 2), ∫ u₁ in (-L / 2)..(L / 2),
        ∫ z in (-L / 2)..(L / 2), |f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)|) ≤
      ∫ u₀ in (-L / 2)..(L / 2), (if |u₀ - x₀_0| ≤ s then (1 : ℝ) else 0) * ((2 * s) * Z) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hcx.intervalIntegrable _ _)
      ((hint_ind x₀_0).mul_const _) fun u₀ hu₀ => ?_
    have hinner : (∫ u₁ in (-L / 2)..(L / 2),
          ∫ z in (-L / 2)..(L / 2), |f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)|) ≤
        ∫ u₁ in (-L / 2)..(L / 2),
          (if |u₁ - x₀_1| ≤ s then (1 : ℝ) else 0) *
            ((if |u₀ - x₀_0| ≤ s then (1 : ℝ) else 0) * Z) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcy.comp ((continuous_const (y := u₀)).prodMk continuous_id)).intervalIntegrable _ _)
        ((hint_ind x₀_1).mul_const _) fun u₁ hu₁ => ?_
      calc (∫ z in (-L / 2)..(L / 2), |f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)|)
          ≤ ∫ z in (-L / 2)..(L / 2),
              ((if |u₀ - x₀_0| ≤ s then (1 : ℝ) else 0) *
                (if |u₁ - x₀_1| ≤ s then (1 : ℝ) else 0)) * Φ z :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hf3.comp
                ((continuous_const (y := (u₀, u₁))).prodMk continuous_id)).intervalIntegrable
                _ _)
              (hΦ.const_mul _ |>.intervalIntegrable _ _) fun z hz => hbox_pt u₀ u₁ z hu₀ hu₁ hz
        _ = (if |u₁ - x₀_1| ≤ s then (1 : ℝ) else 0) *
              ((if |u₀ - x₀_0| ≤ s then (1 : ℝ) else 0) * Z) := by
            rw [intervalIntegral.integral_const_mul]; ring
    refine hinner.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, h1d_ind x₀_1 hx1]; ring
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, h1d_ind x₀_0 hx0]; ring

private lemma integral_box_le_of_supp_exp {L x₀_0 x₀_1 s c B : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hc : 0 < c) (hB : 0 ≤ B)
    (hx0 : |x₀_0| + s < L / 2) (hx1 : |x₀_1| + s < L / 2)
    {f : R3 → ℝ} (hf : Continuous f)
    (hbd : ∀ x : R3, x ∈ boxSetND b3 L →
      |f x| ≤ if |x 0 - x₀_0| ≤ s ∧ |x 1 - x₀_1| ≤ s then
        B * Real.exp (-c * (x 2 + L / 2)) else 0) :
    |∫ x in boxSetND b3 L, f x| ≤ 4 * s ^ 2 * B / c := by
  have hΦ : Continuous (fun z : ℝ => B * Real.exp (-c * (z + L / 2))) := by fun_prop
  have hbox := integral_box_le_of_supp_z hL hs hx0 hx1 hf hΦ (fun _ _ _ => by positivity) hbd
  have hz_le : ∫ z in (-L / 2)..(L / 2), B * Real.exp (-c * (z + L / 2)) ≤ B / c := by
    rw [intervalIntegral.integral_const_mul]
    have hsh := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => Real.exp (-c * t)) (a := -L / 2) (b := L / 2) (L / 2)
    rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at hsh
    rw [hsh]
    calc B * ∫ t in (0 : ℝ)..L, Real.exp (-c * t) ≤ B * (1 / c) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hc) hB
      _ = B / c := by ring
  calc |∫ x in boxSetND b3 L, f x|
      ≤ ∫ x in boxSetND b3 L, |f x| := abs_integral_le_integral_abs
    _ ≤ 4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), B * Real.exp (-c * (z + L / 2)) := hbox
    _ ≤ 4 * s ^ 2 * (B / c) := mul_le_mul_of_nonneg_left hz_le (by positivity)
    _ = 4 * s ^ 2 * B / c := by ring

private lemma roughWkbPair_cut_err_pt_le {L r₀ s C_max ρ m22 : ℝ}
    (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1) (hC_pos : 0 < C_max) (hρ : 0 < ρ)
    (hm_pos : 0 < m22) (hm_le : m22 ≤ C_max) (x₀ : R2) (x : R3) :
    let v := 2 * (x 2 + L / 2) / r₀ - 1
    let cutErr := (roughTanBump x₀ s x) ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) *
      (m22 * ((2 / r₀) * smoothstep7_d1 v) ^ 2 -
        2 * m22 * (2 / r₀) * (ρ / s ^ 2) * smoothstep7_d1 v * smoothstep7 v -
        (2 * m22 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2))
    let B_cut := (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) *
      (48 * s ^ 2 / (ρ ^ 3 * r₀ ^ 3))
    |cutErr| ≤ if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
        B_cut * Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) else 0 := by
  intro v cutErr B_cut
  by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
  · rw [ite_eq_left hsupp]
    by_cases hzone : x 2 + L / 2 ≤ r₀ / 2
    · have hv : v ≤ 0 := by dsimp only [v]; rw [sub_nonpos, div_le_one hr₀]; linarith
      have hs1' : smoothstep7 v = 1 := smoothstep7_eq_one_of_le_zero hv
      have hd0 : smoothstep7_d1 v = 0 := by
        unfold smoothstep7_d1; rw [ite_eq_right (fun h => not_le.mpr h.1 hv)]
      have h0 : cutErr = 0 := by dsimp only [cutErr]; rw [hs1', hd0]; ring
      rw [h0, abs_zero]; dsimp only [B_cut]; positivity
    · push Not at hzone
      have hsplitE : Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) =
          Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) *
          Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hE_small : Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) ≤
          48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3) := by
        have h1 : Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) ≤
            Real.exp (-(ρ * r₀ / (2 * s ^ 2))) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hzone.le (by positivity : (0 : ℝ) ≤ ρ / s ^ 2)
            linarith [show ρ * r₀ / (2 * s ^ 2) = (ρ / s ^ 2) * (r₀ / 2) by ring])
        have h2 := exp_neg_le_six_div_cube (a := ρ * r₀ / (2 * s ^ 2)) (by positivity)
        exact (h1.trans h2).trans_eq (by field_simp [hρ.ne', hr₀.ne', hs.ne']; ring)
      have hφ_bd : (roughTanBump x₀ s x) ^ 2 ≤ (35 / 32 : ℝ) ^ 4 := by
        unfold roughTanBump
        have h0 := abs_polyMollifier1D_le ((x 0 - x₀ 0) / s)
        have h1 := abs_polyMollifier1D_le ((x 1 - x₀ 1) / s)
        have hp : |polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s)| ≤
            (35 / 32 : ℝ) ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul h0 h1 (abs_nonneg _) (by norm_num)
        have hsq := sq_le_sq' (by linarith [(abs_le.mp hp).1]) (abs_le.mp hp).2
        linarith [show ((35 / 32 : ℝ) ^ 2) ^ 2 = (35 / 32 : ℝ) ^ 4 by norm_num]
      have hss := smoothstep7_bounds v
      have hd1 := abs_smoothstep7_d1_le v
      have hbr_bd : |m22 * ((2 / r₀) * smoothstep7_d1 v) ^ 2 -
          2 * m22 * (2 / r₀) * (ρ / s ^ 2) * smoothstep7_d1 v * smoothstep7 v -
          (2 * m22 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2)| ≤
          C_max / s ^ 4 * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) := by
        have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
        have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
        have ht1 : |m22 * ((2 / r₀) * smoothstep7_d1 v) ^ 2| ≤ C_max * (20 / r₀ ^ 2) := by
          rw [abs_of_nonneg (by positivity)]
          have hd1_sq : smoothstep7_d1 v ^ 2 ≤ (35 / 16 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [(abs_le.mp hd1).1]) (abs_le.mp hd1).2
          have h4 : (2 / r₀ * smoothstep7_d1 v) ^ 2 ≤ 20 / r₀ ^ 2 := by
            rw [mul_pow, div_pow, div_mul_eq_mul_div]
            have hnum : (2 : ℝ) ^ 2 * smoothstep7_d1 v ^ 2 ≤ 20 := by
              nlinarith [show ((35 / 16 : ℝ) ^ 2) * 4 ≤ 20 by norm_num]
            exact div_le_div_of_nonneg_right hnum (by positivity)
          exact mul_le_mul hm_le h4 (by positivity) hC_pos.le
        have ht2 : |2 * m22 * (2 / r₀) * (ρ / s ^ 2) * smoothstep7_d1 v * smoothstep7 v| ≤
            C_max / s ^ 2 * (9 * ρ / r₀) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hss.1]
          calc 2 * m22 * (2 / r₀) * (ρ / s ^ 2) * |smoothstep7_d1 v| * smoothstep7 v
              ≤ 2 * C_max * (2 / r₀) * (ρ / s ^ 2) * (35 / 16) * 1 := by
                exact mul_le_mul (mul_le_mul
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hm_le (by norm_num)) (by positivity))
                    (by positivity)) hd1 (abs_nonneg _) (by positivity))
                  hss.2 hss.1 (by positivity)
            _ ≤ C_max / s ^ 2 * (9 * ρ / r₀) := by
                have h1 : (35 / 4 : ℝ) ≤ 9 := by norm_num
                have heq : 2 * C_max * (2 / r₀) * (ρ / s ^ 2) * (35 / 16) * 1 =
                    (35 / 4 : ℝ) * (C_max * ρ / (s ^ 2 * r₀)) := by ring
                have heq2 : C_max / s ^ 2 * (9 * ρ / r₀) =
                    9 * (C_max * ρ / (s ^ 2 * r₀)) := by ring
                rw [heq, heq2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have ht3 : |(2 * m22 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2)| ≤
            C_max / s ^ 4 * (2 * ρ ^ 2) := by
          have h1m : 0 ≤ 1 - (smoothstep7 v) ^ 2 ∧ 1 - (smoothstep7 v) ^ 2 ≤ 1 :=
            ⟨by nlinarith [hss.1, hss.2], by nlinarith [sq_nonneg (smoothstep7 v)]⟩
          rw [abs_of_nonneg (mul_nonneg (by positivity) h1m.1)]
          calc (2 * m22 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2)
              ≤ (2 * C_max * ρ ^ 2 / s ^ 4) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num))
                    (sq_nonneg ρ)) (by positivity)) h1m.2 h1m.1 (by positivity)
            _ = C_max / s ^ 4 * (2 * ρ ^ 2) := by ring
        have h1s4 : C_max * (20 / r₀ ^ 2) ≤ C_max / s ^ 4 * (20 / r₀ ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs 4)]
          nlinarith [show (0 : ℝ) ≤ C_max * (20 / r₀ ^ 2) by positivity]
        have h2s4 : C_max / s ^ 2 * (9 * ρ / r₀) ≤ C_max / s ^ 4 * (9 * ρ / r₀) := by
          have hdiv : C_max / s ^ 2 ≤ C_max / s ^ 4 := by
            rw [div_le_div_iff₀ (pow_pos hs 2) (pow_pos hs 4)]
            have : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
            nlinarith
          exact mul_le_mul_of_nonneg_right hdiv (by positivity)
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        calc _ ≤ C_max / s ^ 4 * (20 / r₀ ^ 2) + C_max / s ^ 4 * (9 * ρ / r₀) +
                C_max / s ^ 4 * (2 * ρ ^ 2) := by linarith
          _ = C_max / s ^ 4 * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) := by ring
      dsimp only [cutErr]
      rw [hsplitE, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      calc (roughTanBump x₀ s x) ^ 2 *
            (Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) *
              Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2))) *
            |m22 * ((2 / r₀) * smoothstep7_d1 v) ^ 2 -
              2 * m22 * (2 / r₀) * (ρ / s ^ 2) * smoothstep7_d1 v * smoothstep7 v -
              (2 * m22 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2)|
          ≤ (35 / 32 : ℝ) ^ 4 *
            ((48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3)) * Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2))) *
            (C_max / s ^ 4 * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2)) :=
            mul_le_mul (mul_le_mul hφ_bd
              (mul_le_mul_of_nonneg_right hE_small (Real.exp_pos _).le)
              (by positivity) (by positivity)) hbr_bd (abs_nonneg _) (by positivity)
        _ = B_cut * Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) := by
            dsimp only [B_cut]; field_simp [hs.ne', hρ.ne', hr₀.ne']
  · rw [ite_eq_right hsupp]
    have htb0 : roughTanBump x₀ s x = 0 := by
      unfold roughTanBump
      by_cases h0 : |x 0 - x₀ 0| ≤ s
      · have h1 : s < |x 1 - x₀ 1| := not_le.mp fun h => hsupp ⟨h0, h⟩
        have hp : polyMollifier1D ((x 1 - x₀ 1) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h1)]
        simp [hp]
      · have h0' : s < |x 0 - x₀ 0| := not_le.mp h0
        have hp : polyMollifier1D ((x 0 - x₀ 0) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h0')]
        simp [hp]
    dsimp only [cutErr]; simp [htb0]

/-- **Exact Closed-Form Constant-Coefficient Energy Asymptotic of the Real Oscillatory Pair:**
for a constant symmetric elliptic matrix `M₀` in boundary normal gauge (`M₀ 0 2 = M₀ 1 2 = 0`),
with `Q₀ := M₀ 0 0 ξ₀² + 2 M₀ 0 1 ξ₀ ξ₁ + M₀ 1 1 ξ₁² > 0` and eikonal rate
`ρ = √(Q₀ / M₀ 2 2) > 0`, the summed energy `E_{M₀}(w_c) + E_{M₀}(w_s)` equals
`roughTanMass * √(M₀ 2 2 * Q₀)` up to an explicit `O(s²)` error! -/
theorem roughWkbPair_const_energy_asymp {L r₀ s c_min C_max : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hr₀L : r₀ < L) (hs : 0 < s) (hs1 : s ≤ 1)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (hM02 : M₀ 0 2 = 0) (hM12 : M₀ 1 2 = 0)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    {ρ : ℝ} (hρ : 0 < ρ)
    (heik : M₀ 2 2 * ρ ^ 2 =
      M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2) :
    let Q₀ := M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2
    |anisoWeakBilin L (fun _ => M₀) (roughWkbCos L r₀ x₀ ξ s ρ) (roughWkbCos L r₀ x₀ ξ s ρ) +
      anisoWeakBilin L (fun _ => M₀) (roughWkbSin L r₀ x₀ ξ s ρ) (roughWkbSin L r₀ x₀ ξ s ρ) -
      roughTanMass * Real.sqrt (M₀ 2 2 * Q₀)| ≤
      roughConstErrC r₀ C_max ρ * s ^ 2 := by
  intro Q₀
  have hM20 : M₀ 2 0 = 0 := by
    have := congrFun (congrFun hM_sym 0) 2; simpa [Matrix.transpose_apply, hM02] using this
  have hM21 : M₀ 2 1 = 0 := by
    have := congrFun (congrFun hM_sym 1) 2; simpa [Matrix.transpose_apply, hM12] using this
  have hM10 : M₀ 1 0 = M₀ 0 1 := by
    have := congrFun (congrFun hM_sym 0) 1; simpa [Matrix.transpose_apply] using this
  have hM22_pos : 0 < M₀ 2 2 := by
    have h := (hM_ell ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hC_pos : 0 < C_max := by
    have h1 := (hM_ell ![0, 0, 1]).1
    have h2 := (hM_ell ![0, 0, 1]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hM22_le : M₀ 2 2 ≤ C_max := by
    have h := (hM_ell ![0, 0, 1]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hsqrt_eq : Real.sqrt (M₀ 2 2 * Q₀) = M₀ 2 2 * ρ := by
    dsimp only [Q₀]
    rw [← heik, show M₀ 2 2 * (M₀ 2 2 * ρ ^ 2) = (M₀ 2 2 * ρ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hsum_int : anisoWeakBilin L (fun _ => M₀) (roughWkbCos L r₀ x₀ ξ s ρ)
        (roughWkbCos L r₀ x₀ ξ s ρ) +
      anisoWeakBilin L (fun _ => M₀) (roughWkbSin L r₀ x₀ ξ s ρ)
        (roughWkbSin L r₀ x₀ ξ s ρ) =
      ∫ x in boxSetND b3 L,
        (dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
            (M₀.mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x)) +
          dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
            (M₀.mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))) := by
    unfold anisoWeakBilin anisoWeakEnergy
    rw [← integral_add
      (integrableOn_anisoWeakBilin (A := fun _ => M₀) (fun _ _ => continuous_const)
        ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num))
        ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)))
      (integrableOn_anisoWeakBilin (A := fun _ => M₀) (fun _ _ => continuous_const)
        ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num))
        ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)))]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    obtain ⟨hc, hs'⟩ := gradVec_roughWkbPair_eq hr₀.ne' hs.ne' x₀ ξ x
    rw [hc, hs']
    exact quadForm_cos_sin_pair_eq hM_sym _ _ _
  let lead : R3 → ℝ := fun x =>
    (2 * M₀ 2 2 * ρ ^ 2 / s ^ 4) * (roughTanBump x₀ s x) ^ 2 *
      Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
  let tanErr : R3 → ℝ := fun x =>
    let a := roughWkbEnvGrad L r₀ x₀ s ρ x
    M₀ 0 0 * (a 0) ^ 2 + 2 * M₀ 0 1 * a 0 * a 1 + M₀ 1 1 * (a 1) ^ 2
  let cutErr : R3 → ℝ := fun x =>
    let v := 2 * (x 2 + L / 2) / r₀ - 1
    let E2 := Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
    (roughTanBump x₀ s x) ^ 2 * E2 *
      (M₀ 2 2 * ((2 / r₀) * smoothstep7_d1 v) ^ 2 -
        2 * M₀ 2 2 * (2 / r₀) * (ρ / s ^ 2) * smoothstep7_d1 v * smoothstep7 v -
        (2 * M₀ 2 2 * ρ ^ 2 / s ^ 4) * (1 - (smoothstep7 v) ^ 2))
  have hpt_split : ∀ x : R3,
      dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
          (M₀.mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x)) +
        dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
          (M₀.mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)) =
      lead x + tanErr x + cutErr x := fun x => by
    have hexp2 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) =
        Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, roughWkbPhaseGrad,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hM02, hM12, hM20, hM21, hM10, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [lead, tanErr, cutErr]
    have ha2 : roughWkbEnvGrad L r₀ x₀ s ρ x 2 =
        roughTanBump x₀ s x *
          ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
            (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
    rw [ha2]
    unfold roughWkbEnv roughNormCut
    have hQ : M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2 = M₀ 2 2 * ρ ^ 2 :=
      heik.symm
    set φ := roughTanBump x₀ s x
    set η := smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)
    set η' := smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)
    set E := Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)
    set E2 := Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
    linear_combination
      (φ ^ 2 * (M₀ 2 2 * (2 / r₀ * η' - ρ / s ^ 2 * η) ^ 2 +
        (M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2) * η ^ 2 / s ^ 4)) * hexp2 +
      (φ ^ 2 * η ^ 2 * E2 / s ^ 4) * hQ
  have hcont_lead : Continuous lead := by
    dsimp only [lead]
    have h1 := (contDiff_roughTanBump x₀ s).continuous
    have h2 : Continuous (fun x : R3 => Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const))
    exact (continuous_const.mul (h1.pow 2)).mul h2
  have hcont_a : ∀ i : Fin 3, Continuous (fun x : R3 => roughWkbEnvGrad L r₀ x₀ s ρ x i) := by
    intro i
    have heq : (fun x : R3 => roughWkbEnvGrad L r₀ x₀ s ρ x i) =
        fun x => gradVec (roughWkbEnv L r₀ x₀ s ρ) x i :=
      funext fun x => (congrFun (gradVec_roughWkbEnv_eq hr₀.ne' hs.ne' x₀ x) i).symm
    rw [heq]
    exact continuous_gradVec_coord ((contDiff_roughWkbEnv L r₀ x₀ s ρ).of_le (by norm_num)) i
  have hcont_tan : Continuous tanErr := by
    dsimp only [tanErr]
    exact ((continuous_const.mul ((hcont_a 0).pow 2)).add
      ((continuous_const.mul (hcont_a 0)).mul (hcont_a 1))).add
      (continuous_const.mul ((hcont_a 1).pow 2))
  have hcont_cut : Continuous cutErr := by
    dsimp only [cutErr]
    have hv_c : Continuous (fun x : R3 => 2 * (x 2 + L / 2) / r₀ - 1) :=
      ((continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)).div_const
        r₀).sub continuous_const
    have hd1_c : Continuous smoothstep7_d1 :=
      continuous_iff_continuousAt.mpr fun v => (hasDerivAt_smoothstep7_d1 v).continuousAt
    have h1 := (contDiff_roughTanBump x₀ s).continuous
    have h2 : Continuous (fun x : R3 => Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const))
    have hs_c : Continuous (fun x : R3 => smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) :=
      contDiff_smoothstep7.continuous.comp hv_c
    have hd1_x : Continuous (fun x : R3 => smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)) :=
      hd1_c.comp hv_c
    exact ((h1.pow 2).mul h2).mul
      (((continuous_const.mul ((continuous_const.mul hd1_x).pow 2)).sub
        ((continuous_const.mul hd1_x).mul hs_c)).sub
        (continuous_const.mul (continuous_const.sub (hs_c.pow 2))))
  have hint_lead : IntegrableOn lead (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcont_lead))
  have hint_tan : IntegrableOn tanErr (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcont_tan))
  have hint_cut : IntegrableOn cutErr (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcont_cut))
  have hsplit_int : ∫ x in boxSetND b3 L, (lead x + tanErr x + cutErr x) =
      (∫ x in boxSetND b3 L, lead x) + (∫ x in boxSetND b3 L, tanErr x) +
        ∫ x in boxSetND b3 L, cutErr x := by
    have h1 : ∫ x in boxSetND b3 L, ((lead x + tanErr x) + cutErr x) =
        (∫ x in boxSetND b3 L, (lead x + tanErr x)) + ∫ x in boxSetND b3 L, cutErr x :=
      integral_add (hint_lead.add hint_tan) hint_cut
    have h2 : ∫ x in boxSetND b3 L, (lead x + tanErr x) =
        (∫ x in boxSetND b3 L, lead x) + ∫ x in boxSetND b3 L, tanErr x :=
      integral_add hint_lead hint_tan
    rw [h1, h2]
  rw [hsum_int, setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt_split x),
    hsplit_int]
  -- 1. Leading integral exact evaluation & tail error
  have hlead_val : ∫ x in boxSetND b3 L, lead x =
      roughTanMass * (M₀ 2 2 * ρ) * (1 - Real.exp (-(2 * ρ * L / s ^ 2))) := by
    rw [integral_boxSetND_3D_real hL hcont_lead]
    have hpt3 : ∀ u₀ u₁ z : ℝ,
        lead (pt3 (u₀ • e2 0 + u₁ • e2 1) z) =
          (2 * M₀ 2 2 * ρ ^ 2 / s ^ 4) *
            ((polyMollifier1D ((u₀ - x₀ 0) / s)) ^ 2 *
              ((polyMollifier1D ((u₁ - x₀ 1) / s)) ^ 2 *
                Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)))) := fun u₀ u₁ z => by
      dsimp only [lead]; unfold roughTanBump
      have h0 : pt3 (u₀ • e2 0 + u₁ • e2 1) z 0 = u₀ := by
        simp [pt3, e2, b3, EuclideanSpace.basisFun_apply]
      have h1 : pt3 (u₀ • e2 0 + u₁ • e2 1) z 1 = u₁ := by
        simp [pt3, e2, b3, EuclideanSpace.basisFun_apply]
      have h2 : pt3 (u₀ • e2 0 + u₁ • e2 1) z 2 = z := by
        simp [pt3, e2, b3, EuclideanSpace.basisFun_apply]
      rw [h0, h1, h2]; ring
    simp_rw [hpt3, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    have hz : ∫ z in (-L / 2)..(L / 2), Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)) =
        (1 - Real.exp (-(2 * ρ * L / s ^ 2))) / (2 * ρ / s ^ 2) := by
      have hsh := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ => Real.exp (-(2 * ρ / s ^ 2) * t)) (a := -L / 2) (b := L / 2) (L / 2)
      rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at hsh
      rw [hsh, integral_exp_neg_mul_eq (by positivity)]
      rw [show -(2 * ρ / s ^ 2) * L = -(2 * ρ * L / s ^ 2) by ring]
    have hp_sq_c : Continuous (fun t : ℝ => (polyMollifier1D t) ^ 2) :=
      contDiff_polyMollifier1D.continuous.pow 2
    have hp_sq_s : ∀ t : ℝ, 1 ≤ |t| → (polyMollifier1D t) ^ 2 = 0 := fun t ht => by
      have h0 : polyMollifier1D t = 0 := by
        unfold polyMollifier1D
        split_ifs with hle
        · have habs : |t| = 1 := le_antisymm hle ht
          have ht2 : t ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
          rw [ht2]; ring
        · rfl
      rw [h0, zero_pow two_ne_zero]
    have hi0 := intervalIntegral_scaled_compact hs hx0 hp_sq_c hp_sq_s
    have hi1 := intervalIntegral_scaled_compact hs hx1 hp_sq_c hp_sq_s
    rw [hz, hi1, hi0, integral_sq_polyMollifier1D_eq]
    unfold roughTanMass
    field_simp [hρ.ne', hs.ne']
  have hlead_err : |(∫ x in boxSetND b3 L, lead x) - roughTanMass * Real.sqrt (M₀ 2 2 * Q₀)| ≤
      roughTanMass * C_max / (2 * r₀) * s ^ 2 := by
    rw [hlead_val, hsqrt_eq]
    have heq : roughTanMass * (M₀ 2 2 * ρ) * (1 - Real.exp (-(2 * ρ * L / s ^ 2))) -
        roughTanMass * (M₀ 2 2 * ρ) =
        -(roughTanMass * (M₀ 2 2 * ρ) * Real.exp (-(2 * ρ * L / s ^ 2))) := by ring
    have hnn_lead : 0 ≤ roughTanMass * (M₀ 2 2 * ρ) * Real.exp (-(2 * ρ * L / s ^ 2)) :=
      mul_nonneg (mul_nonneg roughTanMass_pos.le (mul_nonneg hM22_pos.le hρ.le)) (Real.exp_pos _).le
    rw [heq, abs_neg, abs_of_nonneg hnn_lead]
    have hexp_inv : Real.exp (-(2 * ρ * L / s ^ 2)) ≤ s ^ 2 / (2 * ρ * L) := by
      have ha : 0 < 2 * ρ * L / s ^ 2 := by positivity
      have h1 : 2 * ρ * L / s ^ 2 ≤ Real.exp (2 * ρ * L / s ^ 2) := by
        linarith [Real.add_one_le_exp (2 * ρ * L / s ^ 2)]
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
        show s ^ 2 / (2 * ρ * L) * Real.exp (2 * ρ * L / s ^ 2) =
          Real.exp (2 * ρ * L / s ^ 2) / (2 * ρ * L / s ^ 2) by field_simp [hρ.ne', hL.ne', hs.ne']]
      exact (one_le_div ha).mpr h1
    have hL_r0 : s ^ 2 / (2 * ρ * L) ≤ s ^ 2 / (2 * ρ * r₀) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by nlinarith)
    calc roughTanMass * (M₀ 2 2 * ρ) * Real.exp (-(2 * ρ * L / s ^ 2))
        ≤ roughTanMass * (C_max * ρ) * (s ^ 2 / (2 * ρ * r₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM22_le hρ.le)
            roughTanMass_pos.le) (hexp_inv.trans hL_r0) (Real.exp_pos _).le
            (mul_nonneg roughTanMass_pos.le (mul_nonneg hC_pos.le hρ.le))
      _ = roughTanMass * C_max / (2 * r₀) * s ^ 2 := by field_simp [hρ.ne', hr₀.ne']
  -- 2. Tangential cutoff gradient error bound
  have htan_err : |∫ x in boxSetND b3 L, tanErr x| ≤
      (4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ) * s ^ 2 := by
    have hbd : ∀ x : R3, x ∈ boxSetND b3 L → |tanErr x| ≤
        if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
          (2 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / s ^ 2) *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
        else 0 := fun x _ => by
      let a := roughWkbEnvGrad L r₀ x₀ s ρ x
      have htan_quad : tanErr x = dotProduct ![a 0, a 1, 0] (M₀.mulVec ![a 0, a 1, 0]) := by
        dsimp only [tanErr, a]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hM10]; ring
      have hnn : 0 ≤ tanErr x := by
        rw [htan_quad]
        have h := (hM_ell ![a 0, a 1, 0]).1
        have hsum : 0 ≤ ∑ i : Fin 3, (![a 0, a 1, 0] : Fin 3 → ℝ) i ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hle : tanErr x ≤ C_max * ((a 0) ^ 2 + (a 1) ^ 2) := by
        rw [htan_quad]
        have h := (hM_ell ![a 0, a 1, 0]).2
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero,
          add_zero] at h
        exact h
      rw [abs_of_nonneg hnn]
      by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
      · rw [ite_eq_left hsupp]
        have hexp2 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ^ 2 =
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hss : |smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)| ≤ 1 := by
          obtain ⟨h1, h2⟩ := smoothstep7_bounds (2 * (x 2 + L / 2) / r₀ - 1)
          rwa [abs_of_nonneg h1]
        have ha0 : |a 0| ≤
            s⁻¹ * (105 / 16) * (35 / 32) * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := by
          have ha0_eq : a 0 = s⁻¹ * polyMollifier1D_d1 ((x 0 - x₀ 0) / s) *
              polyMollifier1D ((x 1 - x₀ 1) / s) *
              smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
              Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
          rw [ha0_eq]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hs,
            abs_of_pos (Real.exp_pos _)]
          have h1 := abs_polyMollifier1D_d1_le ((x 0 - x₀ 0) / s)
          have h2 := abs_polyMollifier1D_le ((x 1 - x₀ 1) / s)
          calc s⁻¹ * |polyMollifier1D_d1 ((x 0 - x₀ 0) / s)| *
                |polyMollifier1D ((x 1 - x₀ 1) / s)| *
                |smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)| *
                Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)
              ≤ s⁻¹ * (105 / 16) * (35 / 32) * 1 * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
                    h2 (abs_nonneg _) (by positivity)) hss (abs_nonneg _) (by positivity))
                  (Real.exp_pos _).le
            _ = _ := by ring
        have ha1 : |a 1| ≤
            s⁻¹ * (105 / 16) * (35 / 32) * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := by
          have ha1_eq : a 1 = s⁻¹ * polyMollifier1D ((x 0 - x₀ 0) / s) *
              polyMollifier1D_d1 ((x 1 - x₀ 1) / s) *
              smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
              Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
          rw [ha1_eq]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hs,
            abs_of_pos (Real.exp_pos _)]
          have h1 := abs_polyMollifier1D_le ((x 0 - x₀ 0) / s)
          have h2 := abs_polyMollifier1D_d1_le ((x 1 - x₀ 1) / s)
          calc s⁻¹ * |polyMollifier1D ((x 0 - x₀ 0) / s)| *
                |polyMollifier1D_d1 ((x 1 - x₀ 1) / s)| *
                |smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)| *
                Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)
              ≤ s⁻¹ * (35 / 32) * (105 / 16) * 1 * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
                    h2 (abs_nonneg _) (by positivity)) hss (abs_nonneg _) (by positivity))
                  (Real.exp_pos _).le
            _ = s⁻¹ * (105 / 16) * (35 / 32) * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := by ring
        have hsq0 : (a 0) ^ 2 ≤ (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / s ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
          have h := sq_le_sq' (by linarith [(abs_le.mp ha0).1]) (abs_le.mp ha0).2
          rw [mul_pow, mul_pow, mul_pow, inv_pow, hexp2] at h
          exact h.trans_eq (by ring)
        have hsq1 : (a 1) ^ 2 ≤ (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / s ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
          have h := sq_le_sq' (by linarith [(abs_le.mp ha1).1]) (abs_le.mp ha1).2
          rw [mul_pow, mul_pow, mul_pow, inv_pow, hexp2] at h
          exact h.trans_eq (by ring)
        calc tanErr x ≤ C_max * ((a 0) ^ 2 + (a 1) ^ 2) := hle
          _ ≤ C_max * (2 * ((105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / s ^ 2 *
                Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)))) :=
              mul_le_mul_of_nonneg_left (by linarith [hsq0, hsq1]) hC_pos.le
          _ = _ := by ring
      · rw [ite_eq_right hsupp]
        have ha01 : a 0 = 0 ∧ a 1 = 0 := by
          by_cases h0 : |x 0 - x₀ 0| ≤ s
          · have h1 : s < |x 1 - x₀ 1| := not_le.mp fun h => hsupp ⟨h0, h⟩
            have hgt : 1 ≤ |(x 1 - x₀ 1) / s| := by
              rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h1.le
            have hp0 : polyMollifier1D ((x 1 - x₀ 1) / s) = 0 := by
              unfold polyMollifier1D; rw [ite_eq_right (by
                rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h1)]
            have hd0 : polyMollifier1D_d1 ((x 1 - x₀ 1) / s) = 0 :=
              polyMollifier1D_d1_eq_zero_of_ge hgt
            exact ⟨by simp [a, roughWkbEnvGrad, hp0], by simp [a, roughWkbEnvGrad, hd0]⟩
          · have h0' : s < |x 0 - x₀ 0| := not_le.mp h0
            have hgt : 1 ≤ |(x 0 - x₀ 0) / s| := by
              rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h0'.le
            have hp0 : polyMollifier1D ((x 0 - x₀ 0) / s) = 0 := by
              unfold polyMollifier1D; rw [ite_eq_right (by
                rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h0')]
            have hd0 : polyMollifier1D_d1 ((x 0 - x₀ 0) / s) = 0 :=
              polyMollifier1D_d1_eq_zero_of_ge hgt
            exact ⟨by simp [a, roughWkbEnvGrad, hd0], by simp [a, roughWkbEnvGrad, hp0]⟩
        simp [tanErr, a, ha01.1, ha01.2]
    have hres := integral_box_le_of_supp_exp hL hs (by positivity) (by positivity) hx0 hx1
      hcont_tan hbd
    exact hres.trans_eq (by field_simp [hs.ne', hρ.ne'])
  -- 3. Normal cutoff zone error bound (via extracted helper roughWkbPair_cut_err_pt_le)
  have hcut_err : |∫ x in boxSetND b3 L, cutErr x| ≤
      (192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) /
        (ρ ^ 4 * r₀ ^ 3)) * s ^ 2 := by
    set B_cut : ℝ := (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) *
      (48 * s ^ 2 / (ρ ^ 3 * r₀ ^ 3))
    have hbd : ∀ x : R3, x ∈ boxSetND b3 L → |cutErr x| ≤
        if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
          B_cut * Real.exp (-(ρ / s ^ 2) * (x 2 + L / 2)) else 0 := fun x _ =>
      roughWkbPair_cut_err_pt_le hr₀ hs hs1 hC_pos hρ hM22_pos hM22_le x₀ x
    have hres := integral_box_le_of_supp_exp hL hs (by positivity)
      (by dsimp only [B_cut]; positivity)
      hx0 hx1 hcont_cut hbd
    have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
    calc |∫ x in boxSetND b3 L, cutErr x| ≤ 4 * s ^ 2 * B_cut / (ρ / s ^ 2) := hres
      _ = (192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) /
            (ρ ^ 4 * r₀ ^ 3)) * s ^ 2 * s ^ 4 := by
          dsimp only [B_cut]; field_simp [hs.ne', hρ.ne', hr₀.ne']; ring
      _ ≤ (192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) /
            (ρ ^ 4 * r₀ ^ 3)) * s ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = _ := by ring
  -- Combine the 3 bounds
  have hrearr : (∫ x in boxSetND b3 L, lead x) + (∫ x in boxSetND b3 L, tanErr x) +
      (∫ x in boxSetND b3 L, cutErr x) - roughTanMass * Real.sqrt (M₀ 2 2 * Q₀) =
      ((∫ x in boxSetND b3 L, lead x) - roughTanMass * Real.sqrt (M₀ 2 2 * Q₀)) +
        (∫ x in boxSetND b3 L, tanErr x) + (∫ x in boxSetND b3 L, cutErr x) := by ring
  rw [hrearr]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold roughConstErrC
  linarith [hlead_err, htan_err, hcut_err]

/-- Explicit `L²` gradient norm squared bound of `roughWkbEnvGrad` + `roughWkbPhaseGrad` against
an arbitrary `C^{0,α}` weight `‖x - p₀‖^{k α}` (`k ∈ {1, 2}`). -/
noncomputable def roughGradSupC (r₀ ρ ξn : ℝ) : ℝ :=
  (35 / 32 : ℝ) ^ 2 * ((105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
    (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2 + ξn ^ 2))

theorem roughGradSupC_nonneg (r₀ ρ ξn : ℝ) : 0 ≤ roughGradSupC r₀ ρ ξn := by
  unfold roughGradSupC; positivity

private lemma roughWkbPair_grad_sq_le {L r₀ s ρ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (x₀ ξ : R2) (x : R3) :
    (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) +
      (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2) ≤
    if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
      (roughGradSupC r₀ ρ ‖ξ‖ / s ^ 4) * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
    else 0 := by
  by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
  · rw [ite_eq_left hsupp]
    have hexp2 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ^ 2 =
        Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
    have hp0 := abs_polyMollifier1D_le ((x 0 - x₀ 0) / s)
    have hp1 := abs_polyMollifier1D_le ((x 1 - x₀ 1) / s)
    have hd0 := abs_polyMollifier1D_d1_le ((x 0 - x₀ 0) / s)
    have hd1 := abs_polyMollifier1D_d1_le ((x 1 - x₀ 1) / s)
    have hss := smoothstep7_bounds (2 * (x 2 + L / 2) / r₀ - 1)
    have hsd1 := abs_smoothstep7_d1_le (2 * (x 2 + L / 2) / r₀ - 1)
    have hss_abs : |smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)| ≤ 1 := by
      rw [abs_of_nonneg hss.1]; exact hss.2
    have htb : |roughTanBump x₀ s x| ≤ (35 / 32 : ℝ) ^ 2 := by
      unfold roughTanBump; rw [abs_mul, sq]; exact mul_le_mul hp0 hp1 (abs_nonneg _) (by norm_num)
    have htb_sq : (roughTanBump x₀ s x) ^ 2 ≤ (35 / 32 : ℝ) ^ 4 := by
      have h := sq_le_sq' (by linarith [(abs_le.mp htb).1]) (abs_le.mp htb).2
      linarith [show ((35 / 32 : ℝ) ^ 2) ^ 2 = (35 / 32 : ℝ) ^ 4 by norm_num]
    have ha0 : (roughWkbEnvGrad L r₀ x₀ s ρ x 0) ^ 2 ≤
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / s ^ 4 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      have ha0_eq : roughWkbEnvGrad L r₀ x₀ s ρ x 0 =
          s⁻¹ * polyMollifier1D_d1 ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s) *
            smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
            Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
      rw [ha0_eq]
      have hab : |s⁻¹ * polyMollifier1D_d1 ((x 0 - x₀ 0) / s) *
          polyMollifier1D ((x 1 - x₀ 1) / s) *
          smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)| ≤
          s⁻¹ * (105 / 16) * (35 / 32) * 1 * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd0 (by positivity))
            hp1 (abs_nonneg _) (by positivity)) hss_abs (abs_nonneg _) (by positivity))
          (Real.exp_pos _).le
      have h1 : (s ^ 2)⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4) (by nlinarith [sq_nonneg s])
      have h2 : (s ^ 2)⁻¹ * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) ≤
          (s ^ 4)⁻¹ * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by gcongr
      have hsq' : (s⁻¹ * polyMollifier1D_d1 ((x 0 - x₀ 0) / s) *
          polyMollifier1D ((x 1 - x₀ 1) / s) *
          smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) ^ 2 ≤
          (s ^ 2)⁻¹ * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
        have h' := sq_le_sq' (by linarith [(abs_le.mp hab).1]) (abs_le.mp hab).2
        rw [mul_one] at h'
        calc _ ≤ (s⁻¹ * (105 / 16) * (35 / 32) * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) ^ 2 := h'
          _ = (s ^ 2)⁻¹ * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 *
                Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
              rw [mul_pow, mul_pow, mul_pow, inv_pow, hexp2]
      exact (hsq'.trans h2).trans_eq (by ring)
    have ha1 : (roughWkbEnvGrad L r₀ x₀ s ρ x 1) ^ 2 ≤
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / s ^ 4 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      have ha1_eq : roughWkbEnvGrad L r₀ x₀ s ρ x 1 =
          s⁻¹ * polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D_d1 ((x 1 - x₀ 1) / s) *
            smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
            Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
      rw [ha1_eq]
      have hab : |s⁻¹ * polyMollifier1D ((x 0 - x₀ 0) / s) *
          polyMollifier1D_d1 ((x 1 - x₀ 1) / s) *
          smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)| ≤
          s⁻¹ * (35 / 32) * (105 / 16) * 1 * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp0 (by positivity))
            hd1 (abs_nonneg _) (by positivity)) hss_abs (abs_nonneg _) (by positivity))
          (Real.exp_pos _).le
      have h1 : (s ^ 2)⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4) (by nlinarith [sq_nonneg s])
      have h2 : (s ^ 2)⁻¹ * (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) ≤
          (s ^ 4)⁻¹ * (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by gcongr
      have hsq' : (s⁻¹ * polyMollifier1D ((x 0 - x₀ 0) / s) *
          polyMollifier1D_d1 ((x 1 - x₀ 1) / s) *
          smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) ^ 2 ≤
          (s ^ 2)⁻¹ * (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
        have h' := sq_le_sq' (by linarith [(abs_le.mp hab).1]) (abs_le.mp hab).2
        rw [mul_one] at h'
        calc _ ≤ (s⁻¹ * (35 / 32) * (105 / 16) * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) ^ 2 := h'
          _ = (s ^ 2)⁻¹ * (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 *
                Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
              rw [mul_pow, mul_pow, mul_pow, inv_pow, hexp2]
      exact (hsq'.trans h2).trans_eq (by ring)
    have ha2 : (roughWkbEnvGrad L r₀ x₀ s ρ x 2) ^ 2 ≤
        (35 / 32 : ℝ) ^ 4 * (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2) / s ^ 4 *
          Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      have ha2_eq : roughWkbEnvGrad L r₀ x₀ s ρ x 2 =
          roughTanBump x₀ s x *
            ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
              (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) *
            Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) := rfl
      rw [ha2_eq, mul_pow, mul_pow, hexp2]
      have hmid : ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
          (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 ≤
          (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2) / s ^ 4 := by
        have h1 : ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
            (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 ≤
            2 * ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 +
            2 * ((ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 := by
          nlinarith [sq_nonneg ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) +
            (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1))]
        have h2 : ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 ≤
            (35 / (8 * r₀)) ^ 2 / s ^ 4 := by
          have hsd1_sq : smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2 ≤ (35 / 16 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [(abs_le.mp hsd1).1]) (abs_le.mp hsd1).2
          have hsq : ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 ≤
              (35 / (8 * r₀)) ^ 2 := by
            rw [mul_pow]
            calc (2 / r₀) ^ 2 * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2
                ≤ (2 / r₀) ^ 2 * (35 / 16 : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsd1_sq (sq_nonneg _)
              _ = (35 / (8 * r₀)) ^ 2 := by ring
          exact hsq.trans (by
            rw [le_div_iff₀ (pow_pos hs 4)]
            nlinarith [sq_nonneg (35 / (8 * r₀))])
        have h3 : ((ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 ≤
            ρ ^ 2 / s ^ 4 := by
          rw [mul_pow, div_pow, show (s ^ 2) ^ 2 = s ^ 4 by ring]
          have hss2 : smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2 ≤ 1 := by
            nlinarith only [hss.1, hss.2]
          exact (mul_le_mul_of_nonneg_left hss2 (by positivity)).trans_eq (mul_one _)
        linarith [show (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2) / s ^ 4 =
          2 * ((35 / (8 * r₀)) ^ 2 / s ^ 4) + 2 * (ρ ^ 2 / s ^ 4) by ring]
      calc (roughTanBump x₀ s x) ^ 2 *
            ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) -
              (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)) ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
          ≤ (35 / 32 : ℝ) ^ 4 * ((2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2) / s ^ 4) *
            Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by gcongr
        _ = _ := by ring
    have hb_sum : ∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2 ≤
        (35 / 32 : ℝ) ^ 4 * ‖ξ‖ ^ 2 / s ^ 4 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
      have hb0 : roughWkbPhaseGrad L r₀ x₀ ξ s ρ x 0 =
          (ξ 0 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x := rfl
      have hb1 : roughWkbPhaseGrad L r₀ x₀ ξ s ρ x 1 =
          (ξ 1 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x := rfl
      have hb2 : roughWkbPhaseGrad L r₀ x₀ ξ s ρ x 2 = 0 := rfl
      rw [Fin.sum_univ_three, hb0, hb1, hb2, zero_pow two_ne_zero, add_zero]
      have hξ_sq : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have henv_sq : (roughWkbEnv L r₀ x₀ s ρ x) ^ 2 ≤
          (35 / 32 : ℝ) ^ 4 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
        unfold roughWkbEnv roughNormCut
        rw [mul_pow, mul_pow, hexp2]
        have hss2 : smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2 ≤ 1 := by
          nlinarith only [hss.1, hss.2]
        calc (roughTanBump x₀ s x) ^ 2 * smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2 *
              Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
            ≤ (35 / 32 : ℝ) ^ 4 * 1 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by gcongr
          _ = _ := by ring
      have hlhs : ((ξ 0 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x) ^ 2 +
          ((ξ 1 / s ^ 2) * roughWkbEnv L r₀ x₀ s ρ x) ^ 2 =
          (‖ξ‖ ^ 2 / s ^ 4) * (roughWkbEnv L r₀ x₀ s ρ x) ^ 2 := by
        rw [← hξ_sq]; ring
      rw [hlhs]
      calc (‖ξ‖ ^ 2 / s ^ 4) * (roughWkbEnv L r₀ x₀ s ρ x) ^ 2
          ≤ (‖ξ‖ ^ 2 / s ^ 4) *
              ((35 / 32 : ℝ) ^ 4 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) :=
            mul_le_mul_of_nonneg_left henv_sq (by positivity)
        _ = _ := by ring
    have ha_sum : (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) =
        (roughWkbEnvGrad L r₀ x₀ s ρ x 0) ^ 2 + (roughWkbEnvGrad L r₀ x₀ s ρ x 1) ^ 2 +
        (roughWkbEnvGrad L r₀ x₀ s ρ x 2) ^ 2 := Fin.sum_univ_three _
    rw [ha_sum]
    unfold roughGradSupC
    set E2 : ℝ := Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
    set B0 : ℝ := (35 / (8 * r₀)) ^ 2
    set S4 : ℝ := s ^ 4
    have hcomb : (35 / 32 : ℝ) ^ 2 * ((105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
          (2 * B0 + 2 * ρ ^ 2 + ‖ξ‖ ^ 2)) / S4 * E2 =
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / S4 * E2 +
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / S4 * E2 +
        (35 / 32 : ℝ) ^ 4 * (2 * B0 + 2 * ρ ^ 2) / S4 * E2 +
        (35 / 32 : ℝ) ^ 4 * ‖ξ‖ ^ 2 / S4 * E2 := by ring
    have hsum_le : (roughWkbEnvGrad L r₀ x₀ s ρ x 0) ^ 2 +
        (roughWkbEnvGrad L r₀ x₀ s ρ x 1) ^ 2 +
        (roughWkbEnvGrad L r₀ x₀ s ρ x 2) ^ 2 +
        (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2) ≤
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / S4 * E2 +
        (35 / 32 : ℝ) ^ 2 * (105 / 16 : ℝ) ^ 2 / S4 * E2 +
        (35 / 32 : ℝ) ^ 4 * (2 * B0 + 2 * ρ ^ 2) / S4 * E2 +
        (35 / 32 : ℝ) ^ 4 * ‖ξ‖ ^ 2 / S4 * E2 :=
      add_le_add (add_le_add (add_le_add ha0 ha1) ha2) hb_sum
    exact hsum_le.trans_eq hcomb.symm
  · rw [ite_eq_right hsupp]
    have hz : roughWkbEnv L r₀ x₀ s ρ x = 0 ∧ roughWkbEnvGrad L r₀ x₀ s ρ x = 0 := by
      by_cases h0 : |x 0 - x₀ 0| ≤ s
      · have h1 : s < |x 1 - x₀ 1| := not_le.mp fun h => hsupp ⟨h0, h⟩
        have hgt : 1 ≤ |(x 1 - x₀ 1) / s| := by
          rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h1.le
        have hp : polyMollifier1D ((x 1 - x₀ 1) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h1)]
        have hd : polyMollifier1D_d1 ((x 1 - x₀ 1) / s) = 0 := polyMollifier1D_d1_eq_zero_of_ge hgt
        exact ⟨by simp [roughWkbEnv, roughTanBump, hp], by
          ext i; match i with
          | 0 => simp [roughWkbEnvGrad, hp]
          | 1 => simp [roughWkbEnvGrad, hd]
          | 2 => simp [roughWkbEnvGrad, roughTanBump, hp]⟩
      · have h0' : s < |x 0 - x₀ 0| := not_le.mp h0
        have hgt : 1 ≤ |(x 0 - x₀ 0) / s| := by
          rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h0'.le
        have hp : polyMollifier1D ((x 0 - x₀ 0) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h0')]
        have hd : polyMollifier1D_d1 ((x 0 - x₀ 0) / s) = 0 := polyMollifier1D_d1_eq_zero_of_ge hgt
        exact ⟨by simp [roughWkbEnv, roughTanBump, hp], by
          ext i; match i with
          | 0 => simp [roughWkbEnvGrad, hd]
          | 1 => simp [roughWkbEnvGrad, hp]
          | 2 => simp [roughWkbEnvGrad, roughTanBump, hp]⟩
    simp [hz.1, hz.2, roughWkbPhaseGrad, Fin.sum_univ_three]

/-- Explicit closed-form `C^{0,α}` energy perturbation constant `C_H` for `E_A - E_{A(p₀)}`. -/
noncomputable def roughHolderEnergyC (r₀ ρ ξn : ℝ) : ℝ :=
  12 * roughGradSupC r₀ ρ ξn * (3 / ρ + 1 / (2 * ρ ^ 2))

/-- Explicit `C^{0,α}` Cauchy–Schwarz perturbation constant for `B_{A - A(p₀)}(w, e)`. -/
noncomputable def roughHolderBilinC (r₀ ρ ξn : ℝ) : ℝ :=
  Real.sqrt (36 * roughGradSupC r₀ ρ ξn * (12 / ρ + 1 / ρ ^ 3))

private lemma rpow_le_one_add_of_le_one {u α : ℝ} (hu : 0 ≤ u) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    u ^ α ≤ 1 + u := by
  by_cases h1 : u ≤ 1
  · exact (Real.rpow_le_one hu h1 hα0.le).trans (by linarith)
  · push Not at h1
    exact (Real.rpow_le_rpow_of_exponent_le h1.le hα1).trans (by rw [Real.rpow_one]; linarith)

private lemma rpow_le_one_add_sq_of_le_two {u β : ℝ} (hu : 0 ≤ u) (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    u ^ β ≤ 1 + u ^ 2 := by
  by_cases h1 : u ≤ 1
  · exact (Real.rpow_le_one hu h1 hβ0.le).trans (by nlinarith [sq_nonneg u])
  · push Not at h1
    exact (Real.rpow_le_rpow_of_exponent_le h1.le hβ2).trans (by rw [Real.rpow_two]; linarith)

private lemma rpow_add_le_two_mul {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    (a + b) ^ α ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
  have hm : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  calc (a + b) ^ α ≤ (2 * max a b) ^ α := Real.rpow_le_rpow (by linarith) hm hα.le
    _ = (2 : ℝ) ^ α * (max a b) ^ α := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha α]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb α]

private lemma norm_sub_pt3_le_box {L s : ℝ} {x₀ : R2} {x : R3}
    (h0 : |x 0 - x₀ 0| ≤ s) (h1 : |x 1 - x₀ 1| ≤ s) (h2 : 0 ≤ x 2 + L / 2) :
    ‖x - pt3 x₀ (-L / 2)‖ ≤ 2 * s + (x 2 + L / 2) := by
  have hsq : ‖x - pt3 x₀ (-L / 2)‖ ^ 2 ≤ (2 * s + (x 2 + L / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc0 : (x - pt3 x₀ (-L / 2)) 0 = x 0 - x₀ 0 := by
      simp [pt3, b3, EuclideanSpace.basisFun_apply]
    have hc1 : (x - pt3 x₀ (-L / 2)) 1 = x 1 - x₀ 1 := by
      simp [pt3, b3, EuclideanSpace.basisFun_apply]
    have hc2 : (x - pt3 x₀ (-L / 2)) 2 = x 2 + L / 2 := by
      simp [pt3, b3, EuclideanSpace.basisFun_apply]; ring
    simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]
    have hs0 : (x 0 - x₀ 0) ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
    have hs1 : (x 1 - x₀ 1) ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have hs_nn : 0 ≤ s := (abs_nonneg _).trans h0
    nlinarith only [hs0, hs1, hs_nn, h2]
  have hrhs_nn : 0 ≤ 2 * s + (x 2 + L / 2) := by linarith [(abs_nonneg _).trans h0]
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

private lemma quad_matrix_entry_bound {M : Matrix (Fin 3) (Fin 3) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j : Fin 3, |M i j| ≤ B) (u v : Fin 3 → ℝ) :
    |dotProduct u (M.mulVec v)| ≤ 3 * B * Real.sqrt (∑ i : Fin 3, u i ^ 2) *
      Real.sqrt (∑ j : Fin 3, v j ^ 2) := by
  have heq : dotProduct u (M.mulVec v) = ∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  have h1 : |∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * v j| ≤
      B * (∑ i : Fin 3, |u i|) * (∑ j : Fin 3, |v j|) := by
    calc |∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * v j|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, u i * M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |u i * M i j * v j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, B * |u i| * |v j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            calc |u i| * |M i j| * |v j| ≤ |u i| * B * |v j| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _)) (abs_nonneg _)
              _ = B * |u i| * |v j| := by ring
      _ = B * (∑ i : Fin 3, |u i|) * (∑ j : Fin 3, |v j|) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcs3 : ∀ w : Fin 3 → ℝ,
      ∑ i : Fin 3, |w i| ≤ Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, w i ^ 2) :=
    fun w => by
      have hsq : (∑ i : Fin 3, |w i|) ^ 2 ≤ 3 * ∑ i : Fin 3, w i ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (|w 0| - |w 1|), sq_nonneg (|w 0| - |w 2|),
          sq_nonneg (|w 1| - |w 2|), sq_abs (w 0), sq_abs (w 1), sq_abs (w 2)]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.le_sqrt_of_sq_le hsq
  calc |∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * v j|
      ≤ B * (∑ i : Fin 3, |u i|) * (∑ j : Fin 3, |v j|) := h1
    _ ≤ B * (Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, u i ^ 2)) *
          (Real.sqrt 3 * Real.sqrt (∑ j : Fin 3, v j ^ 2)) := by
        have hnn_u : 0 ≤ ∑ i : Fin 3, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hnn_v : 0 ≤ ∑ j : Fin 3, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hcs3 u) hB) (hcs3 v) hnn_v (by positivity)
    _ = 3 * B * Real.sqrt (∑ i : Fin 3, u i ^ 2) * Real.sqrt (∑ j : Fin 3, v j ^ 2) := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        linear_combination B * Real.sqrt (∑ i : Fin 3, u i ^ 2) *
          Real.sqrt (∑ j : Fin 3, v j ^ 2) * h3

/-- **Explicit Closed-Form `C^{0,α}` Energy Perturbation Bound (Zero Smoothness on `A`):**
if `|A_{ij}(x) - A_{ij}(p₀)| ≤ L_A ‖x - p₀‖^α` (`0 < α ≤ 1`), then
`|(E_A(w_c) + E_A(w_s)) - (E_{A(p₀)}(w_c) + E_{A(p₀)}(w_s))| ≤
roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * s^α`! -/
theorem roughWkbPair_holder_energy_err {L r₀ s α L_A ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hLA : 0 ≤ L_A) (hρ : 0 < ρ)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hA_sym : ∀ x, (A x).IsSymm)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hA_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) :
    let p₀ := pt3 x₀ (-L / 2)
    |(anisoWeakBilin L A (roughWkbCos L r₀ x₀ ξ s ρ) (roughWkbCos L r₀ x₀ ξ s ρ) +
        anisoWeakBilin L A (roughWkbSin L r₀ x₀ ξ s ρ) (roughWkbSin L r₀ x₀ ξ s ρ)) -
      (anisoWeakBilin L (fun _ => A p₀) (roughWkbCos L r₀ x₀ ξ s ρ) (roughWkbCos L r₀ x₀ ξ s ρ) +
        anisoWeakBilin L (fun _ => A p₀) (roughWkbSin L r₀ x₀ ξ s ρ) (roughWkbSin L r₀ x₀ ξ s ρ))| ≤
      roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * s ^ α := by
  intro p₀
  let wc := roughWkbCos L r₀ x₀ ξ s ρ
  let ws := roughWkbSin L r₀ x₀ ξ s ρ
  have hwc : ContDiff ℝ 1 wc := (contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)
  have hws : ContDiff ℝ 1 ws := (contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)
  let dA : AnisoMatR 3 := fun x => A x - A p₀
  have hdA_cont : ∀ i j : Fin 3, Continuous (fun x => dA x i j) := fun i j =>
    (hA_cont i j).sub continuous_const
  have hdiff_eq : (anisoWeakBilin L A wc wc + anisoWeakBilin L A ws ws) -
      (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws) =
      ∫ x in boxSetND b3 L,
        (dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
            ((dA x).mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x)) +
          dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
            ((dA x).mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))) := by
    have hsub1 : anisoWeakBilin L A wc wc - anisoWeakBilin L (fun _ => A p₀) wc wc =
        anisoWeakBilin L dA wc wc := by
      unfold anisoWeakBilin anisoWeakEnergy
      rw [← integral_sub (integrableOn_anisoWeakBilin hA_cont hwc hwc)
        (integrableOn_anisoWeakBilin (A := fun _ => A p₀) (fun _ _ => continuous_const) hwc hwc)]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        simp [dA, Matrix.sub_mulVec, dotProduct_sub]
    have hsub2 : anisoWeakBilin L A ws ws - anisoWeakBilin L (fun _ => A p₀) ws ws =
        anisoWeakBilin L dA ws ws := by
      unfold anisoWeakBilin anisoWeakEnergy
      rw [← integral_sub (integrableOn_anisoWeakBilin hA_cont hws hws)
        (integrableOn_anisoWeakBilin (A := fun _ => A p₀) (fun _ _ => continuous_const) hws hws)]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        simp [dA, Matrix.sub_mulVec, dotProduct_sub]
    have hrearr : (anisoWeakBilin L A wc wc + anisoWeakBilin L A ws ws) -
        (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws) =
        anisoWeakBilin L dA wc wc + anisoWeakBilin L dA ws ws := by linarith [hsub1, hsub2]
    rw [hrearr]
    unfold anisoWeakBilin anisoWeakEnergy
    rw [← integral_add (integrableOn_anisoWeakBilin hdA_cont hwc hwc)
      (integrableOn_anisoWeakBilin hdA_cont hws hws)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    obtain ⟨hc, hs'⟩ := gradVec_roughWkbPair_eq hr₀.ne' hs.ne' x₀ ξ x
    have hsym_d : (dA x).IsSymm := (hA_sym x).sub (hA_sym p₀)
    change dotProduct (gradVec wc x) ((dA x).mulVec (gradVec wc x)) +
      dotProduct (gradVec ws x) ((dA x).mulVec (gradVec ws x)) = _
    rw [hc, hs']
    exact quadForm_cos_sin_pair_eq hsym_d _ _ _
  rw [hdiff_eq]
  -- Pointwise bound using quad_matrix_entry_bound and t^α ≤ s^{2α} (1 + t / s²)
  let g : R3 → ℝ := fun x =>
    dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
        ((dA x).mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x)) +
      dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
        ((dA x).mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))
  have hg_cont : Continuous g := by
    have hcont_a : ∀ i : Fin 3,
        Continuous (fun x : R3 => roughWkbEnvGrad L r₀ x₀ s ρ x i) := fun i => by
      have heq : (fun x : R3 => roughWkbEnvGrad L r₀ x₀ s ρ x i) =
          fun x => gradVec (roughWkbEnv L r₀ x₀ s ρ) x i :=
        funext fun x => (congrFun (gradVec_roughWkbEnv_eq hr₀.ne' hs.ne' x₀ x) i).symm
      rw [heq]
      exact continuous_gradVec_coord ((contDiff_roughWkbEnv L r₀ x₀ s ρ).of_le (by norm_num)) i
    have hcont_b : ∀ i : Fin 3,
        Continuous (fun x : R3 => roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) := fun i => by
      fin_cases i
      · exact continuous_const.mul (contDiff_roughWkbEnv L r₀ x₀ s ρ).continuous
      · exact continuous_const.mul (contDiff_roughWkbEnv L r₀ x₀ s ρ).continuous
      · exact continuous_const
    have h1 : Continuous (fun x => dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
        ((dA x).mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x))) := by
      have heq : (fun x => dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
          ((dA x).mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x))) =
          fun x => ∑ i : Fin 3, ∑ j : Fin 3,
            roughWkbEnvGrad L r₀ x₀ s ρ x i * (dA x i j * roughWkbEnvGrad L r₀ x₀ s ρ x j) := by
        funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hcont_a i).mul ((hdA_cont i j).mul (hcont_a j))
    have h2 : Continuous (fun x => dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
        ((dA x).mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))) := by
      have heq : (fun x => dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
          ((dA x).mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))) =
          fun x => ∑ i : Fin 3, ∑ j : Fin 3,
            roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i *
              (dA x i j * roughWkbPhaseGrad L r₀ x₀ ξ s ρ x j) := by
        funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hcont_b i).mul ((hdA_cont i j).mul (hcont_b j))
    exact h1.add h2
  -- Split |g x| into two terms: O(s^α) * E² + O(s^{α-2}) * t * E²
  set Gc := roughGradSupC r₀ ρ ‖ξ‖
  have hGc : 0 ≤ Gc := roughGradSupC_nonneg r₀ ρ ‖ξ‖
  have hpt_bd : ∀ x ∈ boxSetND b3 L, |g x| ≤
      if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
        (3 * L_A * Gc / s ^ 4) *
          (6 * s ^ α * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) +
            2 * s ^ (α - 2) * (x 2 + L / 2) * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)))
      else 0 := fun x hx => by
    have hbox_z : 0 ≤ x 2 + L / 2 := by
      have h2 := hx 2
      have hi : ⟪b3 2, x⟫ = x 2 := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at h2; linarith [h2.1]
    have hgsq := roughWkbPair_grad_sq_le (L := L) (r₀ := r₀) (ρ := ρ) hs hs1 x₀ ξ x
    have hq_le : |g x| ≤ 3 * (L_A * ‖x - p₀‖ ^ α) *
        ((∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) +
          (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2)) := by
      have ha := quad_matrix_entry_bound (M := dA x) (by positivity)
        (fun i j => hA_hol x hx i j) (roughWkbEnvGrad L r₀ x₀ s ρ x)
        (roughWkbEnvGrad L r₀ x₀ s ρ x)
      have hb := quad_matrix_entry_bound (M := dA x) (by positivity)
        (fun i j => hA_hol x hx i j) (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
        (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
      have hsq_a : Real.sqrt (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) *
          Real.sqrt (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) =
          ∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2 :=
        Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsq_b : Real.sqrt (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2) *
          Real.sqrt (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2) =
          ∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2 :=
        Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have ha' : |dotProduct (roughWkbEnvGrad L r₀ x₀ s ρ x)
          ((dA x).mulVec (roughWkbEnvGrad L r₀ x₀ s ρ x))| ≤
          3 * (L_A * ‖x - p₀‖ ^ α) * ∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2 := by
        rwa [mul_assoc, hsq_a] at ha
      have hb' : |dotProduct (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
          ((dA x).mulVec (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x))| ≤
          3 * (L_A * ‖x - p₀‖ ^ α) * ∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2 := by
        rwa [mul_assoc, hsq_b] at hb
      exact (abs_add_le _ _).trans (by linarith)
    by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
    · rw [ite_eq_left hsupp] at hgsq ⊢
      have hnorm : ‖x - p₀‖ ^ α ≤ 6 * s ^ α + 2 * s ^ (α - 2) * (x 2 + L / 2) := by
        have hn1 := norm_sub_pt3_le_box hsupp.1 hsupp.2 hbox_z
        have h2a : (2 : ℝ) ^ α ≤ 2 := by
          calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
            _ = 2 := Real.rpow_one 2
        have h1 : ‖x - p₀‖ ^ α ≤ (2 * s + (x 2 + L / 2)) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hn1 hα0.le
        have h2 := rpow_add_le_two_mul (a := 2 * s) (b := x 2 + L / 2) (by positivity) hbox_z hα0
        have h3 : (2 * s) ^ α ≤ 2 * s ^ α := by
          rw [Real.mul_rpow (by norm_num) hs.le]
          exact mul_le_mul_of_nonneg_right h2a (Real.rpow_nonneg hs.le α)
        have h4 : (x 2 + L / 2) ^ α ≤ s ^ (2 * α) + s ^ (2 * α - 2) * (x 2 + L / 2) := by
          have hu := rpow_le_one_add_of_le_one (u := (x 2 + L / 2) / s ^ 2) (by positivity) hα0 hα1
          have hmul := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (sq_nonneg s) α)
          have hlhs : (s ^ 2) ^ α * ((x 2 + L / 2) / s ^ 2) ^ α = (x 2 + L / 2) ^ α := by
            rw [← Real.mul_rpow (sq_nonneg s) (by positivity),
              mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
          have hrhs1 : (s ^ 2) ^ α = s ^ (2 * α) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
          have hrhs2 : (s ^ 2) ^ α * ((x 2 + L / 2) / s ^ 2) =
              s ^ (2 * α - 2) * (x 2 + L / 2) := by
            rw [hrhs1, Real.rpow_sub hs, Real.rpow_two]; ring
          rw [hlhs, mul_add, mul_one, hrhs2, hrhs1] at hmul
          exact hmul
        have hs_a : s ^ (2 * α) ≤ s ^ α :=
          Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
        have hs_a2 : s ^ (2 * α - 2) ≤ s ^ (α - 2) :=
          Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
        have h4' : (x 2 + L / 2) ^ α ≤ s ^ α + s ^ (α - 2) * (x 2 + L / 2) := by
          have := mul_le_mul_of_nonneg_right hs_a2 hbox_z; linarith
        calc ‖x - p₀‖ ^ α ≤ (2 : ℝ) ^ α * ((2 * s) ^ α + (x 2 + L / 2) ^ α) := h1.trans h2
          _ ≤ 2 * (2 * s ^ α + (s ^ α + s ^ (α - 2) * (x 2 + L / 2))) :=
              mul_le_mul h2a (by linarith) (by positivity) (by norm_num)
          _ = 6 * s ^ α + 2 * s ^ (α - 2) * (x 2 + L / 2) := by ring
      calc |g x| ≤ 3 * (L_A * ‖x - p₀‖ ^ α) *
            ((Gc / s ^ 4) * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) :=
            hq_le.trans (mul_le_mul_of_nonneg_left hgsq (by positivity))
        _ ≤ 3 * (L_A * (6 * s ^ α + 2 * s ^ (α - 2) * (x 2 + L / 2))) *
            ((Gc / s ^ 4) * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) := by gcongr
        _ = _ := by ring
    · rw [ite_eq_right hsupp] at hgsq ⊢
      exact hq_le.trans (by
        have h0 : 3 * (L_A * ‖x - p₀‖ ^ α) *
            ((∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) +
              (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2)) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hgsq
            (by positivity : (0 : ℝ) ≤ 3 * (L_A * ‖x - p₀‖ ^ α))
          simpa using this
        exact h0)
  -- Integrate the 2-term bound over Q_L via integral_exp_neg_mul_le & integral_mul_exp_neg_mul_le
  have h1 : |∫ x in boxSetND b3 L, g x| ≤ ∫ x in boxSetND b3 L, |g x| :=
    abs_integral_le_integral_abs
  refine h1.trans ?_
  -- Use Fubini on |g x| bounded by a separable sum of two continuous functions
  let Φ_z : ℝ → ℝ := fun z =>
    (3 * L_A * Gc / s ^ 4) *
      (6 * s ^ α * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)) +
        2 * s ^ (α - 2) * (z + L / 2) * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)))
  have hΦz_int : ∫ z in (-L / 2)..(L / 2), Φ_z z ≤
      (3 * L_A * Gc / s ^ 4) * (3 / ρ + 1 / (2 * ρ ^ 2)) * s ^ (α + 2) := by
    have hsh := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => (3 * L_A * Gc / s ^ 4) *
        (6 * s ^ α * Real.exp (-(2 * ρ / s ^ 2) * t) +
          2 * s ^ (α - 2) * t * Real.exp (-(2 * ρ / s ^ 2) * t)))
      (a := -L / 2) (b := L / 2) (L / 2)
    rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at hsh
    change ∫ z in (-L / 2)..(L / 2), (3 * L_A * Gc / s ^ 4) *
        (6 * s ^ α * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)) +
          2 * s ^ (α - 2) * (z + L / 2) * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2))) ≤ _
    rw [hsh, intervalIntegral.integral_const_mul]
    have hc1 : Continuous (fun t : ℝ => 6 * s ^ α * Real.exp (-(2 * ρ / s ^ 2) * t)) := by fun_prop
    have hc2 : Continuous (fun t : ℝ => 2 * s ^ (α - 2) * t *
        Real.exp (-(2 * ρ / s ^ 2) * t)) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have hmul2 : (∫ t in (0 : ℝ)..L, 2 * s ^ (α - 2) * t * Real.exp (-(2 * ρ / s ^ 2) * t)) =
        (2 * s ^ (α - 2)) * ∫ t in (0 : ℝ)..L, t * Real.exp (-(2 * ρ / s ^ 2) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hmul2]
    have hi1 := integral_exp_neg_mul_le (c := 2 * ρ / s ^ 2) (T := L) (by positivity)
    have hi2 := integral_mul_exp_neg_mul_le (c := 2 * ρ / s ^ 2) (T := L) (by positivity) hL.le
    have hsum : 6 * s ^ α * (1 / (2 * ρ / s ^ 2)) + 2 * s ^ (α - 2) * (1 / (2 * ρ / s ^ 2) ^ 2) =
        (3 / ρ + 1 / (2 * ρ ^ 2)) * s ^ (α + 2) := by
      have ha2 : s ^ α * s ^ 2 = s ^ (α + 2) := by
        rw [Real.rpow_add hs, Real.rpow_two]
      have ham2 : s ^ (α - 2) * s ^ 4 = s ^ (α + 2) := by
        rw [Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_two]; field_simp [hs.ne']
      have ht1 : 6 * s ^ α * (1 / (2 * ρ / s ^ 2)) = (3 / ρ) * (s ^ α * s ^ 2) := by
        field_simp [hρ.ne', hs.ne']; ring
      have ht2 : 2 * s ^ (α - 2) * (1 / (2 * ρ / s ^ 2) ^ 2) =
          (1 / (2 * ρ ^ 2)) * (s ^ (α - 2) * s ^ 4) := by
        field_simp [hρ.ne', hs.ne']
      rw [ht1, ht2, ha2, ham2]; ring
    calc (3 * L_A * Gc / s ^ 4) *
          (6 * s ^ α * (∫ t in (0 : ℝ)..L, Real.exp (-(2 * ρ / s ^ 2) * t)) +
            2 * s ^ (α - 2) * (∫ t in (0 : ℝ)..L, t * Real.exp (-(2 * ρ / s ^ 2) * t)))
        ≤ (3 * L_A * Gc / s ^ 4) *
          (6 * s ^ α * (1 / (2 * ρ / s ^ 2)) +
            2 * s ^ (α - 2) * (1 / (2 * ρ / s ^ 2) ^ 2)) := by gcongr
      _ = _ := by rw [hsum]; ring
  have hsup_box : ∫ x in boxSetND b3 L, |g x| ≤ 4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), Φ_z z := by
    have hΦ_c : Continuous Φ_z := by dsimp only [Φ_z]; fun_prop
    exact integral_box_le_of_supp_z hL hs hx0 hx1 hg_cont hΦ_c
      (fun z hz _ => by
        dsimp only [Φ_z]
        have hz0 : 0 ≤ z + L / 2 := by linarith
        positivity)
      hpt_bd
  calc ∫ x in boxSetND b3 L, |g x|
      ≤ 4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), Φ_z z := hsup_box
    _ ≤ 4 * s ^ 2 * ((3 * L_A * Gc / s ^ 4) * (3 / ρ + 1 / (2 * ρ ^ 2)) * s ^ (α + 2)) :=
        mul_le_mul_of_nonneg_left hΦz_int (by positivity)
    _ = roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * s ^ α := by
        unfold roughHolderEnergyC; dsimp only [Gc]
        rw [Real.rpow_add hs, Real.rpow_two]
        field_simp [hs.ne', hρ.ne']; ring

/-- **Explicit Closed-Form `C^{0,α}` Bilinear Perturbation Bound (`|B_{A - A(p₀)}(w, e)|`):**
for `w ∈ {roughWkbCos, roughWkbSin}` and ANY `C¹` `e : R3 → ℝ`,
`|anisoWeakBilin L (fun x => A x - A p₀) w e| ≤
roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s^α * ‖∇e‖_{L²}`! -/
theorem roughWkb_holder_bilin_err {L r₀ s α L_A ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hLA : 0 ≤ L_A) (hρ : 0 < ρ)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hA_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    let p₀ := pt3 x₀ (-L / 2)
    let gradE := Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2)
    |anisoWeakBilin L (fun x => A x - A p₀) (roughWkbCos L r₀ x₀ ξ s ρ) e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * gradE ∧
    |anisoWeakBilin L (fun x => A x - A p₀) (roughWkbSin L r₀ x₀ ξ s ρ) e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * gradE := by
  intro p₀ gradE
  -- Generic Cauchy-Schwarz helper for any w whose |∇w(x)|² ≤ |a(x)|² + |b(x)|²
  have hgen : ∀ (w : R3 → ℝ), ContDiff ℝ 1 w →
      (∀ x, ∑ i : Fin 3, (gradVec w x i) ^ 2 ≤
        (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) +
          (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2)) →
      |anisoWeakBilin L (fun x => A x - A p₀) w e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * gradE := by
    intro w hw hw_sq
    let F : R3 → ℝ := fun x =>
      3 * (L_A * ‖x - p₀‖ ^ α) * Real.sqrt (∑ i : Fin 3, (gradVec w x i) ^ 2)
    let G : R3 → ℝ := fun x => Real.sqrt (∑ i : Fin 3, (gradVec e x i) ^ 2)
    have hF_c : Continuous F := by
      dsimp only [F]
      have h1 : Continuous (fun x : R3 => ‖x - p₀‖ ^ α) :=
        ((continuous_id.sub continuous_const).norm).rpow_const fun _ => Or.inr hα0.le
      have h2 : Continuous (fun x : R3 => Real.sqrt (∑ i : Fin 3, (gradVec w x i) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
          (continuous_gradVec_coord hw i).pow 2)
      exact (continuous_const.mul (continuous_const.mul h1)).mul h2
    have hG_c : Continuous G :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (continuous_gradVec_coord he i).pow 2)
    have hF2_int : IntegrableOn (fun x => (F x) ^ 2) (boxSetND b3 L) volume :=
      Complex.reCLM.integrable_comp
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hF_c.pow 2)))
    have hG2_int : IntegrableOn (fun x => (G x) ^ 2) (boxSetND b3 L) volume :=
      Complex.reCLM.integrable_comp
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hG_c.pow 2)))
    have hFG_int : IntegrableOn (fun x => F x * G x) (boxSetND b3 L) volume :=
      Complex.reCLM.integrable_comp
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hF_c.mul hG_c)))
    have hpt : ∀ x ∈ boxSetND b3 L,
        |dotProduct (gradVec w x) ((A x - A p₀).mulVec (gradVec e x))| ≤ F x * G x := fun x hx => by
      have h := quad_matrix_entry_bound (M := A x - A p₀) (by positivity)
        (fun i j => hA_hol x hx i j) (gradVec w x) (gradVec e x)
      simpa [F, G, mul_assoc] using h
    have hcs : ∫ x in boxSetND b3 L, F x * G x ≤
        Real.sqrt (∫ x in boxSetND b3 L, (F x) ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, (G x) ^ 2) := by
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x in boxSetND b3 L, (F x) ^ 2) +
          2 * t * (∫ x in boxSetND b3 L, F x * G x) +
          (∫ x in boxSetND b3 L, (G x) ^ 2) := fun t => by
        have hpt_nn : ∀ x, 0 ≤ t ^ 2 * (F x) ^ 2 + 2 * t * (F x * G x) + (G x) ^ 2 := fun x => by
          nlinarith [sq_nonneg (t * F x + G x)]
        have hi : 0 ≤ ∫ x in boxSetND b3 L,
            (t ^ 2 * (F x) ^ 2 + 2 * t * (F x * G x) + (G x) ^ 2) :=
          setIntegral_nonneg (measurableSet_boxSetND b3 L) (fun x _ => hpt_nn x)
        have h1 : ∫ x in boxSetND b3 L,
            ((t ^ 2 * (F x) ^ 2 + 2 * t * (F x * G x)) + (G x) ^ 2) =
            (∫ x in boxSetND b3 L, (t ^ 2 * (F x) ^ 2 + 2 * t * (F x * G x))) +
              ∫ x in boxSetND b3 L, (G x) ^ 2 :=
          integral_add ((hF2_int.const_mul _).add (hFG_int.const_mul _)) hG2_int
        have h2 : ∫ x in boxSetND b3 L, (t ^ 2 * (F x) ^ 2 + 2 * t * (F x * G x)) =
            (∫ x in boxSetND b3 L, t ^ 2 * (F x) ^ 2) +
              ∫ x in boxSetND b3 L, 2 * t * (F x * G x) :=
          integral_add (hF2_int.const_mul _) (hFG_int.const_mul _)
        rw [h1, h2, integral_const_mul, integral_const_mul] at hi
        exact hi
      set A0 := ∫ x in boxSetND b3 L, (F x) ^ 2
      set B0 := ∫ x in boxSetND b3 L, F x * G x
      set C0 := ∫ x in boxSetND b3 L, (G x) ^ 2
      have hA0 : 0 ≤ A0 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
      have hC0 : 0 ≤ C0 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
      have hsq : B0 ^ 2 ≤ A0 * C0 := by
        by_cases hA_zero : A0 = 0
        · rw [hA_zero, zero_mul]
          by_contra hpos; push Not at hpos
          have hBne : B0 ≠ 0 := fun h => by
            rw [h, zero_pow two_ne_zero] at hpos; exact lt_irrefl _ hpos
          have hbad := hquad (-(C0 + 1) / (2 * B0))
          rw [hA_zero, mul_zero, zero_add] at hbad
          have hsimp : 2 * (-(C0 + 1) / (2 * B0)) * B0 = -(C0 + 1) := by field_simp [hBne]
          linarith
        · have hAp : 0 < A0 := lt_of_le_of_ne hA0 (Ne.symm hA_zero)
          have hmin := hquad (-B0 / A0)
          have hsimp : (-B0 / A0) ^ 2 * A0 + 2 * (-B0 / A0) * B0 + C0 =
              (A0 * C0 - B0 ^ 2) / A0 := by field_simp [hAp.ne']; ring
          rw [hsimp] at hmin
          have := (div_nonneg_iff.mp hmin).resolve_right (fun h => by linarith [h.2])
          linarith [this.1]
      rw [← Real.sqrt_mul hA0]
      exact Real.le_sqrt_of_sq_le hsq
    have hG_eq : Real.sqrt (∫ x in boxSetND b3 L, (G x) ^ 2) = gradE := by
      congr 1; refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hF_bd : ∫ x in boxSetND b3 L, (F x) ^ 2 ≤
        (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α) ^ 2 := by
      set Gc := roughGradSupC r₀ ρ ‖ξ‖
      have hGc : 0 ≤ Gc := roughGradSupC_nonneg r₀ ρ ‖ξ‖
      let Ψ_z : ℝ → ℝ := fun z =>
        (9 * L_A ^ 2 * Gc / s ^ 4) *
          (24 * s ^ (2 * α) * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)) +
            4 * s ^ (2 * α - 4) * (z + L / 2) ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * (z + L / 2)))
      have hF_pt : ∀ x ∈ boxSetND b3 L, (F x) ^ 2 ≤
          if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then Ψ_z (x 2) else 0 := fun x hx => by
        have hbox_z : 0 ≤ x 2 + L / 2 := by
          have h2 := hx 2
          have hi : ⟪b3 2, x⟫ = x 2 := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at h2; linarith [h2.1]
        have hF2 : (F x) ^ 2 = 9 * L_A ^ 2 * (‖x - p₀‖ ^ α) ^ 2 *
            (∑ i : Fin 3, (gradVec w x i) ^ 2) := by
          dsimp only [F]; rw [mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
        have hgsq := (hw_sq x).trans
          (roughWkbPair_grad_sq_le (L := L) (r₀ := r₀) (ρ := ρ) hs hs1 x₀ ξ x)
        rw [hF2]
        by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
        · rw [ite_eq_left hsupp] at hgsq ⊢
          have h2a_le : ‖x - p₀‖ ^ (2 * α) ≤
              24 * s ^ (2 * α) + 4 * s ^ (2 * α - 4) * (x 2 + L / 2) ^ 2 := by
            have hn1 := norm_sub_pt3_le_box hsupp.1 hsupp.2 hbox_z
            have h1 : ‖x - p₀‖ ^ (2 * α) ≤ (2 * s + (x 2 + L / 2)) ^ (2 * α) :=
              Real.rpow_le_rpow (norm_nonneg _) hn1 (by positivity)
            have h2 := rpow_add_le_two_mul (a := 2 * s) (b := x 2 + L / 2) (α := 2 * α)
              (by positivity) hbox_z (by positivity)
            have h4a : (2 : ℝ) ^ (2 * α) ≤ 4 := by
              calc (2 : ℝ) ^ (2 * α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 4 := by rw [Real.rpow_two]; norm_num
            have h3 : (2 * s) ^ (2 * α) ≤ 4 * s ^ (2 * α) := by
              rw [Real.mul_rpow (by norm_num) hs.le]
              exact mul_le_mul_of_nonneg_right h4a (Real.rpow_nonneg hs.le _)
            have h4 : (x 2 + L / 2) ^ (2 * α) ≤
                s ^ (4 * α) + s ^ (4 * α - 4) * (x 2 + L / 2) ^ 2 := by
              have hu := rpow_le_one_add_sq_of_le_two (u := (x 2 + L / 2) / s ^ 2)
                (β := 2 * α) (by positivity) (by positivity) (by linarith)
              have hmul := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (sq_nonneg s) (2 * α))
              have hlhs : (s ^ 2) ^ (2 * α) * ((x 2 + L / 2) / s ^ 2) ^ (2 * α) =
                  (x 2 + L / 2) ^ (2 * α) := by
                rw [← Real.mul_rpow (sq_nonneg s) (by positivity),
                  mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
              have hrhs1 : (s ^ 2) ^ (2 * α) = s ^ (4 * α) := by
                rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; congr 1; ring
              have hrhs2 : (s ^ 2) ^ (2 * α) * ((x 2 + L / 2) / s ^ 2) ^ 2 =
                  s ^ (4 * α - 4) * (x 2 + L / 2) ^ 2 := by
                rw [hrhs1, div_pow, Real.rpow_sub hs,
                  show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                ring
              rw [hlhs, mul_add, mul_one, hrhs2, hrhs1] at hmul
              exact hmul
            have hs_a : s ^ (4 * α) ≤ s ^ (2 * α) :=
              Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
            have hs_a4 : s ^ (4 * α - 4) ≤ s ^ (2 * α - 4) :=
              Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
            have h4' : (x 2 + L / 2) ^ (2 * α) ≤
                s ^ (2 * α) + s ^ (2 * α - 4) * (x 2 + L / 2) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hs_a4 (sq_nonneg (x 2 + L / 2)); linarith
            calc ‖x - p₀‖ ^ (2 * α) ≤ (2 : ℝ) ^ (2 * α) * ((2 * s) ^ (2 * α) +
                  (x 2 + L / 2) ^ (2 * α)) := h1.trans h2
              _ ≤ 4 * (4 * s ^ (2 * α) + (s ^ (2 * α) + s ^ (2 * α - 4) * (x 2 + L / 2) ^ 2)) :=
                  mul_le_mul h4a (by linarith) (by positivity) (by norm_num)
              _ ≤ 24 * s ^ (2 * α) + 4 * s ^ (2 * α - 4) * (x 2 + L / 2) ^ 2 := by
                  nlinarith [Real.rpow_nonneg hs.le (2 * α)]
          have hpow_eq : (‖x - p₀‖ ^ α) ^ 2 = ‖x - p₀‖ ^ (2 * α) := by
            rw [← Real.rpow_natCast (‖x - p₀‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
          rw [hpow_eq]
          calc 9 * L_A ^ 2 * ‖x - p₀‖ ^ (2 * α) * (∑ i : Fin 3, (gradVec w x i) ^ 2)
              ≤ 9 * L_A ^ 2 * (24 * s ^ (2 * α) + 4 * s ^ (2 * α - 4) * (x 2 + L / 2) ^ 2) *
                ((Gc / s ^ 4) * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))) := by gcongr
            _ = Ψ_z (x 2) := by dsimp only [Ψ_z]; ring
        · rw [ite_eq_right hsupp] at hgsq ⊢
          have h0 : ∑ i : Fin 3, (gradVec w x i) ^ 2 = 0 :=
            le_antisymm hgsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [h0, mul_zero]
      have hΨ_int : ∫ z in (-L / 2)..(L / 2), Ψ_z z ≤
          (9 * L_A ^ 2 * Gc / s ^ 4) * (12 / ρ + 1 / ρ ^ 3) * s ^ (2 * α + 2) := by
        have hsh := intervalIntegral.integral_comp_add_right
          (f := fun t : ℝ => (9 * L_A ^ 2 * Gc / s ^ 4) *
            (24 * s ^ (2 * α) * Real.exp (-(2 * ρ / s ^ 2) * t) +
              4 * s ^ (2 * α - 4) * t ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * t)))
          (a := -L / 2) (b := L / 2) (L / 2)
        rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at hsh
        dsimp only [Ψ_z]
        rw [hsh, intervalIntegral.integral_const_mul]
        have hc1 : Continuous (fun t : ℝ => 24 * s ^ (2 * α) *
            Real.exp (-(2 * ρ / s ^ 2) * t)) := by fun_prop
        have hc2 : Continuous (fun t : ℝ => 4 * s ^ (2 * α - 4) * t ^ 2 *
            Real.exp (-(2 * ρ / s ^ 2) * t)) := by fun_prop
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        have hmul2 : (∫ t in (0 : ℝ)..L, 4 * s ^ (2 * α - 4) * t ^ 2 *
              Real.exp (-(2 * ρ / s ^ 2) * t)) =
            (4 * s ^ (2 * α - 4)) * ∫ t in (0 : ℝ)..L, t ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * t) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ => by ring
        rw [hmul2]
        have hi1 := integral_exp_neg_mul_le (c := 2 * ρ / s ^ 2) (T := L) (by positivity)
        have hi2 := integral_sq_mul_exp_neg_mul_le
          (c := 2 * ρ / s ^ 2) (T := L) (by positivity) hL.le
        have hsum : 24 * s ^ (2 * α) * (1 / (2 * ρ / s ^ 2)) +
            4 * s ^ (2 * α - 4) * (2 / (2 * ρ / s ^ 2) ^ 3) =
            (12 / ρ + 1 / ρ ^ 3) * s ^ (2 * α + 2) := by
          have h1 : s ^ (2 * α) * s ^ 2 = s ^ (2 * α + 2) := by
            rw [Real.rpow_add hs, Real.rpow_two]
          have h2 : s ^ (2 * α - 4) * s ^ 6 = s ^ (2 * α + 2) := by
            rw [Real.rpow_sub hs, Real.rpow_add hs,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
            field_simp [hs.ne']
          have ht1 : 24 * s ^ (2 * α) * (1 / (2 * ρ / s ^ 2)) =
              (12 / ρ) * (s ^ (2 * α) * s ^ 2) := by
            field_simp [hρ.ne', hs.ne']; ring
          have ht2 : 4 * s ^ (2 * α - 4) * (2 / (2 * ρ / s ^ 2) ^ 3) =
              (1 / ρ ^ 3) * (s ^ (2 * α - 4) * s ^ 6) := by
            field_simp [hρ.ne', hs.ne']; ring
          rw [ht1, ht2, h1, h2]; ring
        calc (9 * L_A ^ 2 * Gc / s ^ 4) *
              (24 * s ^ (2 * α) * (∫ t in (0 : ℝ)..L, Real.exp (-(2 * ρ / s ^ 2) * t)) +
                4 * s ^ (2 * α - 4) * (∫ t in (0 : ℝ)..L, t ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * t)))
            ≤ (9 * L_A ^ 2 * Gc / s ^ 4) *
              (24 * s ^ (2 * α) * (1 / (2 * ρ / s ^ 2)) +
                4 * s ^ (2 * α - 4) * (2 / (2 * ρ / s ^ 2) ^ 3)) := by gcongr
          _ = _ := by rw [hsum]; ring
      have hsup_F : ∫ x in boxSetND b3 L, (F x) ^ 2 ≤
          4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), Ψ_z z := by
        have hΨ_c : Continuous Ψ_z := by dsimp only [Ψ_z]; fun_prop
        have hF2_c : Continuous (fun x => (F x) ^ 2) := hF_c.pow 2
        have hres := integral_box_le_of_supp_z hL hs hx0 hx1 hF2_c hΨ_c
          (fun z _ _ => by dsimp only [Ψ_z]; positivity)
          (fun x hx => by rw [abs_of_nonneg (sq_nonneg _)]; exact hF_pt x hx)
        have heq_int : ∫ x in boxSetND b3 L, |(F x) ^ 2| = ∫ x in boxSetND b3 L, (F x) ^ 2 :=
          setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => abs_of_nonneg (sq_nonneg _)
        rwa [heq_int] at hres
      calc ∫ x in boxSetND b3 L, (F x) ^ 2
          ≤ 4 * s ^ 2 * ∫ z in (-L / 2)..(L / 2), Ψ_z z := hsup_F
        _ ≤ 4 * s ^ 2 * ((9 * L_A ^ 2 * Gc / s ^ 4) * (12 / ρ + 1 / ρ ^ 3) * s ^ (2 * α + 2)) :=
            mul_le_mul_of_nonneg_left hΨ_int (by positivity)
        _ ≤ (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α) ^ 2 := by
            unfold roughHolderBilinC
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hpow : (s ^ α) ^ 2 = s ^ (2 * α) := by
              rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs.le]; congr 1; ring
            have h2a2 : s ^ (2 * α + 2) = s ^ (2 * α) * s ^ 2 := by
              rw [Real.rpow_add hs, Real.rpow_two]
            rw [hpow, h2a2]
            dsimp only [Gc]
            exact le_of_eq (by field_simp [hs.ne', hρ.ne']; ring)
    have habs : |anisoWeakBilin L (fun x => A x - A p₀) w e| ≤ ∫ x in boxSetND b3 L, F x * G x := by
      unfold anisoWeakBilin anisoWeakEnergy
      refine abs_integral_le_integral_abs.trans ?_
      exact setIntegral_mono_on
        (integrableOn_anisoWeakBilin (fun i j => (hA_cont i j).sub continuous_const) hw he).abs
        hFG_int (measurableSet_boxSetND b3 L) hpt
    have hsqrtF : Real.sqrt (∫ x in boxSetND b3 L, (F x) ^ 2) ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α := by
      refine Real.sqrt_le_iff.mpr ⟨by unfold roughHolderBilinC; positivity, hF_bd⟩
    calc |anisoWeakBilin L (fun x => A x - A p₀) w e|
        ≤ ∫ x in boxSetND b3 L, F x * G x := habs
      _ ≤ Real.sqrt (∫ x in boxSetND b3 L, (F x) ^ 2) *
            Real.sqrt (∫ x in boxSetND b3 L, (G x) ^ 2) := hcs
      _ = Real.sqrt (∫ x in boxSetND b3 L, (F x) ^ 2) * gradE := by rw [hG_eq]
      _ ≤ (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α) * gradE :=
          mul_le_mul_of_nonneg_right hsqrtF (Real.sqrt_nonneg _)
  have hsq_both : ∀ x,
      (∑ i : Fin 3, (gradVec (roughWkbCos L r₀ x₀ ξ s ρ) x i) ^ 2) +
        (∑ i : Fin 3, (gradVec (roughWkbSin L r₀ x₀ ξ s ρ) x i) ^ 2) =
      (∑ i : Fin 3, (roughWkbEnvGrad L r₀ x₀ s ρ x i) ^ 2) +
        (∑ i : Fin 3, (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x i) ^ 2) := fun x => by
    obtain ⟨hc, hs'⟩ := gradVec_roughWkbPair_eq hr₀.ne' hs.ne' x₀ ξ x
    have h1 := quadForm_cos_sin_pair_eq (M := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      Matrix.isSymm_one (roughWkbEnvGrad L r₀ x₀ s ρ x) (roughWkbPhaseGrad L r₀ x₀ ξ s ρ x)
      ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)
    rw [← hc, ← hs'] at h1
    simpa [dotProduct, Matrix.one_mulVec, sq] using h1
  refine ⟨hgen _ ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)) fun x => ?_,
    hgen _ ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)) fun x => ?_⟩
  · linarith [hsq_both x, Finset.sum_nonneg (s := Finset.univ)
      fun i (_ : i ∈ Finset.univ) => sq_nonneg (gradVec (roughWkbSin L r₀ x₀ ξ s ρ) x i)]
  · linarith [hsq_both x, Finset.sum_nonneg (s := Finset.univ)
      fun i (_ : i ∈ Finset.univ) => sq_nonneg (gradVec (roughWkbCos L r₀ x₀ ξ s ρ) x i)]

/-- Explicit closed-form `H^{-1}` constant-coefficient PDE residual constant `C_P`. -/
noncomputable def roughPdeHinvC (L r₀ C_max ρ ξn : ℝ) : ℝ :=
  (Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ξn) +
    (L / Real.sqrt 12) * (2 * Real.sqrt L) *
      (240 * C_max * (150 + 60 * ξn) / (ρ ^ 4 * r₀ ^ 4) +
        96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3))

theorem roughPdeHinvC_nonneg {L r₀ C_max ρ ξn : ℝ} (hL : 0 < L) (hr₀ : 0 < r₀)
    (hC : 0 ≤ C_max) (hρ : 0 < ρ) (hξ : 0 ≤ ξn) :
    0 ≤ roughPdeHinvC L r₀ C_max ρ ξn := by
  unfold roughPdeHinvC; positivity

private lemma matrix_entry_abs_le_of_elliptic {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (i j : Fin 3) : |M i j| ≤ C_max := by
  have hsng : ∀ a b : Fin 3,
      dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b (1 : ℝ))) = M a b := fun a b => by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ k : Fin 3, 0 ≤ M k k ∧ M k k ≤ C_max := fun k => by
    have h := hM_ell (Pi.single k (1 : ℝ))
    have hsum : (∑ m : Fin 3, (Pi.single k (1 : ℝ) : Fin 3 → ℝ) m ^ 2) = 1 := by
      simp [Pi.single_apply]
    rw [hsum, hsng k k, mul_one, mul_one] at h
    exact ⟨by linarith [h.1], h.2⟩
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i).1]; exact (hdiag i).2
  · have hp := hM_ell (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have hm := hM_ell (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    have hsym : M j i = M i j := by
      have := congrFun (congrFun hM_sym i) j; simpa [Matrix.transpose_apply] using this
    have hsp : (∑ m : Fin 3,
        (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin 3 → ℝ) m ^ 2) = 2 := by
      have h1 : ∀ m : Fin 3, (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin 3 → ℝ) m ^ 2 =
          (if m = i then (1 : ℝ) else 0) + (if m = j then 1 else 0) := fun m => by
        simp only [Pi.add_apply, Pi.single_apply]
        by_cases hmi : m = i
        · subst hmi; simp [hij]
        · by_cases hmj : m = j
          · subst hmj; simp [hmi]
          · simp [hmi, hmj]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hsm : (∑ m : Fin 3,
        (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin 3 → ℝ) m ^ 2) = 2 := by
      have h1 : ∀ m : Fin 3, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin 3 → ℝ) m ^ 2 =
          (if m = i then (1 : ℝ) else 0) + (if m = j then 1 else 0) := fun m => by
        simp only [Pi.sub_apply, Pi.single_apply]
        by_cases hmi : m = i
        · subst hmi; simp [hij]
        · by_cases hmj : m = j
          · subst hmj; simp [hmi]
          · simp [hmi, hmj]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hdp : dotProduct (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
        (M.mulVec (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) = M i i + M j j + 2 * M i j := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hsng, hsng, hsng, hsng, hsym]
      ring
    have hdm : dotProduct (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
        (M.mulVec (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) = M i i + M j j - 2 * M i j := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hsng, hsng, hsng, hsng, hsym]
      ring
    rw [hsp, hdp] at hp; rw [hsm, hdm] at hm
    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2, (hdiag i).1, (hdiag j).1]

private lemma box_L2_cs {L : ℝ} {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |∫ x in boxSetND b3 L, f x * g x| ≤
      Real.sqrt (∫ x in boxSetND b3 L, (f x) ^ 2) *
      Real.sqrt (∫ x in boxSetND b3 L, (g x) ^ 2) := by
  have hf2 : IntegrableOn (fun x => (f x) ^ 2) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hf.pow 2)))
  have hg2 : IntegrableOn (fun x => (g x) ^ 2) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hg.pow 2)))
  have hfg : IntegrableOn (fun x => f x * g x) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp (hf.mul hg)))
  set A0 := ∫ x in boxSetND b3 L, (f x) ^ 2
  set B0 := ∫ x in boxSetND b3 L, f x * g x
  set C0 := ∫ x in boxSetND b3 L, (g x) ^ 2
  have hA0 : 0 ≤ A0 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C0 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A0 + 2 * t * B0 + C0 := fun t => by
    have hi : 0 ≤ ∫ x in boxSetND b3 L,
        (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2) :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => by
        nlinarith [sq_nonneg (t * f x + g x)]
    have h1 : ∫ x in boxSetND b3 L, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2) =
        (∫ x in boxSetND b3 L, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x))) + C0 :=
      integral_add ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2
    have h2 : ∫ x in boxSetND b3 L, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) =
        t ^ 2 * A0 + 2 * t * B0 := by
      have h2a : ∫ x in boxSetND b3 L, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) =
          (∫ x in boxSetND b3 L, t ^ 2 * (f x) ^ 2) +
          (∫ x in boxSetND b3 L, 2 * t * (f x * g x)) :=
        integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
      rw [h2a, integral_const_mul, integral_const_mul]
    linarith
  have hsq : B0 ^ 2 ≤ A0 * C0 := by
    by_cases hAz : A0 = 0
    · rw [hAz, zero_mul]
      by_contra hpos; push Not at hpos
      have hBne : B0 ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hpos; exact lt_irrefl _ hpos
      have hbad := hquad (-(C0 + 1) / (2 * B0))
      rw [hAz, mul_zero, zero_add] at hbad
      have hs : 2 * (-(C0 + 1) / (2 * B0)) * B0 = -(C0 + 1) := by field_simp [hBne]
      linarith
    · have hAp : 0 < A0 := lt_of_le_of_ne hA0 (Ne.symm hAz)
      have hmin := hquad (-B0 / A0)
      have hs : (-B0 / A0) ^ 2 * A0 + 2 * (-B0 / A0) * B0 + C0 = (A0 * C0 - B0 ^ 2) / A0 := by
        field_simp [hAp.ne']; ring
      rw [hs] at hmin
      have := (div_nonneg_iff.mp hmin).resolve_right (fun h => by linarith [h.2])
      linarith [this.1]
  rw [← Real.sqrt_mul hA0, ← Real.sqrt_sq_eq_abs B0]
  exact Real.sqrt_le_sqrt hsq

private lemma roughWkb_const_div_eq {L r₀ s ρ signA signB : ℝ}
    (hs : 0 < s) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM02 : M₀ 0 2 = 0) (hM12 : M₀ 1 2 = 0) {x₀ ξ : R2}
    (heik : M₀ 2 2 * ρ ^ 2 =
      M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2)
    {trigA trigB : ℝ → ℝ}
    (hdA : ∀ t, HasDerivAt trigA (signA * trigB t) t)
    (hdB : ∀ t, HasDerivAt trigB (signB * trigA t) t)
    (hsign : signA * signB = -1)
    (hw_c2 : ContDiff ℝ 2 (fun x : R3 => roughWkbEnv L r₀ x₀ s ρ x *
      trigA ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)))
    (x : R3) :
    let w : R3 → ℝ := fun y => roughWkbEnv L r₀ x₀ s ρ y *
      trigA ((ξ 0 * (y 0 - x₀ 0) + ξ 1 * (y 1 - x₀ 1)) / s ^ 2)
    let φ0 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 0) / s)
    let φ1 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 1) / s)
    let dφ0 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 0) / s)
    let dφ1 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 1) / s)
    let ddφ0 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 0) / s)
    let ddφ1 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 1) / s)
    let θf : R3 → ℝ := fun y => (ξ 0 * (y 0 - x₀ 0) + ξ 1 * (y 1 - x₀ 1)) / s ^ 2
    let T : R3 → ℝ := fun y =>
      (M₀ 0 0 * (ddφ0 (y 0) * φ1 (y 1)) + 2 * M₀ 0 1 * (dφ0 (y 0) * dφ1 (y 1)) +
        M₀ 1 1 * (φ0 (y 0) * ddφ1 (y 1))) * trigA (θf y) +
      (2 * signA / s ^ 2) *
        ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (y 0) * φ1 (y 1)) +
          (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (y 0) * dφ1 (y 1))) * trigB (θf y)
    let N : ℝ → ℝ := fun z =>
      let v := 2 * (z + L / 2) / r₀ - 1
      (4 / r₀ ^ 2) * smoothstep7_d2 v - (4 * ρ / (r₀ * s ^ 2)) * smoothstep7_d1 v
    divAnisoOpND b3 (anisoRealToC (fun _ => M₀)) (fun y => (w y : ℂ)) x =
      ((Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        (roughNormCut L r₀ x * T x +
          N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x)) : ℝ) : ℂ) := by
  intro w φ0 φ1 dφ0 dφ1 ddφ0 ddφ1 θf T N
  have hM20 : M₀ 2 0 = 0 := by
    have := congrFun (congrFun hM_sym 0) 2; simpa [Matrix.transpose_apply, hM02] using this
  have hM21 : M₀ 2 1 = 0 := by
    have := congrFun (congrFun hM_sym 1) 2; simpa [Matrix.transpose_apply, hM12] using this
  have hM10 : M₀ 1 0 = M₀ 0 1 := by
    have := congrFun (congrFun hM_sym 0) 1; simpa [Matrix.transpose_apply] using this
  have hdir_r : ∀ (j : Fin 3) (y : R3),
      dirDeriv b3 j (fun z => (w z : ℂ)) y = ((gradVec w y j : ℝ) : ℂ) := fun j y => by
    unfold dirDeriv gradVec
    have hfd := Complex.ofRealCLM.hasFDerivAt.comp y
      (hw_c2.differentiable (by norm_num) y).hasFDerivAt
    have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    change fderiv ℝ (Complex.ofRealCLM ∘ w) y (b3 j) = _
    rw [hfd.fderiv, hb3]; rfl
  have hgrad_w : ∀ y : R3,
      gradVec w y 0 = (dφ0 (y 0) * φ1 (y 1) * trigA (θf y) +
        signA * (ξ 0 / s ^ 2) * (φ0 (y 0) * φ1 (y 1)) * trigB (θf y)) *
        (roughNormCut L r₀ y * Real.exp (-ρ * (y 2 + L / 2) / s ^ 2)) ∧
      gradVec w y 1 = (φ0 (y 0) * dφ1 (y 1) * trigA (θf y) +
        signA * (ξ 1 / s ^ 2) * (φ0 (y 0) * φ1 (y 1)) * trigB (θf y)) *
        (roughNormCut L r₀ y * Real.exp (-ρ * (y 2 + L / 2) / s ^ 2)) ∧
      gradVec w y 2 = (φ0 (y 0) * φ1 (y 1) * trigA (θf y)) *
        (((2 / r₀) * smoothstep7_d1 (2 * (y 2 + L / 2) / r₀ - 1) -
          (ρ / s ^ 2) * smoothstep7 (2 * (y 2 + L / 2) / r₀ - 1)) *
          Real.exp (-ρ * (y 2 + L / 2) / s ^ 2)) := fun y => by
    have hdy := hw_c2.differentiable (by norm_num) y
    refine ⟨gradVec_eq_deriv_line hdy 0 ?_, gradVec_eq_deriv_line hdy 1 ?_,
      gradVec_eq_deriv_line hdy 2 ?_⟩
    · have hfun : (fun t : ℝ => w (y + t • b3 0)) = fun t =>
          (φ0 (y 0 + t) * trigA (θf y + (ξ 0 / s ^ 2) * t)) *
          (φ1 (y 1) * roughNormCut L r₀ y * Real.exp (-ρ * (y 2 + L / 2) / s ^ 2)) := by
        funext t
        have hθ : (ξ 0 * ((y + t • b3 0) 0 - x₀ 0) +
            ξ 1 * ((y + t • b3 0) 1 - x₀ 1)) / s ^ 2 = θf y + (ξ 0 / s ^ 2) * t := by
          simp [θf]; ring
        dsimp only [w, roughWkbEnv, roughTanBump, roughNormCut, φ0, φ1]
        rw [hθ, coord_add_smul_b3, coord_add_smul_b3, coord_add_smul_b3]
        simp only [Fin.reduceEq, ↓reduceIte, add_zero]; ring
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => φ0 (y 0 + t)) (dφ0 (y 0)) 0 := by
        have hc := HasDerivAt.comp (h₂ := φ0) (h := fun t : ℝ => y 0 + t) (0 : ℝ)
          (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 0) hs.ne' (y 0))
          ((hasDerivAt_id (0 : ℝ)).const_add (y 0))
        exact hc.congr_deriv (by simp [dφ0])
      have h2 : HasDerivAt (fun t : ℝ => trigA (θf y + (ξ 0 / s ^ 2) * t))
          (signA * trigB (θf y) * (ξ 0 / s ^ 2)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => θf y + (ξ 0 / s ^ 2) * t) (ξ 0 / s ^ 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 0 / s ^ 2)).const_add (θf y)
        have hc := HasDerivAt.comp (h₂ := trigA)
          (h := fun t : ℝ => θf y + (ξ 0 / s ^ 2) * t) (0 : ℝ)
          (by simpa [mul_zero, add_zero] using hdA (θf y)) hl
        exact hc.congr_deriv (by simp)
      refine ((h1.fun_mul h2).mul_const _).congr_deriv ?_
      simp only [add_zero, mul_zero]; ring
    · have hfun : (fun t : ℝ => w (y + t • b3 1)) = fun t =>
          (φ1 (y 1 + t) * trigA (θf y + (ξ 1 / s ^ 2) * t)) *
          (φ0 (y 0) * roughNormCut L r₀ y * Real.exp (-ρ * (y 2 + L / 2) / s ^ 2)) := by
        funext t
        have hθ : (ξ 0 * ((y + t • b3 1) 0 - x₀ 0) +
            ξ 1 * ((y + t • b3 1) 1 - x₀ 1)) / s ^ 2 = θf y + (ξ 1 / s ^ 2) * t := by
          simp [θf]; ring
        dsimp only [w, roughWkbEnv, roughTanBump, roughNormCut, φ0, φ1]
        rw [hθ, coord_add_smul_b3, coord_add_smul_b3, coord_add_smul_b3]
        simp only [Fin.reduceEq, ↓reduceIte, add_zero]; ring
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => φ1 (y 1 + t)) (dφ1 (y 1)) 0 := by
        have hc := HasDerivAt.comp (h₂ := φ1) (h := fun t : ℝ => y 1 + t) (0 : ℝ)
          (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 1) hs.ne' (y 1))
          ((hasDerivAt_id (0 : ℝ)).const_add (y 1))
        exact hc.congr_deriv (by simp [dφ1])
      have h2 : HasDerivAt (fun t : ℝ => trigA (θf y + (ξ 1 / s ^ 2) * t))
          (signA * trigB (θf y) * (ξ 1 / s ^ 2)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => θf y + (ξ 1 / s ^ 2) * t) (ξ 1 / s ^ 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 1 / s ^ 2)).const_add (θf y)
        have hc := HasDerivAt.comp (h₂ := trigA)
          (h := fun t : ℝ => θf y + (ξ 1 / s ^ 2) * t) (0 : ℝ)
          (by simpa [mul_zero, add_zero] using hdA (θf y)) hl
        exact hc.congr_deriv (by simp)
      refine ((h1.fun_mul h2).mul_const _).congr_deriv ?_
      simp only [add_zero, mul_zero]; ring
    · have hfun : (fun t : ℝ => w (y + t • b3 2)) = fun t =>
          (φ0 (y 0) * φ1 (y 1) * trigA (θf y)) *
          (smoothstep7 (2 * (y 2 + t + L / 2) / r₀ - 1) *
            Real.exp (-ρ * (y 2 + t + L / 2) / s ^ 2)) := by
        funext t
        have hθ : (ξ 0 * ((y + t • b3 2) 0 - x₀ 0) +
            ξ 1 * ((y + t • b3 2) 1 - x₀ 1)) / s ^ 2 = θf y := by
          simp [θf]
        dsimp only [w, roughWkbEnv, roughTanBump, roughNormCut, φ0, φ1]
        rw [hθ, coord_add_smul_b3, coord_add_smul_b3, coord_add_smul_b3]
        simp only [Fin.reduceEq, ↓reduceIte, add_zero]; ring
      rw [hfun]
      have hv : HasDerivAt (fun t : ℝ => 2 * (y 2 + t + L / 2) / r₀ - 1) (2 / r₀) 0 := by
        have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add (y 2)).add_const (L / 2)).const_mul 2)
        exact ((h1.div_const r₀).sub_const 1).congr_deriv (by ring)
      have hη := HasDerivAt.comp (h₂ := smoothstep7)
        (h := fun t : ℝ => 2 * (y 2 + t + L / 2) / r₀ - 1) (0 : ℝ)
        (hasDerivAt_smoothstep7 (2 * (y 2 + 0 + L / 2) / r₀ - 1)) hv
      have hE_arg : HasDerivAt (fun t : ℝ => -ρ * (y 2 + t + L / 2) / s ^ 2) (-ρ / s ^ 2) 0 :=
        ((((((hasDerivAt_id (0 : ℝ)).const_add (y 2)).add_const (L / 2)).const_mul
          (-ρ)).div_const (s ^ 2))).congr_deriv (by ring)
      have hE := hE_arg.exp
      refine ((hη.fun_mul hE).const_mul _).congr_deriv ?_
      simp only [Function.comp_apply, add_zero]; ring
  have hdd_real : ∀ (i : Fin 3) (g : R3 → ℝ) (d : ℝ),
      ContDiff ℝ 1 g → HasDerivAt (fun t : ℝ => g (x + t • b3 i)) d 0 →
      dirDeriv b3 i (fun y => (g y : ℂ)) x = ((d : ℝ) : ℂ) := fun i g d hg hd => by
    unfold dirDeriv
    have h1 : HasDerivAt (fun t : ℝ => x + t • b3 i) (b3 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 i)).const_add x
    have hgc : ContDiff ℝ 1 (fun y => (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have h2 : HasFDerivAt (fun y => (g y : ℂ)) (fderiv ℝ (fun y => (g y : ℂ)) x)
        (x + (0 : ℝ) • b3 i) := by
      simpa only [zero_smul, add_zero] using (hgc.differentiable one_ne_zero x).hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hg_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => gradVec w y j) := fun j => by
    have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    have h1 : (fun y => gradVec w y j) = fun y => fderiv ℝ w y (b3 j) := by
      funext y; simp [gradVec, hb3]
    rw [h1]
    exact ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
      (show ContDiff ℝ (1 + 1) w from hw_c2)).2.2 (b3 j)
  have hd00 : HasDerivAt (fun t : ℝ => gradVec w (x + t • b3 0) 0)
      (((ddφ0 (x 0) * φ1 (x 1) - (ξ 0 ^ 2 / s ^ 4) * (φ0 (x 0) * φ1 (x 1))) * trigA (θf x) +
        (2 * signA * ξ 0 / s ^ 2) * (dφ0 (x 0) * φ1 (x 1)) * trigB (θf x)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))) 0 := by
    have hfun : (fun t : ℝ => gradVec w (x + t • b3 0) 0) = fun t =>
        (dφ0 (x 0 + t) * trigA (θf x + (ξ 0 / s ^ 2) * t) +
          signA * (ξ 0 / s ^ 2) * φ0 (x 0 + t) * trigB (θf x + (ξ 0 / s ^ 2) * t)) *
        (φ1 (x 1) * roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      have hθ : θf (x + t • b3 0) = θf x + (ξ 0 / s ^ 2) * t := by
        simp [θf]; ring
      rw [(hgrad_w (x + t • b3 0)).1]
      dsimp only [φ0, φ1, dφ0, roughNormCut]
      rw [hθ]; simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hd_dφ0 : HasDerivAt (fun t : ℝ => dφ0 (x 0 + t)) (ddφ0 (x 0)) 0 := by
      have hc := HasDerivAt.comp (h₂ := dφ0) (h := fun t : ℝ => x 0 + t) (0 : ℝ)
        (by simpa [add_zero] using
          (hasDerivAt_polyMollifier1D_d1_scaled (c := x₀ 0) hs.ne' (x 0)).const_mul s⁻¹)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
      exact hc.congr_deriv (by simp only [ddφ0, sq]; ring)
    have hd_φ0 : HasDerivAt (fun t : ℝ => φ0 (x 0 + t)) (dφ0 (x 0)) 0 := by
      have hc := HasDerivAt.comp (h₂ := φ0) (h := fun t : ℝ => x 0 + t) (0 : ℝ)
        (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 0) hs.ne' (x 0))
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
      exact hc.congr_deriv (by simp [dφ0])
    have hlθ : HasDerivAt (fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (ξ 0 / s ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 0 / s ^ 2)).const_add (θf x)
    have hA' := HasDerivAt.comp (h₂ := trigA)
      (h := fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdA (θf x)) hlθ
    have hB' := HasDerivAt.comp (h₂ := trigB)
      (h := fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdB (θf x)) hlθ
    refine (((hd_dφ0.fun_mul hA').fun_add
      ((hd_φ0.const_mul (signA * (ξ 0 / s ^ 2))).fun_mul hB')).mul_const _).congr_deriv ?_
    simp only [Function.comp_apply, add_zero, mul_zero]
    have hss : signA * signB = -1 := hsign
    linear_combination (φ0 (x 0) * φ1 (x 1) * trigA (θf x) * (ξ 0 / s ^ 2) * (ξ 0 / s ^ 2) *
      roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) * hss
  have hd01 : HasDerivAt (fun t : ℝ => gradVec w (x + t • b3 0) 1)
      (((dφ0 (x 0) * dφ1 (x 1) - (ξ 0 * ξ 1 / s ^ 4) * (φ0 (x 0) * φ1 (x 1))) * trigA (θf x) +
        signA * ((ξ 1 / s ^ 2) * (dφ0 (x 0) * φ1 (x 1)) +
          (ξ 0 / s ^ 2) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))) 0 := by
    have hfun : (fun t : ℝ => gradVec w (x + t • b3 0) 1) = fun t =>
        (φ0 (x 0 + t) * dφ1 (x 1) * trigA (θf x + (ξ 0 / s ^ 2) * t) +
          signA * (ξ 1 / s ^ 2) * φ0 (x 0 + t) * φ1 (x 1) *
            trigB (θf x + (ξ 0 / s ^ 2) * t)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      have hθ : θf (x + t • b3 0) = θf x + (ξ 0 / s ^ 2) * t := by
        simp [θf]; ring
      rw [(hgrad_w (x + t • b3 0)).2.1]
      dsimp only [φ0, φ1, dφ1, roughNormCut]
      rw [hθ]; simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hd_φ0 : HasDerivAt (fun t : ℝ => φ0 (x 0 + t)) (dφ0 (x 0)) 0 := by
      have hc := HasDerivAt.comp (h₂ := φ0) (h := fun t : ℝ => x 0 + t) (0 : ℝ)
        (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 0) hs.ne' (x 0))
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
      exact hc.congr_deriv (by simp [dφ0])
    have hlθ : HasDerivAt (fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (ξ 0 / s ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 0 / s ^ 2)).const_add (θf x)
    have hA' := HasDerivAt.comp (h₂ := trigA)
      (h := fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdA (θf x)) hlθ
    have hB' := HasDerivAt.comp (h₂ := trigB)
      (h := fun t : ℝ => θf x + (ξ 0 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdB (θf x)) hlθ
    refine ((((hd_φ0.mul_const (dφ1 (x 1))).fun_mul hA').fun_add
      (((hd_φ0.const_mul (signA * (ξ 1 / s ^ 2))).mul_const (φ1 (x 1))).fun_mul hB')).mul_const
      _).congr_deriv ?_
    simp only [Function.comp_apply, add_zero, mul_zero]
    have hss : signA * signB = -1 := hsign
    linear_combination (φ0 (x 0) * φ1 (x 1) * trigA (θf x) * (ξ 1 / s ^ 2) * (ξ 0 / s ^ 2) *
      roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) * hss
  have hd10 : HasDerivAt (fun t : ℝ => gradVec w (x + t • b3 1) 0)
      (((dφ0 (x 0) * dφ1 (x 1) - (ξ 0 * ξ 1 / s ^ 4) * (φ0 (x 0) * φ1 (x 1))) * trigA (θf x) +
        signA * ((ξ 1 / s ^ 2) * (dφ0 (x 0) * φ1 (x 1)) +
          (ξ 0 / s ^ 2) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))) 0 := by
    have hfun : (fun t : ℝ => gradVec w (x + t • b3 1) 0) = fun t =>
        (dφ0 (x 0) * φ1 (x 1 + t) * trigA (θf x + (ξ 1 / s ^ 2) * t) +
          signA * (ξ 0 / s ^ 2) * φ0 (x 0) * φ1 (x 1 + t) *
            trigB (θf x + (ξ 1 / s ^ 2) * t)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      have hθ : θf (x + t • b3 1) = θf x + (ξ 1 / s ^ 2) * t := by
        simp [θf]; ring
      rw [(hgrad_w (x + t • b3 1)).1]
      dsimp only [φ0, φ1, dφ0, roughNormCut]
      rw [hθ]; simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hd_φ1 : HasDerivAt (fun t : ℝ => φ1 (x 1 + t)) (dφ1 (x 1)) 0 := by
      have hc := HasDerivAt.comp (h₂ := φ1) (h := fun t : ℝ => x 1 + t) (0 : ℝ)
        (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 1) hs.ne' (x 1))
        ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
      exact hc.congr_deriv (by simp [dφ1])
    have hlθ : HasDerivAt (fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (ξ 1 / s ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 1 / s ^ 2)).const_add (θf x)
    have hA' := HasDerivAt.comp (h₂ := trigA)
      (h := fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdA (θf x)) hlθ
    have hB' := HasDerivAt.comp (h₂ := trigB)
      (h := fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdB (θf x)) hlθ
    refine ((((hd_φ1.const_mul (dφ0 (x 0))).fun_mul hA').fun_add
      ((hd_φ1.const_mul (signA * (ξ 0 / s ^ 2) * φ0 (x 0))).fun_mul hB')).mul_const
      _).congr_deriv ?_
    simp only [Function.comp_apply, add_zero, mul_zero]
    have hss : signA * signB = -1 := hsign
    linear_combination (φ0 (x 0) * φ1 (x 1) * trigA (θf x) * (ξ 0 / s ^ 2) * (ξ 1 / s ^ 2) *
      roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) * hss
  have hd11 : HasDerivAt (fun t : ℝ => gradVec w (x + t • b3 1) 1)
      (((φ0 (x 0) * ddφ1 (x 1) - (ξ 1 ^ 2 / s ^ 4) * (φ0 (x 0) * φ1 (x 1))) * trigA (θf x) +
        (2 * signA * ξ 1 / s ^ 2) * (φ0 (x 0) * dφ1 (x 1)) * trigB (θf x)) *
        (roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))) 0 := by
    have hfun : (fun t : ℝ => gradVec w (x + t • b3 1) 1) = fun t =>
        (dφ1 (x 1 + t) * trigA (θf x + (ξ 1 / s ^ 2) * t) +
          signA * (ξ 1 / s ^ 2) * φ1 (x 1 + t) * trigB (θf x + (ξ 1 / s ^ 2) * t)) *
        (φ0 (x 0) * roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) := by
      funext t
      have hθ : θf (x + t • b3 1) = θf x + (ξ 1 / s ^ 2) * t := by
        simp [θf]; ring
      rw [(hgrad_w (x + t • b3 1)).2.1]
      dsimp only [φ0, φ1, dφ1, roughNormCut]
      rw [hθ]; simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]; ring
    rw [hfun]
    have hd_dφ1 : HasDerivAt (fun t : ℝ => dφ1 (x 1 + t)) (ddφ1 (x 1)) 0 := by
      have hc := HasDerivAt.comp (h₂ := dφ1) (h := fun t : ℝ => x 1 + t) (0 : ℝ)
        (by simpa [add_zero] using
          (hasDerivAt_polyMollifier1D_d1_scaled (c := x₀ 1) hs.ne' (x 1)).const_mul s⁻¹)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
      exact hc.congr_deriv (by simp only [ddφ1, sq]; ring)
    have hd_φ1 : HasDerivAt (fun t : ℝ => φ1 (x 1 + t)) (dφ1 (x 1)) 0 := by
      have hc := HasDerivAt.comp (h₂ := φ1) (h := fun t : ℝ => x 1 + t) (0 : ℝ)
        (by simpa [add_zero] using hasDerivAt_polyMollifier1D_scaled (c := x₀ 1) hs.ne' (x 1))
        ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
      exact hc.congr_deriv (by simp [dφ1])
    have hlθ : HasDerivAt (fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (ξ 1 / s ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ξ 1 / s ^ 2)).const_add (θf x)
    have hA' := HasDerivAt.comp (h₂ := trigA)
      (h := fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdA (θf x)) hlθ
    have hB' := HasDerivAt.comp (h₂ := trigB)
      (h := fun t : ℝ => θf x + (ξ 1 / s ^ 2) * t) (0 : ℝ)
      (by simpa [mul_zero, add_zero] using hdB (θf x)) hlθ
    refine (((hd_dφ1.fun_mul hA').fun_add
      ((hd_φ1.const_mul (signA * (ξ 1 / s ^ 2))).fun_mul hB')).mul_const _).congr_deriv ?_
    simp only [Function.comp_apply, add_zero, mul_zero]
    have hss : signA * signB = -1 := hsign
    linear_combination (φ0 (x 0) * φ1 (x 1) * trigA (θf x) * (ξ 1 / s ^ 2) * (ξ 1 / s ^ 2) *
      roughNormCut L r₀ x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) * hss
  have hd22 : HasDerivAt (fun t : ℝ => gradVec w (x + t • b3 2) 2)
      ((φ0 (x 0) * φ1 (x 1) * trigA (θf x)) *
        ((N (x 2) + (ρ ^ 2 / s ^ 4) * roughNormCut L r₀ x) *
          Real.exp (-ρ * (x 2 + L / 2) / s ^ 2))) 0 := by
    have hfun : (fun t : ℝ => gradVec w (x + t • b3 2) 2) = fun t =>
        (φ0 (x 0) * φ1 (x 1) * trigA (θf x)) *
        (((2 / r₀) * smoothstep7_d1 (2 * (x 2 + t + L / 2) / r₀ - 1) -
          (ρ / s ^ 2) * smoothstep7 (2 * (x 2 + t + L / 2) / r₀ - 1)) *
          Real.exp (-ρ * (x 2 + t + L / 2) / s ^ 2)) := by
      funext t
      have hθ : θf (x + t • b3 2) = θf x := by simp [θf]
      rw [(hgrad_w (x + t • b3 2)).2.2]
      dsimp only [φ0, φ1]
      rw [hθ]; simp only [coord_add_smul_b3, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [hfun]
    have hv : HasDerivAt (fun t : ℝ => 2 * (x 2 + t + L / 2) / r₀ - 1) (2 / r₀) 0 := by
      have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).add_const (L / 2)).const_mul 2)
      exact ((h1.div_const r₀).sub_const 1).congr_deriv (by ring)
    have hη1 := HasDerivAt.comp (h₂ := smoothstep7_d1)
      (h := fun t : ℝ => 2 * (x 2 + t + L / 2) / r₀ - 1) (0 : ℝ)
      (hasDerivAt_smoothstep7_d1 (2 * (x 2 + 0 + L / 2) / r₀ - 1)) hv
    have hη0 := HasDerivAt.comp (h₂ := smoothstep7)
      (h := fun t : ℝ => 2 * (x 2 + t + L / 2) / r₀ - 1) (0 : ℝ)
      (hasDerivAt_smoothstep7 (2 * (x 2 + 0 + L / 2) / r₀ - 1)) hv
    have hE_arg : HasDerivAt (fun t : ℝ => -ρ * (x 2 + t + L / 2) / s ^ 2) (-ρ / s ^ 2) 0 :=
      ((((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).add_const (L / 2)).const_mul
        (-ρ)).div_const (s ^ 2))).congr_deriv (by ring)
    have hE := hE_arg.exp
    refine ((((hη1.const_mul (2 / r₀)).fun_sub (hη0.const_mul (ρ / s ^ 2))).fun_mul hE).const_mul
      _).congr_deriv ?_
    simp only [Function.comp_apply, add_zero, N, roughNormCut]; ring
  unfold divAnisoOpND
  rw [Fin.sum_univ_three]
  have hrow0 : (fun y : R3 => ∑ j : Fin 3, anisoRealToC (fun _ => M₀) y 0 j *
        dirDeriv b3 j (fun z => (w z : ℂ)) y) =
      fun y => ((M₀ 0 0 * gradVec w y 0 + M₀ 0 1 * gradVec w y 1 : ℝ) : ℂ) := by
    funext y; rw [Fin.sum_univ_three]; simp [anisoRealToC, hM02, hdir_r]
  have hrow1 : (fun y : R3 => ∑ j : Fin 3, anisoRealToC (fun _ => M₀) y 1 j *
        dirDeriv b3 j (fun z => (w z : ℂ)) y) =
      fun y => ((M₀ 0 1 * gradVec w y 0 + M₀ 1 1 * gradVec w y 1 : ℝ) : ℂ) := by
    funext y; rw [Fin.sum_univ_three]; simp [anisoRealToC, hM10, hM12, hdir_r]
  have hrow2 : (fun y : R3 => ∑ j : Fin 3, anisoRealToC (fun _ => M₀) y 2 j *
        dirDeriv b3 j (fun z => (w z : ℂ)) y) =
      fun y => ((M₀ 2 2 * gradVec w y 2 : ℝ) : ℂ) := by
    funext y; rw [Fin.sum_univ_three]; simp [anisoRealToC, hM20, hM21, hdir_r]
  rw [hrow0, hrow1, hrow2,
    hdd_real 0 _ _ ((contDiff_const.mul (hg_c1 0)).add (contDiff_const.mul (hg_c1 1)))
      ((hd00.const_mul (M₀ 0 0)).fun_add (hd01.const_mul (M₀ 0 1))),
    hdd_real 1 _ _ ((contDiff_const.mul (hg_c1 0)).add (contDiff_const.mul (hg_c1 1)))
      ((hd10.const_mul (M₀ 0 1)).fun_add (hd11.const_mul (M₀ 1 1))),
    hdd_real 2 _ _ (contDiff_const.mul (hg_c1 2)) (hd22.const_mul (M₀ 2 2)),
    ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  dsimp only [T]; unfold roughTanBump; dsimp only [φ0, φ1]
  linear_combination (φ0 (x 0) * φ1 (x 1) * trigA (θf x) * roughNormCut L r₀ x *
    Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) / s ^ 4) * heik

private lemma vanishesBoxBdryR_pt3_ends {L : ℝ} (hL : 0 < L)
    {e : R3 → ℝ} (he : Continuous e) (he_bdry : VanishesBoxBdryR L e)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Set.Icc (-L / 2) (L / 2)) (hu₁ : u₁ ∈ Set.Icc (-L / 2) (L / 2)) :
    e (pt3 (u₀ • e2 0 + u₁ • e2 1) (L / 2)) = 0 ∧
      e (pt3 (u₀ • e2 0 + u₁ • e2 1) (-L / 2)) = 0 := by
  have hbp_eq : ∀ a₀ a₁ z : ℝ, boxPoint b3 2 z ![a₀, a₁] = pt3 (a₀ • e2 0 + a₁ • e2 1) z :=
    fun a₀ a₁ z => by
      ext k
      have hi : ⟪b3 k, boxPoint b3 2 z ![a₀, a₁]⟫ = boxPoint b3 2 z ![a₀, a₁] k := by
        simp [b3, EuclideanSpace.inner_single_left]
      rw [← hi]
      match k with
      | 0 =>
        have h0 := boxPoint_inner_succAbove b3 2 z ![a₀, a₁] 0
        simp only [Fin.succAbove, Fin.castSucc_zero, Fin.reduceLT, ↓reduceIte] at h0
        rw [h0]; simp [pt3, e2, b3, EuclideanSpace.basisFun_apply]
      | 1 =>
        have h1 := boxPoint_inner_succAbove b3 2 z ![a₀, a₁] 1
        have hlt : (1 : Fin 2).castSucc < (2 : Fin 3) := by decide
        simp only [Fin.succAbove, hlt, ↓reduceIte] at h1
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, h1]
        simp [pt3, e2, b3, EuclideanSpace.basisFun_apply]
      | 2 =>
        rw [boxPoint_inner_same b3 2 z ![a₀, a₁]]; simp [pt3, b3, EuclideanSpace.basisFun_apply]
  have hcl_pair : ∀ (z0 : ℝ), (∀ a₀ a₁ : ℝ, a₀ ∈ Set.Ioc (-L / 2) (L / 2) →
      a₁ ∈ Set.Ioc (-L / 2) (L / 2) → e (pt3 (a₀ • e2 0 + a₁ • e2 1) z0) = 0) →
      e (pt3 (u₀ • e2 0 + u₁ • e2 1) z0) = 0 := fun z0 h0 => by
    set p : R3 := pt3 (u₀ • e2 0 + u₁ • e2 1) z0
    by_contra hne
    have hε : 0 < |e p| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (he.continuousAt (x := p)) (|e p|) hε
    set t : ℝ := min (δ / 4) (L / 4)
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have htL : t ≤ L / 4 := min_le_right _ _
    have htδ : t ≤ δ / 4 := min_le_left _ _
    let a₀ : ℝ := if u₀ ≤ 0 then u₀ + t else u₀ - t
    let a₁ : ℝ := if u₁ ≤ 0 then u₁ + t else u₁ - t
    have ha₀ : a₀ ∈ Set.Ioc (-L / 2) (L / 2) := by
      dsimp only [a₀]; split_ifs <;> constructor <;> linarith [hu₀.1, hu₀.2]
    have ha₁ : a₁ ∈ Set.Ioc (-L / 2) (L / 2) := by
      dsimp only [a₁]; split_ifs <;> constructor <;> linarith [hu₁.1, hu₁.2]
    set q : R3 := pt3 (a₀ • e2 0 + a₁ • e2 1) z0
    have hdist : dist q p < δ := by
      rw [dist_eq_norm]
      have hsq : ‖q - p‖ ^ 2 = 2 * t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hq0 : q 0 - p 0 = a₀ - u₀ := by simp [q, p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
        have hq1 : q 1 - p 1 = a₁ - u₁ := by simp [q, p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
        have hq2 : q 2 - p 2 = 0 := by simp [q, p, pt3, e2, b3, EuclideanSpace.basisFun_apply]
        have hs0 : (a₀ - u₀) ^ 2 = t ^ 2 := by dsimp only [a₀]; split_ifs <;> ring
        have hs1 : (a₁ - u₁) ^ 2 = t ^ 2 := by dsimp only [a₁]; split_ifs <;> ring
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hq0, hq1, hq2, hs0, hs1]; ring
      nlinarith only [hsq, ht.le, htδ, hδ, norm_nonneg (q - p)]
    have hlt := hcont hdist
    rw [h0 a₀ a₁ ha₀ ha₁, Real.dist_eq, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hcl_pair (L / 2) fun a₀ a₁ ha₀ ha₁ => ?_, hcl_pair (-L / 2) fun a₀ a₁ ha₀ ha₁ => ?_⟩
  · rw [← hbp_eq]
    exact (he_bdry 2 ![a₀, a₁] (fun i _ => by match i with | 0 => exact ha₀ | 1 => exact ha₁)).1
  · rw [← hbp_eq]
    exact (he_bdry 2 ![a₀, a₁] (fun i _ => by match i with | 0 => exact ha₀ | 1 => exact ha₁)).2

private lemma roughWkb_box_ibp_z {L r₀ s ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hρ : 0 < ρ)
    {e T : R3 → ℝ} (he : ContDiff ℝ 2 e) (he_bdry : VanishesBoxBdryR L e)
    (hcont_T : Continuous T) (hT_indep : ∀ (y0 : R2) (z : ℝ), T (pt3 y0 z) = T (pt3 y0 0)) :
    let A1 : R3 → ℝ := fun x =>
      (s ^ 2 / ρ) * T x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) * roughNormCut L r₀ x
    let A2 : R3 → ℝ := fun x =>
      (s ^ 2 / ρ) * T x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1))
    ∫ x in boxSetND b3 L, e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        (roughNormCut L r₀ x * T x)) =
      (∫ x in boxSetND b3 L, A1 x * gradVec e x 2) + (∫ x in boxSetND b3 L, A2 x * e x) := by
  intro A1 A2
  have hd1_ss_c : Continuous smoothstep7_d1 :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_smoothstep7_d1 v).continuousAt
  have hE_c : Continuous (fun x : R3 => Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)).div_const
      (s ^ 2))
  have hpart1_c : Continuous (fun x : R3 =>
      e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) * (roughNormCut L r₀ x * T x))) :=
    he.continuous.mul (hE_c.mul ((contDiff_roughNormCut L r₀).continuous.mul hcont_T))
  have hA1_c : Continuous A1 :=
    ((continuous_const.mul hcont_T).mul hE_c).mul (contDiff_roughNormCut L r₀).continuous
  have hA2_c : Continuous A2 := by
    dsimp only [A2]
    have hv_c : Continuous (fun x : R3 => 2 * (x 2 + L / 2) / r₀ - 1) :=
      ((continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)).div_const
        r₀).sub continuous_const
    exact ((continuous_const.mul hcont_T).mul hE_c).mul (continuous_const.mul (hd1_ss_c.comp hv_c))
  have hiA1 : IntegrableOn (fun x => A1 x * gradVec e x 2) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp (integrableOn_boxSetND_of_continuous b3 L
      (Complex.continuous_ofReal.comp
        (hA1_c.mul (continuous_gradVec_coord (he.of_le (by norm_num)) 2))))
  have hiA2 : IntegrableOn (fun x => A2 x * e x) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp (integrableOn_boxSetND_of_continuous b3 L
      (Complex.continuous_ofReal.comp (hA2_c.mul he.continuous)))
  have hadd_A : ∫ x in boxSetND b3 L, (A1 x * gradVec e x 2 + A2 x * e x) =
      (∫ x in boxSetND b3 L, A1 x * gradVec e x 2) + (∫ x in boxSetND b3 L, A2 x * e x) :=
    integral_add hiA1 hiA2
  have hA12_c : Continuous (fun x => A1 x * gradVec e x 2 + A2 x * e x) :=
    (hA1_c.mul (continuous_gradVec_coord (he.of_le (by norm_num)) 2)).add
      (hA2_c.mul he.continuous)
  rw [← hadd_A, integral_boxSetND_3D_real hL hpart1_c, integral_boxSetND_3D_real hL hA12_c]
  refine intervalIntegral.integral_congr fun u₀ hu₀ => ?_
  refine intervalIntegral.integral_congr fun u₁ hu₁ => ?_
  rw [Set.uIcc_of_le (by linarith)] at hu₀ hu₁
  have he_end := vanishesBoxBdryR_pt3_ends hL he.continuous he_bdry hu₀ hu₁
  let y0 : R2 := u₀ • e2 0 + u₁ • e2 1
  let F : ℝ → ℝ := fun z =>
    -(s ^ 2 / ρ) * T (pt3 y0 0) * Real.exp (-ρ * (z + L / 2) / s ^ 2) *
      smoothstep7 (2 * (z + L / 2) / r₀ - 1) * e (pt3 y0 z)
  have hF_deriv : ∀ z ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F
      (e (pt3 y0 z) * (Real.exp (-ρ * (pt3 y0 z 2 + L / 2) / s ^ 2) *
          (roughNormCut L r₀ (pt3 y0 z) * T (pt3 y0 z))) -
        (A1 (pt3 y0 z) * gradVec e (pt3 y0 z) 2 + A2 (pt3 y0 z) * e (pt3 y0 z))) z := by
    intro z _
    have hE_arg : HasDerivAt (fun t : ℝ => -ρ * (t + L / 2) / s ^ 2) (-ρ / s ^ 2) z :=
      (((((hasDerivAt_id z).add_const (L / 2)).const_mul (-ρ)).div_const (s ^ 2))).congr_deriv
        (by ring)
    have hE' := hE_arg.exp
    have hv' : HasDerivAt (fun t : ℝ => 2 * (t + L / 2) / r₀ - 1) (2 / r₀) z :=
      (((((hasDerivAt_id z).add_const (L / 2)).const_mul 2).div_const r₀).sub_const
        1).congr_deriv (by ring)
    have hη' := HasDerivAt.comp (h₂ := smoothstep7)
      (h := fun t : ℝ => 2 * (t + L / 2) / r₀ - 1) z
      (hasDerivAt_smoothstep7 (2 * (z + L / 2) / r₀ - 1)) hv'
    have he' : HasDerivAt (fun t : ℝ => e (pt3 y0 t)) (gradVec e (pt3 y0 z) 2) z := by
      have hl : HasDerivAt (fun t : ℝ => pt3 y0 t) (b3 2) z := by
        have heq : (fun t : ℝ => pt3 y0 t) = fun t => (y0 0 • b3 0 + y0 1 • b3 1) + t • b3 2 := rfl
        rw [heq]
        simpa using ((hasDerivAt_id z).smul_const (b3 2)).const_add (y0 0 • b3 0 + y0 1 • b3 1)
      have hfd := (he.differentiable (by norm_num) (pt3 y0 z)).hasFDerivAt.comp_hasDerivAt z hl
      have hb3 : b3 2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext i; simp [b3, EuclideanSpace.basisFun_apply]
      exact hfd.congr_deriv (by unfold gradVec; rw [← hb3])
    have hprod := (((hE'.const_mul (-(s ^ 2 / ρ) * T (pt3 y0 0))).fun_mul hη').fun_mul he')
    refine hprod.congr_deriv ?_
    have h2 : pt3 y0 z 2 = z := by simp [pt3, b3, EuclideanSpace.basisFun_apply]
    simp only [Function.comp_apply]
    rw [hT_indep y0 z]
    dsimp only [A1, A2]; unfold roughNormCut
    rw [h2, hT_indep y0 z]
    field_simp [hs.ne', hρ.ne', hr₀.ne']; ring
  have hpt_c : Continuous (fun z : ℝ => pt3 y0 z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdiff_c : Continuous (fun z : ℝ =>
      e (pt3 y0 z) * (Real.exp (-ρ * (pt3 y0 z 2 + L / 2) / s ^ 2) *
          (roughNormCut L r₀ (pt3 y0 z) * T (pt3 y0 z))) -
        (A1 (pt3 y0 z) * gradVec e (pt3 y0 z) 2 + A2 (pt3 y0 z) * e (pt3 y0 z))) :=
    (hpart1_c.comp hpt_c).sub (hA12_c.comp hpt_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hdiff_c.intervalIntegrable _ _)
  have hF0 : F (L / 2) - F (-L / 2) = 0 := by
    dsimp only [F]; rw [he_end.1, he_end.2]; ring
  have hi_p1 : IntervalIntegrable (fun z : ℝ =>
      e (pt3 y0 z) * (Real.exp (-ρ * (pt3 y0 z 2 + L / 2) / s ^ 2) *
        (roughNormCut L r₀ (pt3 y0 z) * T (pt3 y0 z)))) volume (-L / 2) (L / 2) :=
    (hpart1_c.comp hpt_c).intervalIntegrable _ _
  have hi_a12 : IntervalIntegrable (fun z : ℝ =>
      A1 (pt3 y0 z) * gradVec e (pt3 y0 z) 2 + A2 (pt3 y0 z) * e (pt3 y0 z))
      volume (-L / 2) (L / 2) :=
    (hA12_c.comp hpt_c).intervalIntegrable _ _
  rw [hF0, intervalIntegral.integral_sub hi_p1 hi_a12] at hftc
  exact sub_eq_zero.mp hftc

private lemma roughWkb_const_T_bd {s C_max signA : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hC_pos : 0 < C_max) {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_abs : ∀ i j : Fin 3, |M₀ i j| ≤ C_max)
    (x₀ ξ : R2) {trigA trigB : ℝ → ℝ} (hsignA_abs : |signA| ≤ 1)
    (hA_le : ∀ t, |trigA t| ≤ 1) (hB_le : ∀ t, |trigB t| ≤ 1) (x : R3) :
    let φ0 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 0) / s)
    let φ1 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 1) / s)
    let dφ0 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 0) / s)
    let dφ1 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 1) / s)
    let ddφ0 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 0) / s)
    let ddφ1 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 1) / s)
    let θf : R3 → ℝ := fun y => (ξ 0 * (y 0 - x₀ 0) + ξ 1 * (y 1 - x₀ 1)) / s ^ 2
    |(M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
        M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))) * trigA (θf x) +
      (2 * signA / s ^ 2) *
        ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
          (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)| ≤
      if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then C_max * (150 + 60 * ‖ξ‖) / s ^ 3 else 0 := by
  intro φ0 φ1 dφ0 dφ1 ddφ0 ddφ1 θf
  by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
  · rw [ite_eq_left hsupp]
    have hφ0 := abs_polyMollifier1D_le ((x 0 - x₀ 0) / s)
    have hφ1 := abs_polyMollifier1D_le ((x 1 - x₀ 1) / s)
    have hdφ0_b : |dφ0 (x 0)| ≤ (105 / 16) / s := by
      dsimp only [dφ0]; rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_polyMollifier1D_d1_le _) hs.le
    have hdφ1_b : |dφ1 (x 1)| ≤ (105 / 16) / s := by
      dsimp only [dφ1]; rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_polyMollifier1D_d1_le _) hs.le
    have hddφ0_b : |ddφ0 (x 0)| ≤ (105 / 4) / s ^ 2 := by
      dsimp only [ddφ0]; rw [abs_mul, abs_pow, abs_inv, abs_of_pos hs, inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_polyMollifier1D_d2_le _) (sq_nonneg s)
    have hddφ1_b : |ddφ1 (x 1)| ≤ (105 / 4) / s ^ 2 := by
      dsimp only [ddφ1]; rw [abs_mul, abs_pow, abs_inv, abs_of_pos hs, inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_polyMollifier1D_d2_le _) (sq_nonneg s)
    have hξ0 : |ξ 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    have hξ1 : |ξ 1| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 1
    have hs2_3 : (1 : ℝ) / s ^ 2 ≤ 1 / s ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hs 3) (by nlinarith [sq_nonneg s])
    have ht1 : |(M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
        M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))) * trigA (θf x)| ≤ 150 * C_max / s ^ 3 := by
      rw [abs_mul]
      have ha : |M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1))| ≤ C_max * ((105 / 4) / s ^ 2 * (35 / 32)) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hM_abs 0 0) (mul_le_mul hddφ0_b hφ1 (abs_nonneg _) (by positivity))
          (by positivity) hC_pos.le
      have hb : |2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1))| ≤
          2 * C_max * ((105 / 16) / s * ((105 / 16) / s)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM_abs 0 1) (by norm_num))
          (mul_le_mul hdφ0_b hdφ1_b (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      have hc : |M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))| ≤ C_max * ((35 / 32) * ((105 / 4) / s ^ 2)) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hM_abs 1 1) (mul_le_mul hφ0 hddφ1_b (abs_nonneg _) (by positivity))
          (by positivity) hC_pos.le
      have hsum_le : |M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
          M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))| ≤ 150 * C_max / s ^ 2 := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        have hnum : C_max * ((105 / 4) / s ^ 2 * (35 / 32)) +
            2 * C_max * ((105 / 16) / s * ((105 / 16) / s)) +
            C_max * ((35 / 32) * ((105 / 4) / s ^ 2)) =
            (18375 / 128 : ℝ) * (C_max / s ^ 2) := by field_simp [hs.ne']; ring
        have hlt : (18375 / 128 : ℝ) * (C_max / s ^ 2) ≤ 150 * (C_max / s ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith [ha, hb, hc, hnum, hlt,
          show 150 * (C_max / s ^ 2) = 150 * C_max / s ^ 2 by ring]
      calc _ ≤ (150 * C_max / s ^ 2) * 1 :=
            mul_le_mul hsum_le (hA_le _) (abs_nonneg _) (by positivity)
        _ = 150 * C_max * (1 / s ^ 2) := by ring
        _ ≤ 150 * C_max * (1 / s ^ 3) := mul_le_mul_of_nonneg_left hs2_3 (by positivity)
        _ = 150 * C_max / s ^ 3 := by ring
    have ht2 : |(2 * signA / s ^ 2) *
        ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
          (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)| ≤
        60 * C_max * ‖ξ‖ / s ^ 3 := by
      rw [abs_mul, abs_mul]
      have hc2 : |2 * signA / s ^ 2| ≤ 2 / s ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (sq_pos_of_pos hs)]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
      have hlin1 : |M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1| ≤ 2 * C_max * ‖ξ‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hM_abs 0 0) hξ0 (abs_nonneg _) hC_pos.le
        have h2 := mul_le_mul (hM_abs 0 1) hξ1 (abs_nonneg _) hC_pos.le
        linarith
      have hlin2 : |M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1| ≤ 2 * C_max * ‖ξ‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hM_abs 0 1) hξ0 (abs_nonneg _) hC_pos.le
        have h2 := mul_le_mul (hM_abs 1 1) hξ1 (abs_nonneg _) hC_pos.le
        linarith
      have hp1 : |dφ0 (x 0) * φ1 (x 1)| ≤ (105 / 16) / s * (35 / 32) := by
        rw [abs_mul]; exact mul_le_mul hdφ0_b hφ1 (abs_nonneg _) (by positivity)
      have hp2 : |φ0 (x 0) * dφ1 (x 1)| ≤ (35 / 32) * ((105 / 16) / s) := by
        rw [abs_mul]; exact mul_le_mul hφ0 hdφ1_b (abs_nonneg _) (by positivity)
      have hmid : |(M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
          (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))| ≤
          (2 * C_max * ‖ξ‖) * (2 * ((105 / 16) * (35 / 32) / s)) := by
        have h1 : |(M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1))| ≤
            (2 * C_max * ‖ξ‖) * ((105 / 16) / s * (35 / 32)) := by
          rw [abs_mul]; exact mul_le_mul hlin1 hp1 (abs_nonneg _) (by positivity)
        have h2 : |(M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))| ≤
            (2 * C_max * ‖ξ‖) * ((35 / 32) * ((105 / 16) / s)) := by
          rw [abs_mul]; exact mul_le_mul hlin2 hp2 (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans ?_
        linarith [show (2 * C_max * ‖ξ‖) * ((105 / 16) / s * (35 / 32)) +
          (2 * C_max * ‖ξ‖) * ((35 / 32) * ((105 / 16) / s)) =
          (2 * C_max * ‖ξ‖) * (2 * ((105 / 16) * (35 / 32) / s)) by ring]
      calc _ ≤ (2 / s ^ 2) * ((2 * C_max * ‖ξ‖) * (2 * ((105 / 16) * (35 / 32) / s))) * 1 :=
            mul_le_mul (mul_le_mul hc2 hmid (abs_nonneg _) (by positivity))
              (hB_le _) (abs_nonneg _) (by positivity)
        _ = (3675 / 64 : ℝ) * (C_max * ‖ξ‖ / s ^ 3) := by field_simp [hs.ne']; ring
        _ ≤ 60 * (C_max * ‖ξ‖ / s ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 60 * C_max * ‖ξ‖ / s ^ 3 := by ring
    exact (abs_add_le _ _).trans (by
      linarith [ht1, ht2, show C_max * (150 + 60 * ‖ξ‖) / s ^ 3 =
        150 * C_max / s ^ 3 + 60 * C_max * ‖ξ‖ / s ^ 3 by ring])
  · rw [ite_eq_right hsupp]
    have hz : (M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
          M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))) * trigA (θf x) +
        (2 * signA / s ^ 2) *
          ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
            (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x) = 0 := by
      by_cases h0 : |x 0 - x₀ 0| ≤ s
      · have h1 : s < |x 1 - x₀ 1| := not_le.mp fun h => hsupp ⟨h0, h⟩
        have hge : 1 ≤ |(x 1 - x₀ 1) / s| := by
          rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h1.le
        have hp : φ1 (x 1) = 0 := by
          dsimp only [φ1]; unfold polyMollifier1D
          rw [ite_eq_right (by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h1)]
        have hd : dφ1 (x 1) = 0 := by
          dsimp only [dφ1]; rw [polyMollifier1D_d1_eq_zero_of_ge hge, mul_zero]
        have hdd : ddφ1 (x 1) = 0 := by
          dsimp only [ddφ1]; rw [polyMollifier1D_d2_eq_zero_of_ge hge, mul_zero]
        simp [hp, hd, hdd]
      · have h0' : s < |x 0 - x₀ 0| := not_le.mp h0
        have hge : 1 ≤ |(x 0 - x₀ 0) / s| := by
          rw [abs_div, abs_of_pos hs, one_le_div hs]; exact h0'.le
        have hp : φ0 (x 0) = 0 := by
          dsimp only [φ0]; unfold polyMollifier1D
          rw [ite_eq_right (by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h0')]
        have hd : dφ0 (x 0) = 0 := by
          dsimp only [dφ0]; rw [polyMollifier1D_d1_eq_zero_of_ge hge, mul_zero]
        have hdd : ddφ0 (x 0) = 0 := by
          dsimp only [ddφ0]; rw [polyMollifier1D_d2_eq_zero_of_ge hge, mul_zero]
        simp [hp, hd, hdd]
    rw [hz, abs_zero]

private lemma roughWkb_box_L2_const {L s B : ℝ} {x₀ : R2}
    (hL : 0 < L) (hs : 0 < s) (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    {f : R3 → ℝ} (hf : Continuous f) (hB : 0 ≤ B)
    (hfb : ∀ x ∈ boxSetND b3 L, |f x| ≤ if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then B else 0) :
    Real.sqrt (∫ x in boxSetND b3 L, (f x) ^ 2) ≤ 2 * s * Real.sqrt L * B := by
  have hsq_le : ∫ x in boxSetND b3 L, (f x) ^ 2 ≤ 4 * s ^ 2 * L * B ^ 2 := by
    have hf2_c : Continuous (fun x => (f x) ^ 2) := hf.pow 2
    have hres := integral_box_le_of_supp_z hL hs hx0 hx1 hf2_c
      (Φ := fun _ : ℝ => B ^ 2) continuous_const
      (fun _ _ _ => sq_nonneg B) (fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h := hfb x hx
        by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
        · rw [ite_eq_left hsupp] at h ⊢
          exact sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
        · rw [ite_eq_right hsupp] at h ⊢
          have hf0 : f x = 0 := abs_nonpos_iff.mp h
          rw [hf0, zero_pow two_ne_zero])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hres
    have heq_int : ∫ x in boxSetND b3 L, |(f x) ^ 2| = ∫ x in boxSetND b3 L, (f x) ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => abs_of_nonneg (sq_nonneg _)
    rw [heq_int] at hres
    linarith [show 4 * s ^ 2 * ((L / 2 - -L / 2) * B ^ 2) = 4 * s ^ 2 * L * B ^ 2 by ring]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∫ x in boxSetND b3 L, (f x) ^ 2 ≤ 4 * s ^ 2 * L * B ^ 2 := hsq_le
    _ = (2 * s * Real.sqrt L * B) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le]; ring

private lemma roughWkb_const_A3_pt {L r₀ s C_max ρ m22 : ℝ}
    (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1) (hC_pos : 0 < C_max) (hρ : 0 < ρ)
    (hm22 : |m22| ≤ C_max) (x₀ ξ : R2) {trigA : ℝ → ℝ} (hA_le : ∀ t, |trigA t| ≤ 1) (x : R3) :
    let v := 2 * (x 2 + L / 2) / r₀ - 1
    let N := (4 / r₀ ^ 2) * smoothstep7_d2 v - (4 * ρ / (r₀ * s ^ 2)) * smoothstep7_d1 v
    let θ := (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2
    |Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) * (N * m22 * roughTanBump x₀ s x * trigA θ)| ≤
      if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
        96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3)
      else 0 := by
  intro v N θ
  by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
  · rw [ite_eq_left hsupp]
    by_cases hzone : x 2 + L / 2 ≤ r₀ / 2
    · have hv : v ≤ 0 := by dsimp only [v]; rw [sub_nonpos, div_le_one hr₀]; linarith
      have hd1 : smoothstep7_d1 v = 0 := by
        unfold smoothstep7_d1; rw [ite_eq_right (fun h => not_le.mpr h.1 hv)]
      have hd2 : smoothstep7_d2 v = 0 := by
        unfold smoothstep7_d2; rw [ite_eq_right (fun h => not_le.mpr h.1 hv)]
      have hN0 : N = 0 := by dsimp only [N]; rw [hd1, hd2]; ring
      rw [hN0]; simp only [zero_mul, mul_zero, abs_zero]; positivity
    · push Not at hzone
      have hE_sm : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ≤ 48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3) := by
        have h1 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ≤ Real.exp (-(ρ * r₀ / (2 * s ^ 2))) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hzone.le (by positivity : (0 : ℝ) ≤ ρ / s ^ 2)
            linarith [show -ρ * (x 2 + L / 2) / s ^ 2 = -(ρ / s ^ 2 * (x 2 + L / 2)) by ring,
              show -(ρ * r₀ / (2 * s ^ 2)) = -(ρ / s ^ 2 * (r₀ / 2)) by ring])
        exact (h1.trans (exp_neg_le_six_div_cube (by positivity))).trans_eq
          (by field_simp [hρ.ne', hr₀.ne', hs.ne']; ring)
      have hN_bd : |N| ≤ (105 / r₀ ^ 2 + 9 * ρ / r₀) / s ^ 2 := by
        dsimp only [N]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / r₀ ^ 2),
          abs_of_pos (by positivity : 0 < 4 * ρ / (r₀ * s ^ 2))]
        have h1 : (4 / r₀ ^ 2) * |smoothstep7_d2 v| ≤ (105 / r₀ ^ 2) / s ^ 2 := by
          have ha : (4 / r₀ ^ 2) * |smoothstep7_d2 v| ≤ (4 / r₀ ^ 2) * (105 / 4) :=
            mul_le_mul_of_nonneg_left (abs_smoothstep7_d2_le _) (by positivity)
          have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
          calc _ ≤ (4 / r₀ ^ 2) * (105 / 4) := ha
            _ = 105 / r₀ ^ 2 := by ring
            _ ≤ (105 / r₀ ^ 2) / s ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hs)]
                nlinarith [show (0 : ℝ) ≤ 105 / r₀ ^ 2 by positivity]
        have h2 : (4 * ρ / (r₀ * s ^ 2)) * |smoothstep7_d1 v| ≤ (9 * ρ / r₀) / s ^ 2 := by
          calc _ ≤ (4 * ρ / (r₀ * s ^ 2)) * (35 / 16) :=
                mul_le_mul_of_nonneg_left (abs_smoothstep7_d1_le _) (by positivity)
            _ = (35 / 4 : ℝ) * (ρ / (r₀ * s ^ 2)) := by ring
            _ ≤ 9 * (ρ / (r₀ * s ^ 2)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (9 * ρ / r₀) / s ^ 2 := by ring
        linarith [show (105 / r₀ ^ 2 + 9 * ρ / r₀) / s ^ 2 =
          (105 / r₀ ^ 2) / s ^ 2 + (9 * ρ / r₀) / s ^ 2 by ring]
      have htb : |roughTanBump x₀ s x| ≤ 2 := by
        unfold roughTanBump; rw [abs_mul]
        calc _ ≤ (35 / 32 : ℝ) * (35 / 32) :=
              mul_le_mul (abs_polyMollifier1D_le _) (abs_polyMollifier1D_le _)
                (abs_nonneg _) (by norm_num)
          _ ≤ 2 := by norm_num
      have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
            (|N| * |m22| * |roughTanBump x₀ s x| * |trigA θ|)
          ≤ (48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3)) *
            (((105 / r₀ ^ 2 + 9 * ρ / r₀) / s ^ 2) * C_max * 2 * 1) := by
              have htr := hA_le θ
              gcongr
        _ = (96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3)) * s ^ 4 := by
            field_simp [hs.ne', hρ.ne', hr₀.ne']; ring
        _ ≤ (96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3)) * 1 :=
            mul_le_mul_of_nonneg_left hs4 (by positivity)
        _ = _ := by ring
  · rw [ite_eq_right hsupp]
    have htb0 : roughTanBump x₀ s x = 0 := by
      unfold roughTanBump
      by_cases h0 : |x 0 - x₀ 0| ≤ s
      · have h1 : s < |x 1 - x₀ 1| := not_le.mp fun h => hsupp ⟨h0, h⟩
        have hp : polyMollifier1D ((x 1 - x₀ 1) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h1)]
        simp [hp]
      · have h0' : s < |x 0 - x₀ 0| := not_le.mp h0
        have hp : polyMollifier1D ((x 0 - x₀ 0) / s) = 0 := by
          unfold polyMollifier1D; rw [ite_eq_right (by
            rw [abs_div, abs_of_pos hs, div_le_one hs]; exact not_le.mpr h0')]
        simp [hp]
    simp [htb0]

private lemma roughWkb_const_A2_pt {L r₀ s ρ C_max K Tx : ℝ} {x₀ : R2} {x : R3}
    (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hCK : 0 ≤ C_max * K)
    (hT : |Tx| ≤ if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then C_max * K / s ^ 3 else 0) :
    |(s ^ 2 / ρ) * Tx * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
      ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1))| ≤
      if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then 240 * C_max * K / (ρ ^ 4 * r₀ ^ 4) else 0 := by
  by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
  · rw [ite_eq_left hsupp] at hT ⊢
    by_cases hzone : x 2 + L / 2 ≤ r₀ / 2
    · have hv : 2 * (x 2 + L / 2) / r₀ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hr₀]; linarith
      have hd0 : smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1) = 0 := by
        unfold smoothstep7_d1; rw [ite_eq_right (fun h => not_le.mpr h.1 hv)]
      rw [hd0]; simp only [mul_zero, abs_zero]
      have : 0 ≤ 240 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4) := by positivity
      linarith [show 240 * C_max * K / (ρ ^ 4 * r₀ ^ 4) =
        240 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4) by ring]
    · push Not at hzone
      have hE_sm : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ≤ 48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3) := by
        have h1 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ≤ Real.exp (-(ρ * r₀ / (2 * s ^ 2))) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hzone.le (by positivity : (0 : ℝ) ≤ ρ / s ^ 2)
            linarith [show -ρ * (x 2 + L / 2) / s ^ 2 = -(ρ / s ^ 2 * (x 2 + L / 2)) by ring,
              show -(ρ * r₀ / (2 * s ^ 2)) = -(ρ / s ^ 2 * (r₀ / 2)) by ring])
        exact (h1.trans (exp_neg_le_six_div_cube (by positivity))).trans_eq
          (by field_simp [hρ.ne', hr₀.ne', hs.ne']; ring)
      have hd1 := abs_smoothstep7_d1_le (2 * (x 2 + L / 2) / r₀ - 1)
      have hs5 : s ^ 5 ≤ 1 := pow_le_one₀ hs.le hs1
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2 / ρ),
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 / r₀)]
      calc (s ^ 2 / ρ) * |Tx| * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
            ((2 / r₀) * |smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1)|)
          ≤ (s ^ 2 / ρ) * (C_max * K / s ^ 3) *
            (48 * s ^ 6 / (ρ ^ 3 * r₀ ^ 3)) * ((2 / r₀) * (35 / 16)) := by gcongr
        _ = (210 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4)) * s ^ 5 := by
            field_simp [hs.ne', hρ.ne', hr₀.ne']; ring
        _ ≤ (240 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4)) * 1 :=
            mul_le_mul (by
              have : (210 : ℝ) ≤ 240 := by norm_num
              have heq1 : 210 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4) =
                  210 * (C_max * K / (ρ ^ 4 * r₀ ^ 4)) := by ring
              have heq2 : 240 * (C_max * K) / (ρ ^ 4 * r₀ ^ 4) =
                  240 * (C_max * K / (ρ ^ 4 * r₀ ^ 4)) := by ring
              rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right this (by positivity))
              hs5 (by positivity) (by positivity)
        _ = 240 * C_max * K / (ρ ^ 4 * r₀ ^ 4) := by ring
  · rw [ite_eq_right hsupp] at hT ⊢
    have hT0 : Tx = 0 := abs_nonpos_iff.mp hT
    simp [hT0]

private lemma roughWkb_const_green_split {L : ℝ} (hL : 0 < L)
    {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    {w e P1 P2 : R3 → ℝ} (hw : ContDiff ℝ 2 w) (he : ContDiff ℝ 2 e)
    (he_bdry : VanishesBoxBdryR L e) (hP1 : Continuous P1) (hP2 : Continuous P2)
    (hdiv : ∀ x : R3, divAnisoOpND b3 (anisoRealToC (fun _ => M₀)) (fun y => (w y : ℂ)) x =
      ((P1 x + P2 x : ℝ) : ℂ)) :
    anisoWeakBilin L (fun _ => M₀) w e =
      -(∫ x in boxSetND b3 L, e x * P1 x) - (∫ x in boxSetND b3 L, e x * P2 x) := by
  have hec : ContDiff ℝ 2 (fun y => (e y : ℂ)) := Complex.ofRealCLM.contDiff.comp he
  have hwc : ContDiff ℝ 2 (fun y => (w y : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hg := box_aniso_greens_first_identity_ND b3 hL
    (A := anisoRealToC (fun _ => M₀)) (fun _ _ => contDiff_const) hec hwc
  have hfl0 : boxAnisoOutwardFluxND b3 L (anisoRealToC (fun _ => M₀))
      (fun y => (e y : ℂ)) (fun y => (w y : ℂ)) = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) (g := fun _ => (0 : ℂ)) fun y hy => by
      obtain ⟨hp, hn⟩ := he_bdry i y hy; simp [hp, hn]]
    simp
  rw [hfl0] at hg
  have hdir_r : ∀ (f : R3 → ℝ), ContDiff ℝ 2 f → ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j (fun y => (f y : ℂ)) x = ((gradVec f x j : ℝ) : ℂ) := fun f hf j x => by
    unfold dirDeriv gradVec
    have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
      (hf.differentiable (by norm_num) x).hasFDerivAt
    have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    change fderiv ℝ (Complex.ofRealCLM ∘ f) x (b3 j) = _
    rw [hfd.fderiv, hb3]; rfl
  have hre := congrArg Complex.re hg
  simp only [Complex.zero_re] at hre
  have hcast : ∀ x : R3,
      ((e x : ℂ) * divAnisoOpND b3 (anisoRealToC (fun _ => M₀)) (fun y => (w y : ℂ)) x +
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (fun _ => M₀) x i j * dirDeriv b3 i (fun y => (e y : ℂ)) x *
            dirDeriv b3 j (fun y => (w y : ℂ)) x) =
      (((e x * P1 x + e x * P2 x +
        dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) : ℝ) : ℂ) := fun x => by
    rw [hdiv x]
    simp_rw [hdir_r e he, hdir_r w hw]
    have hsym_pt : ∑ i : Fin 3, ∑ j : Fin 3, M₀ i j * gradVec e x i * gradVec w x j =
        dotProduct (gradVec w x) (M₀.mulVec (gradVec e x)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym.eq, dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    push_cast; rw [← hsym_pt]
    simp only [anisoRealToC, Complex.ofReal_sum, Complex.ofReal_mul]; ring
  simp_rw [hcast] at hre
  have hq_c : Continuous (fun x => dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) := by
    have heq : (fun x => dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3, gradVec w x i * (M₀ i j * gradVec e x j) := by
      funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_gradVec_coord (hw.of_le (by norm_num)) i).mul
        (continuous_const.mul (continuous_gradVec_coord (he.of_le (by norm_num)) j))
  have hpart1_c : Continuous (fun x => e x * P1 x) := he.continuous.mul hP1
  have hpart2_c : Continuous (fun x => e x * P2 x) := he.continuous.mul hP2
  have hint_all : IntegrableOn (fun x : R3 =>
      (((e x * P1 x + e x * P2 x +
        dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) : ℝ) : ℂ))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (Complex.continuous_ofReal.comp ((hpart1_c.add hpart2_c).add hq_c))
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all]
    at hre
  have hre' : ∫ x in boxSetND b3 L,
      (e x * P1 x + e x * P2 x + dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) = 0 := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
  have hi1 : IntegrableOn (fun x => e x * P1 x) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hpart1_c))
  have hi2 : IntegrableOn (fun x => e x * P2 x) (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hpart2_c))
  have hiq : IntegrableOn (fun x => dotProduct (gradVec w x) (M₀.mulVec (gradVec e x)))
      (boxSetND b3 L) volume :=
    integrableOn_anisoWeakBilin (A := fun _ => M₀) (fun _ _ => continuous_const)
      (hw.of_le (by norm_num)) (he.of_le (by norm_num))
  have hsp1 : ∫ x in boxSetND b3 L,
      (e x * P1 x + e x * P2 x + dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) =
      (∫ x in boxSetND b3 L, (e x * P1 x + e x * P2 x)) +
      (∫ x in boxSetND b3 L, dotProduct (gradVec w x) (M₀.mulVec (gradVec e x))) :=
    integral_add (hi1.add hi2) hiq
  have hsp2 : ∫ x in boxSetND b3 L, (e x * P1 x + e x * P2 x) =
      (∫ x in boxSetND b3 L, e x * P1 x) + (∫ x in boxSetND b3 L, e x * P2 x) :=
    integral_add hi1 hi2
  unfold anisoWeakBilin anisoWeakEnergy; linarith

/-- **Explicit Closed-Form `H^{-1}` Constant-Coefficient Residual Bound (`|B_{M₀}(w, e)|`):**
for constant symmetric elliptic `M₀` in boundary normal gauge (`M₀ 0 2 = M₀ 1 2 = 0`), eikonal rate
`M₀ 2 2 * ρ² = Q₀`, and any `C²` test `e` vanishing on `∂Q_L`, the `O(s⁻⁴)` leading operator term
cancels identically and one normal integration by parts gives
`|anisoWeakBilin L (fun _ => M₀) w e| ≤ roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * ‖∇e‖_{L²}`! -/
theorem roughWkb_const_pde_Hinv_bound {L r₀ s c_min C_max ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hc_min : 0 < c_min) (hρ : 0 < ρ)
    {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (hM02 : M₀ 0 2 = 0) (hM12 : M₀ 1 2 = 0)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (heik : M₀ 2 2 * ρ ^ 2 =
      M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (he_bdry : VanishesBoxBdryR L e) :
    let gradE := Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2)
    |anisoWeakBilin L (fun _ => M₀) (roughWkbCos L r₀ x₀ ξ s ρ) e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * gradE ∧
    |anisoWeakBilin L (fun _ => M₀) (roughWkbSin L r₀ x₀ ξ s ρ) e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * gradE := by
  intro gradE
  have hC_pos : 0 < C_max := by
    have h1 := (hM_ell ![0, 0, 1]).1; have h2 := (hM_ell ![0, 0, 1]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hM_abs : ∀ i j : Fin 3, |M₀ i j| ≤ C_max :=
    matrix_entry_abs_le_of_elliptic hc_min hM_sym hM_ell
  have hpoin : Real.sqrt (∫ x in boxSetND b3 L, (e x) ^ 2) ≤ (L / Real.sqrt 12) * gradE := by
    have hp := box_poincare_ineq_ND b3 hL he he_bdry
    have hgrad_eq : (∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ e x (b3 j)) ^ 2) =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        Finset.sum_congr rfl fun j _ => ?_
      have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [b3, EuclideanSpace.basisFun_apply]
      simp [gradVec, hb3]
    rw [hgrad_eq] at hp
    have h12 : (4 * ((2 + 1 : ℕ) : ℝ)) = 12 := by norm_num
    rw [h12] at hp
    have hsq : Real.sqrt (∫ x in boxSetND b3 L, (e x) ^ 2) ≤
        Real.sqrt ((L ^ 2 / 12) * ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) :=
      Real.sqrt_le_sqrt hp
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le] at hsq
    exact hsq
  have hdz_le : Real.sqrt (∫ x in boxSetND b3 L, (gradVec e x 2) ^ 2) ≤ gradE := by
    have hsum_c : Continuous (fun x : R3 => ∑ i : Fin 3, (gradVec e x i) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ =>
        (continuous_gradVec_coord (he.of_le (by norm_num)) i).pow 2
    have hd2_c : Continuous (fun x : R3 => (gradVec e x 2) ^ 2) :=
      (continuous_gradVec_coord (he.of_le (by norm_num)) 2).pow 2
    refine Real.sqrt_le_sqrt (setIntegral_mono_on
      (Complex.reCLM.integrable_comp (integrableOn_boxSetND_of_continuous b3 L
        (Complex.continuous_ofReal.comp hd2_c)))
      (Complex.reCLM.integrable_comp (integrableOn_boxSetND_of_continuous b3 L
        (Complex.continuous_ofReal.comp hsum_c)))
      (measurableSet_boxSetND b3 L) fun x _ => ?_)
    exact Finset.single_le_sum (fun i _ => sq_nonneg (gradVec e x i)) (Finset.mem_univ 2)
  have hmain : ∀ (trigA trigB : ℝ → ℝ) (signA signB : ℝ),
      (∀ t, HasDerivAt trigA (signA * trigB t) t) →
      (∀ t, HasDerivAt trigB (signB * trigA t) t) →
      signA * signB = -1 → |signA| ≤ 1 →
      (∀ t, |trigA t| ≤ 1) → (∀ t, |trigB t| ≤ 1) →
      ContDiff ℝ 2 (fun x : R3 => roughWkbEnv L r₀ x₀ s ρ x *
        trigA ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)) →
      |anisoWeakBilin L (fun _ => M₀) (fun x : R3 => roughWkbEnv L r₀ x₀ s ρ x *
          trigA ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)) e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * gradE := by
    intro trigA trigB signA signB hdA hdB hsign hsignA_abs hA_le hB_le hw_c2
    let w : R3 → ℝ := fun x => roughWkbEnv L r₀ x₀ s ρ x *
      trigA ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)
    have htrigA_c : Continuous trigA :=
      continuous_iff_continuousAt.mpr fun t => (hdA t).continuousAt
    have htrigB_c : Continuous trigB :=
      continuous_iff_continuousAt.mpr fun t => (hdB t).continuousAt
    let φ0 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 0) / s)
    let φ1 : ℝ → ℝ := fun t => polyMollifier1D ((t - x₀ 1) / s)
    let dφ0 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 0) / s)
    let dφ1 : ℝ → ℝ := fun t => s⁻¹ * polyMollifier1D_d1 ((t - x₀ 1) / s)
    let ddφ0 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 0) / s)
    let ddφ1 : ℝ → ℝ := fun t => s⁻¹ ^ 2 * polyMollifier1D_d2 ((t - x₀ 1) / s)
    let θf : R3 → ℝ := fun x => (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2
    let T : R3 → ℝ := fun x =>
      (M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
        M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))) * trigA (θf x) +
      (2 * signA / s ^ 2) *
        ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
          (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)
    let N : ℝ → ℝ := fun z =>
      let v := 2 * (z + L / 2) / r₀ - 1
      (4 / r₀ ^ 2) * smoothstep7_d2 v - (4 * ρ / (r₀ * s ^ 2)) * smoothstep7_d1 v
    have hdiv_eq : ∀ x : R3,
        divAnisoOpND b3 (anisoRealToC (fun _ => M₀)) (fun y => (w y : ℂ)) x =
          ((Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
            (roughNormCut L r₀ x * T x +
              N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x)) : ℝ) : ℂ) :=
      fun x => roughWkb_const_div_eq hs hM_sym hM02 hM12 heik hdA hdB hsign hw_c2 x
    have hθ_c : Continuous θf := by
      dsimp only [θf]
      have p0 := (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous
      have p1 := (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous
      fun_prop
    have hcont_T : Continuous T := by
      have hd1_c : Continuous polyMollifier1D_d1 := by
        have h := contDiff_polyMollifier1D.continuous_deriv (by norm_num)
        rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
          funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h
      have hd2_c : Continuous polyMollifier1D_d2 := by
        have h1 : ContDiff ℝ 1 polyMollifier1D_d1 := by
          have h := ((contDiff_succ_iff_deriv (n := 1)).mp
            (show ContDiff ℝ (1 + 1) polyMollifier1D from contDiff_polyMollifier1D)).2.2
          rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
            funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h
        have h2 := h1.continuous_deriv le_rfl
        rwa [show deriv polyMollifier1D_d1 = polyMollifier1D_d2 from
          funext fun t => (hasDerivAt_polyMollifier1D_d1 t).deriv] at h2
      have harg0 : Continuous (fun x : R3 => (x 0 - x₀ 0) / s) :=
        (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous.sub continuous_const).div_const
          s)
      have harg1 : Continuous (fun x : R3 => (x 1 - x₀ 1) / s) :=
        (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.sub continuous_const).div_const
          s)
      have hφ0_c : Continuous (fun x : R3 => φ0 (x 0)) :=
        contDiff_polyMollifier1D.continuous.comp harg0
      have hφ1_c : Continuous (fun x : R3 => φ1 (x 1)) :=
        contDiff_polyMollifier1D.continuous.comp harg1
      have hdφ0_c : Continuous (fun x : R3 => dφ0 (x 0)) :=
        continuous_const.mul (hd1_c.comp harg0)
      have hdφ1_c : Continuous (fun x : R3 => dφ1 (x 1)) :=
        continuous_const.mul (hd1_c.comp harg1)
      have hddφ0_c : Continuous (fun x : R3 => ddφ0 (x 0)) :=
        continuous_const.mul (hd2_c.comp harg0)
      have hddφ1_c : Continuous (fun x : R3 => ddφ1 (x 1)) :=
        continuous_const.mul (hd2_c.comp harg1)
      have hA_c := htrigA_c.comp hθ_c
      have hB_c := htrigB_c.comp hθ_c
      dsimp only [T]
      have ht1_c : Continuous (fun x : R3 =>
          (M₀ 0 0 * (ddφ0 (x 0) * φ1 (x 1)) + 2 * M₀ 0 1 * (dφ0 (x 0) * dφ1 (x 1)) +
            M₀ 1 1 * (φ0 (x 0) * ddφ1 (x 1))) * trigA (θf x)) :=
        (((continuous_const.mul (hddφ0_c.mul hφ1_c)).add
          (continuous_const.mul (hdφ0_c.mul hdφ1_c))).add
          (continuous_const.mul (hφ0_c.mul hddφ1_c))).mul hA_c
      have ht2_c : Continuous (fun x : R3 =>
          (2 * signA / s ^ 2) *
            ((M₀ 0 0 * ξ 0 + M₀ 0 1 * ξ 1) * (dφ0 (x 0) * φ1 (x 1)) +
              (M₀ 0 1 * ξ 0 + M₀ 1 1 * ξ 1) * (φ0 (x 0) * dφ1 (x 1))) * trigB (θf x)) :=
        (continuous_const.mul ((continuous_const.mul (hdφ0_c.mul hφ1_c)).add
          (continuous_const.mul (hφ0_c.mul hdφ1_c)))).mul hB_c
      exact ht1_c.add ht2_c
    have hd1_ss_c : Continuous smoothstep7_d1 :=
      continuous_iff_continuousAt.mpr fun v => (hasDerivAt_smoothstep7_d1 v).continuousAt
    have hcont_N : Continuous N := by
      have hd2_c : Continuous smoothstep7_d2 :=
        continuous_iff_continuousAt.mpr fun v => (hasDerivAt_smoothstep7_d2 v).continuousAt
      have hv_c : Continuous (fun z : ℝ => 2 * (z + L / 2) / r₀ - 1) := by fun_prop
      dsimp only [N]
      exact (continuous_const.mul (hd2_c.comp hv_c)).sub (continuous_const.mul (hd1_ss_c.comp hv_c))
    have hE_c : Continuous (fun x : R3 => Real.exp (-ρ * (x 2 + L / 2) / s ^ 2)) :=
      Real.continuous_exp.comp ((continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)).div_const
        (s ^ 2))
    have hP1_c : Continuous (fun x : R3 =>
        Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) * (roughNormCut L r₀ x * T x)) :=
      hE_c.mul ((contDiff_roughNormCut L r₀).continuous.mul hcont_T)
    have hP2_c : Continuous (fun x : R3 =>
        Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
          (N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x))) :=
      hE_c.mul ((((hcont_N.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous).mul
        continuous_const).mul (contDiff_roughTanBump x₀ s).continuous).mul (htrigA_c.comp hθ_c))
    have hgreen_r : anisoWeakBilin L (fun _ => M₀) w e =
        -(∫ x in boxSetND b3 L, e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
            (roughNormCut L r₀ x * T x))) -
        (∫ x in boxSetND b3 L, e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
            (N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x)))) :=
      roughWkb_const_green_split hL hM_sym hw_c2 he he_bdry hP1_c hP2_c fun x => by
        rw [hdiv_eq x]; congr 1; ring
    let A1 : R3 → ℝ := fun x =>
      (s ^ 2 / ρ) * T x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) * roughNormCut L r₀ x
    let A2 : R3 → ℝ := fun x =>
      (s ^ 2 / ρ) * T x * Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        ((2 / r₀) * smoothstep7_d1 (2 * (x 2 + L / 2) / r₀ - 1))
    let A3 : R3 → ℝ := fun x =>
      Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
        (N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x))
    have hA1_c : Continuous A1 :=
      ((continuous_const.mul hcont_T).mul hE_c).mul (contDiff_roughNormCut L r₀).continuous
    have hA2_c : Continuous A2 := by
      dsimp only [A2]
      have hv_c : Continuous (fun x : R3 => 2 * (x 2 + L / 2) / r₀ - 1) :=
        ((continuous_const.mul
          ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add
            continuous_const)).div_const r₀).sub continuous_const
      exact ((continuous_const.mul hcont_T).mul hE_c).mul
        (continuous_const.mul (hd1_ss_c.comp hv_c))
    have hA3_c : Continuous A3 := hP2_c
    have hT_indep : ∀ (y0 : R2) (z : ℝ), T (pt3 y0 z) = T (pt3 y0 0) := fun y0 z => by
      dsimp only [T, θf, φ0, φ1, dφ0, dφ1, ddφ0, ddφ1]
      have h0 : pt3 y0 z 0 = pt3 y0 0 0 := by simp [pt3, b3, EuclideanSpace.basisFun_apply]
      have h1 : pt3 y0 z 1 = pt3 y0 0 1 := by simp [pt3, b3, EuclideanSpace.basisFun_apply]
      rw [h0, h1]
    have hibp : ∫ x in boxSetND b3 L, e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
          (roughNormCut L r₀ x * T x)) =
        (∫ x in boxSetND b3 L, A1 x * gradVec e x 2) + (∫ x in boxSetND b3 L, A2 x * e x) :=
      roughWkb_box_ibp_z hL hr₀ hs hρ he he_bdry hcont_T hT_indep
    have hT_bd : ∀ x : R3, |T x| ≤
        if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then C_max * (150 + 60 * ‖ξ‖) / s ^ 3 else 0 :=
      fun x => roughWkb_const_T_bd hs hs1 hC_pos hM_abs x₀ ξ hsignA_abs hA_le hB_le x
    -- Bound each of the 3 Cauchy-Schwarz integrals!
    have hterm1 : |∫ x in boxSetND b3 L, A1 x * gradVec e x 2| ≤
        (Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ‖ξ‖) * s * gradE := by
      have hA1_L2 : Real.sqrt (∫ x in boxSetND b3 L, (A1 x) ^ 2) ≤
          (Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ‖ξ‖) * s := by
        have hsq_bd : ∫ x in boxSetND b3 L, (A1 x) ^ 2 ≤
            ((Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ‖ξ‖) * s) ^ 2 := by
          have hpt : ∀ x ∈ boxSetND b3 L, |(A1 x) ^ 2| ≤
              if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
                ((s ^ 2 / ρ) * (C_max * (150 + 60 * ‖ξ‖) / s ^ 3)) ^ 2 *
                  Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2))
              else 0 := fun x _ => by
            rw [abs_of_nonneg (sq_nonneg _)]
            have hT := hT_bd x
            have hss := smoothstep7_bounds (2 * (x 2 + L / 2) / r₀ - 1)
            have hexp2 : Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) ^ 2 =
                Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            by_cases hsupp : |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s
            · rw [ite_eq_left hsupp] at hT ⊢
              dsimp only [A1]; unfold roughNormCut
              rw [mul_pow, mul_pow, mul_pow, hexp2]
              have hT2 : (T x) ^ 2 ≤ (C_max * (150 + 60 * ‖ξ‖) / s ^ 3) ^ 2 :=
                sq_le_sq' (by linarith [(abs_le.mp hT).1]) (abs_le.mp hT).2
              have hss2 : smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2 ≤ 1 := by
                nlinarith only [hss.1, hss.2]
              calc (s ^ 2 / ρ) ^ 2 * (T x) ^ 2 * Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) *
                    smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1) ^ 2
                  ≤ (s ^ 2 / ρ) ^ 2 * (C_max * (150 + 60 * ‖ξ‖) / s ^ 3) ^ 2 *
                    Real.exp (-(2 * ρ / s ^ 2) * (x 2 + L / 2)) * 1 := by gcongr
                _ = _ := by ring
            · rw [ite_eq_right hsupp] at hT ⊢
              have hT0 : T x = 0 := abs_nonpos_iff.mp hT
              simp [A1, hT0]
          have hA1_sq_c : Continuous (fun x => (A1 x) ^ 2) := hA1_c.pow 2
          have hres := integral_box_le_of_supp_exp hL hs (by positivity) (by positivity) hx0 hx1
            hA1_sq_c hpt
          have hnn : 0 ≤ ∫ x in boxSetND b3 L, (A1 x) ^ 2 :=
            setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
          rw [abs_of_nonneg hnn] at hres
          refine hres.trans_eq ?_
          conv_rhs => rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
          field_simp [hs.ne', hρ.ne']; ring
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_bd⟩
      calc |∫ x in boxSetND b3 L, A1 x * gradVec e x 2|
          ≤ Real.sqrt (∫ x in boxSetND b3 L, (A1 x) ^ 2) *
              Real.sqrt (∫ x in boxSetND b3 L, (gradVec e x 2) ^ 2) :=
            box_L2_cs hA1_c (continuous_gradVec_coord (he.of_le (by norm_num)) 2)
        _ ≤ ((Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ‖ξ‖) * s) * gradE :=
            mul_le_mul hA1_L2 hdz_le (Real.sqrt_nonneg _) (by positivity)
    have hterm2 : |∫ x in boxSetND b3 L, A2 x * e x| ≤
        (L / Real.sqrt 12) * (2 * Real.sqrt L) *
          (240 * C_max * (150 + 60 * ‖ξ‖) / (ρ ^ 4 * r₀ ^ 4)) * s * gradE := by
      have hA2_pt : ∀ x ∈ boxSetND b3 L, |A2 x| ≤
          if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
            240 * C_max * (150 + 60 * ‖ξ‖) / (ρ ^ 4 * r₀ ^ 4)
          else 0 := fun x _ =>
        roughWkb_const_A2_pt hr₀ hs hs1 hρ (by positivity) (hT_bd x)
      have hA2_L2 := roughWkb_box_L2_const hL hs hx0 hx1 hA2_c (by positivity) hA2_pt
      calc |∫ x in boxSetND b3 L, A2 x * e x|
          ≤ Real.sqrt (∫ x in boxSetND b3 L, (A2 x) ^ 2) *
              Real.sqrt (∫ x in boxSetND b3 L, (e x) ^ 2) := box_L2_cs hA2_c he.continuous
        _ ≤ (2 * s * Real.sqrt L * (240 * C_max * (150 + 60 * ‖ξ‖) / (ρ ^ 4 * r₀ ^ 4))) *
              ((L / Real.sqrt 12) * gradE) :=
            mul_le_mul hA2_L2 hpoin (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hterm3 : |∫ x in boxSetND b3 L, A3 x * e x| ≤
        (L / Real.sqrt 12) * (2 * Real.sqrt L) *
          (96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3)) * s * gradE := by
      have hA3_pt : ∀ x ∈ boxSetND b3 L, |A3 x| ≤
          if |x 0 - x₀ 0| ≤ s ∧ |x 1 - x₀ 1| ≤ s then
            96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3)
          else 0 :=
        fun x _ => roughWkb_const_A3_pt hr₀ hs hs1 hC_pos hρ (hM_abs 2 2) x₀ ξ hA_le x
      have hA3_L2 := roughWkb_box_L2_const hL hs hx0 hx1 hA3_c (by positivity) hA3_pt
      calc |∫ x in boxSetND b3 L, A3 x * e x|
          ≤ Real.sqrt (∫ x in boxSetND b3 L, (A3 x) ^ 2) *
              Real.sqrt (∫ x in boxSetND b3 L, (e x) ^ 2) := box_L2_cs hA3_c he.continuous
        _ ≤ (2 * s * Real.sqrt L *
              (96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3))) *
              ((L / Real.sqrt 12) * gradE) :=
            mul_le_mul hA3_L2 hpoin (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    -- Combine all 3 terms!
    have hcomm3 : ∫ x in boxSetND b3 L, e x * (Real.exp (-ρ * (x 2 + L / 2) / s ^ 2) *
          (N (x 2) * M₀ 2 2 * roughTanBump x₀ s x * trigA (θf x))) =
        ∫ x in boxSetND b3 L, A3 x * e x :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by dsimp only [A3]; ring
    rw [hgreen_r, hibp, hcomm3]
    have hrew : -((∫ x in boxSetND b3 L, A1 x * gradVec e x 2) +
        (∫ x in boxSetND b3 L, A2 x * e x)) - (∫ x in boxSetND b3 L, A3 x * e x) =
        -((∫ x in boxSetND b3 L, A1 x * gradVec e x 2) + (∫ x in boxSetND b3 L, A2 x * e x) +
          (∫ x in boxSetND b3 L, A3 x * e x)) := by ring
    rw [hrew, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    unfold roughPdeHinvC
    linarith [hterm1, hterm2, hterm3]
  refine ⟨?_, ?_⟩
  · exact hmain Real.cos Real.sin (-1) 1
      (fun t => by simpa using Real.hasDerivAt_cos t)
      (fun t => by simpa using Real.hasDerivAt_sin t)
      (by norm_num) (by norm_num) Real.abs_cos_le_one Real.abs_sin_le_one
      (contDiff_roughWkbCos L r₀ x₀ ξ s ρ)
  · exact hmain Real.sin Real.cos 1 (-1)
      (fun t => by simpa using Real.hasDerivAt_sin t)
      (fun t => by simpa using Real.hasDerivAt_cos t)
      (by norm_num) (by norm_num) Real.abs_sin_le_one Real.abs_cos_le_one
      (contDiff_roughWkbSin L r₀ x₀ ξ s ρ)

/-- Explicit closed-form `C^{0,α}` boundary energy asymptotic constant. -/
noncomputable def roughBdryAsympC (L r₀ c_min C_max L_A ρ ξn : ℝ) : ℝ :=
  roughConstErrC r₀ C_max ρ + roughHolderEnergyC r₀ ρ ξn * L_A +
    (2 / c_min) * (roughHolderBilinC r₀ ρ ξn * L_A + roughPdeHinvC L r₀ C_max ρ ξn) ^ 2

/-- **Explicit Closed-Form `C^{0,α}` 3D Anisotropic Boundary Energy Asymptotic (Zero Smoothness
on `A`):**
for ANY continuous uniformly elliptic `A` in boundary normal gauge at `p₀ = (x₀, -L/2)` with
`C^{0,α}` modulus `L_A` at `p₀`, any nonzero `ξ ∈ ℝ²` with eikonal rate
`ρ = √(Q_A(ξ) / A₂₂(p₀))`, and weak `A`-harmonic solutions `u_c, u_s` matching the `ρ`-independent
boundary data `(roughWkbCosBdry, roughWkbSinBdry)`:
`|(E_A(u_c) + E_A(u_s)) - roughTanMass * √(A₂₂(p₀) Q_A(ξ))| ≤ roughBdryAsympC * (s^α + s)`! -/
theorem rough_holder_aniso_bdry_energy_asymp_3D {L r₀ s α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hr₀L : r₀ < L) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hBNG : A (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A (pt3 x₀ (-L / 2)) 1 2 = 0)
    (hA_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    {ρ : ℝ} (hρ : 0 < ρ)
    (heik : A (pt3 x₀ (-L / 2)) 2 2 * ρ ^ 2 =
      A (pt3 x₀ (-L / 2)) 0 0 * ξ 0 ^ 2 +
      2 * A (pt3 x₀ (-L / 2)) 0 1 * ξ 0 * ξ 1 +
      A (pt3 x₀ (-L / 2)) 1 1 * ξ 1 ^ 2)
    {u_c u_s : R3 → ℝ} (huc : ContDiff ℝ 2 u_c) (hus : ContDiff ℝ 2 u_s)
    (hharm_c : IsWeakAnisoHarmonic L A u_c) (hharm_s : IsWeakAnisoHarmonic L A u_s)
    (htr_c : HasSameBdryTraceR L u_c (roughWkbCosBdry L r₀ x₀ ξ s))
    (htr_s : HasSameBdryTraceR L u_s (roughWkbSinBdry L r₀ x₀ ξ s)) :
    let p₀ := pt3 x₀ (-L / 2)
    let Q₀ := A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2
    |anisoWeakBilin L A u_c u_c + anisoWeakBilin L A u_s u_s -
      roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀)| ≤
      roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖ * (s ^ α + s) := by
  intro p₀ Q₀
  let wc := roughWkbCos L r₀ x₀ ξ s ρ
  let ws := roughWkbSin L r₀ x₀ ξ s ρ
  obtain ⟨htr_wc, htr_ws⟩ := roughWkb_bdry_trace_indep hL hr₀ hr₀L hs hx0 hx1 (ξ := ξ) (ρ := ρ)
  have htrace_c : HasSameBdryTraceR L u_c wc := fun j y hy =>
    ⟨(htr_c j y hy).1.trans (htr_wc j y hy).1.symm, (htr_c j y hy).2.trans (htr_wc j y hy).2.symm⟩
  have htrace_s : HasSameBdryTraceR L u_s ws := fun j y hy =>
    ⟨(htr_s j y hy).1.trans (htr_ws j y hy).1.symm, (htr_s j y hy).2.trans (htr_ws j y hy).2.symm⟩
  obtain ⟨hgap_c, hwe_c⟩ := weak_aniso_dirichlet_energy_gap hA_cont (fun x => (hA_ell x).1) huc
    (contDiff_roughWkbCos L r₀ x₀ ξ s ρ) hharm_c htrace_c
  obtain ⟨hgap_s, hwe_s⟩ := weak_aniso_dirichlet_energy_gap hA_cont (fun x => (hA_ell x).1) hus
    (contDiff_roughWkbSin L r₀ x₀ ξ s ρ) hharm_s htrace_s
  -- Helper: bound anisoWeakBilin L A (w - u) (w - u) ≤ (1 / c_min) * (C_H' L_A s^α + C_P s)²
  have hgap_bound : ∀ (w u : R3 → ℝ), ContDiff ℝ 2 w → ContDiff ℝ 2 u →
      VanishesBoxBdryR L (w - u) →
      anisoWeakBilin L A (w - u) (w - u) = anisoWeakBilin L A w (w - u) →
      |anisoWeakBilin L (fun x => A x - A p₀) w (w - u)| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec (w - u) x i) ^ 2) →
      |anisoWeakBilin L (fun _ => A p₀) w (w - u)| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec (w - u) x i) ^ 2) →
      0 ≤ anisoWeakBilin L A (w - u) (w - u) ∧
      anisoWeakBilin L A (w - u) (w - u) ≤
        (1 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
          roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 := by
    intro w u hw hu _ heq_we hbh hbp
    let e := w - u
    have he : ContDiff ℝ 2 e := hw.sub hu
    set G := Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2)
    have hcoer : c_min * G ^ 2 ≤ anisoWeakBilin L A e e := by
      have hG2 : G ^ 2 = ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2 :=
        Real.sq_sqrt (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hG2, ← integral_const_mul]
      have hsum_c : Continuous (fun x : R3 => ∑ i : Fin 3, (gradVec e x i) ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ =>
          (continuous_gradVec_coord (he.of_le (by norm_num)) i).pow 2
      exact setIntegral_mono_on
        ((Complex.reCLM.integrable_comp (integrableOn_boxSetND_of_continuous b3 L
          (Complex.continuous_ofReal.comp hsum_c))).const_mul c_min)
        (integrableOn_anisoWeakBilin hA_cont (he.of_le (by norm_num)) (he.of_le (by norm_num)))
        (measurableSet_boxSetND b3 L) fun x _ => ((hA_ell x).2 (gradVec e x)).1
    have hnn : 0 ≤ anisoWeakBilin L A e e := le_trans (by positivity) hcoer
    have hsplit : anisoWeakBilin L A w e =
        anisoWeakBilin L (fun x => A x - A p₀) w e + anisoWeakBilin L (fun _ => A p₀) w e := by
      unfold anisoWeakBilin anisoWeakEnergy
      have hadd : ∫ x in boxSetND b3 L,
          (dotProduct (gradVec w x) ((A x - A p₀).mulVec (gradVec e x)) +
            dotProduct (gradVec w x) ((A p₀).mulVec (gradVec e x))) =
          (∫ x in boxSetND b3 L, dotProduct (gradVec w x) ((A x - A p₀).mulVec (gradVec e x))) +
          (∫ x in boxSetND b3 L, dotProduct (gradVec w x) ((A p₀).mulVec (gradVec e x))) :=
        integral_add
          (integrableOn_anisoWeakBilin (A := fun x => A x - A p₀)
            (fun i j => (hA_cont i j).sub continuous_const)
            (hw.of_le (by norm_num)) (he.of_le (by norm_num)))
          (integrableOn_anisoWeakBilin (A := fun _ => A p₀) (fun _ _ => continuous_const)
            (hw.of_le (by norm_num)) (he.of_le (by norm_num)))
      rw [← hadd]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp [Matrix.sub_mulVec, dotProduct_sub]
    set B := roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α + roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s
    have hB_nn : 0 ≤ B := by
      have hC_nn : 0 ≤ C_max := by
        have h1 := ((hA_ell p₀).2 ![0, 0, 1]).1; have h2 := ((hA_ell p₀).2 ![0, 0, 1]).2
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
      have h1 := roughPdeHinvC_nonneg hL hr₀ hC_nn hρ (norm_nonneg ξ)
      dsimp only [B]; unfold roughHolderBilinC; positivity
    have hEe_le : anisoWeakBilin L A e e ≤ B * G := by
      rw [heq_we, hsplit]
      have h1 := (abs_add_le _ _).trans (add_le_add hbh hbp)
      exact (le_abs_self _).trans (h1.trans_eq (by dsimp only [B]; ring))
    have hG_le : c_min * G ≤ B := by
      by_cases hG0 : G = 0
      · rw [hG0, mul_zero]; exact hB_nn
      · have hGp : 0 < G := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hG0)
        nlinarith [hcoer, hEe_le]
    have hfinal : anisoWeakBilin L A e e ≤ (1 / c_min) * B ^ 2 := by
      calc anisoWeakBilin L A e e ≤ B * G := hEe_le
        _ ≤ B * (B / c_min) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hc_min).mpr (by linarith)) hB_nn
        _ = (1 / c_min) * B ^ 2 := by ring
    exact ⟨hnn, hfinal⟩
  have hec_bdry : VanishesBoxBdryR L (wc - u_c) := fun j y hy => by
    obtain ⟨hp, hn⟩ := htrace_c j y hy; exact ⟨by simp [hp], by simp [hn]⟩
  have hes_bdry : VanishesBoxBdryR L (ws - u_s) := fun j y hy => by
    obtain ⟨hp, hn⟩ := htrace_s j y hy; exact ⟨by simp [hp], by simp [hn]⟩
  have hbh_c := (roughWkb_holder_bilin_err (ξ := ξ) hL hr₀ hs hs1 hα0 hα1 hLA hρ hA_cont hx0 hx1
    hA_hol ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).sub huc |>.of_le (by norm_num))).1
  have hbh_s := (roughWkb_holder_bilin_err (ξ := ξ) hL hr₀ hs hs1 hα0 hα1 hLA hρ hA_cont hx0 hx1
    hA_hol ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).sub hus |>.of_le (by norm_num))).2
  have hbp_c := (roughWkb_const_pde_Hinv_bound hL hr₀ hs hs1 hc_min hρ (hA_ell p₀).1 (hA_ell p₀).2
    hBNG.1 hBNG.2 hx0 hx1 heik ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).sub huc) hec_bdry).1
  have hbp_s := (roughWkb_const_pde_Hinv_bound hL hr₀ hs hs1 hc_min hρ (hA_ell p₀).1 (hA_ell p₀).2
    hBNG.1 hBNG.2 hx0 hx1 heik ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).sub hus) hes_bdry).2
  obtain ⟨hgc_nn, hgc_le⟩ := hgap_bound wc u_c (contDiff_roughWkbCos L r₀ x₀ ξ s ρ) huc hec_bdry
    hwe_c hbh_c hbp_c
  obtain ⟨hgs_nn, hgs_le⟩ := hgap_bound ws u_s (contDiff_roughWkbSin L r₀ x₀ ξ s ρ) hus hes_bdry
    hwe_s hbh_s hbp_s
  have hconst := roughWkbPair_const_energy_asymp hL hr₀ hr₀L hs hs1 hc_min (hA_ell p₀).1
    (hA_ell p₀).2 hBNG.1 hBNG.2 hx0 hx1 hρ heik
  have hhol := roughWkbPair_holder_energy_err (ξ := ξ) hL hr₀ hs hs1 hα0 hα1 hLA hρ hA_cont
    (fun x => (hA_ell x).1) hx0 hx1 hA_hol
  -- Combine all 3 error terms!
  have hrearr : anisoWeakBilin L A u_c u_c + anisoWeakBilin L A u_s u_s -
      roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀) =
      (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws -
        roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀)) +
      ((anisoWeakBilin L A wc wc + anisoWeakBilin L A ws ws) -
        (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws)) -
      (anisoWeakBilin L A (wc - u_c) (wc - u_c) + anisoWeakBilin L A (ws - u_s) (ws - u_s)) := by
    linarith [hgap_c, hgap_s]
  rw [hrearr]
  have hC_nn : 0 ≤ C_max := by
    have h1 := ((hA_ell p₀).2 ![0, 0, 1]).1; have h2 := ((hA_ell p₀).2 ![0, 0, 1]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hs2_le : s ^ 2 ≤ s ^ α + s := by
    have : s ^ 2 ≤ s := by nlinarith only [hs, hs1]
    linarith [Real.rpow_nonneg hs.le α]
  have hsa_le : s ^ α ≤ s ^ α + s := by linarith
  have hgap_sq : (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
      roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 ≤
      (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A + roughPdeHinvC L r₀ C_max ρ ‖ξ‖) ^ 2 * (s ^ α + s) := by
    set X := roughHolderBilinC r₀ ρ ‖ξ‖ * L_A
    set Y := roughPdeHinvC L r₀ C_max ρ ‖ξ‖
    have hX : 0 ≤ X := by dsimp only [X]; unfold roughHolderBilinC; positivity
    have hY : 0 ≤ Y := roughPdeHinvC_nonneg hL hr₀ hC_nn hρ (norm_nonneg ξ)
    have hmax : s ^ α ≤ 1 := Real.rpow_le_one hs.le hs1 hα0.le
    have h1 : X * s ^ α + Y * s ≤ (X + Y) * max (s ^ α) s := by
      have ha : s ^ α ≤ max (s ^ α) s := le_max_left _ _
      have hb : s ≤ max (s ^ α) s := le_max_right _ _
      nlinarith only [hX, hY, ha, hb]
    have hm1 : max (s ^ α) s ≤ 1 := max_le hmax hs1
    have hmnn : 0 ≤ max (s ^ α) s := le_max_of_le_right hs.le
    have hm_sq : (max (s ^ α) s) ^ 2 ≤ s ^ α + s := by
      have hsq : (max (s ^ α) s) ^ 2 ≤ max (s ^ α) s := by nlinarith only [hm1, hmnn]
      have hle : max (s ^ α) s ≤ s ^ α + s :=
        max_le (by linarith) (by linarith [Real.rpow_nonneg hs.le α])
      exact hsq.trans hle
    calc (X * s ^ α + Y * s) ^ 2 ≤ ((X + Y) * max (s ^ α) s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (X + Y) ^ 2 * (max (s ^ α) s) ^ 2 := mul_pow _ _ 2
      _ ≤ (X + Y) ^ 2 * (s ^ α + s) := mul_le_mul_of_nonneg_left hm_sq (sq_nonneg _)
  have h1 : roughConstErrC r₀ C_max ρ * s ^ 2 ≤ roughConstErrC r₀ C_max ρ * (s ^ α + s) :=
    mul_le_mul_of_nonneg_left hs2_le (roughConstErrC_nonneg hr₀ hC_nn hρ)
  have h2 : roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * s ^ α ≤
      roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * (s ^ α + s) :=
    mul_le_mul_of_nonneg_left hsa_le (by
      unfold roughHolderEnergyC; have := roughGradSupC_nonneg r₀ ρ ‖ξ‖; positivity)
  have h3 : |anisoWeakBilin L A (wc - u_c) (wc - u_c) +
        anisoWeakBilin L A (ws - u_s) (ws - u_s)| ≤
      (2 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A + roughPdeHinvC L r₀ C_max ρ ‖ξ‖) ^ 2 *
        (s ^ α + s) := by
    rw [abs_of_nonneg (add_nonneg hgc_nn hgs_nn)]
    have hsum : anisoWeakBilin L A (wc - u_c) (wc - u_c) +
        anisoWeakBilin L A (ws - u_s) (ws - u_s) ≤
        (2 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
          roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 :=
      (add_le_add hgc_le hgs_le).trans_eq (by ring)
    exact hsum.trans (by
      have := mul_le_mul_of_nonneg_left hgap_sq (by positivity : (0 : ℝ) ≤ 2 / c_min)
      linarith)
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold roughBdryAsympC
  linarith [hconst, hhol, h1, h2, h3]

/-- **Rough `C^{0,α}` 3D Anisotropic Boundary Value Determination (Zero Smoothness on `A₁, A₂`):**
if two continuous uniformly elliptic `3×3` conductivities `A₁, A₂` are `C^{0,α}` (`0 < α ≤ 1`) at
a boundary point `p₀ = (x₀, -L/2)` of the bottom face, satisfy the boundary normal gauge
`A₀₂ = A₁₂ = 0`, `A₀₀ A₁₁ - A₀₁² = 1` at `p₀`, and share equal weak Dirichlet energies on `C²`
boundary data (`HasEqualWeakAnisoDtN L A₁ A₂`), then **`A₁(p₀) = A₂(p₀)`**! -/
theorem rough_holder_aniso_bdry_determination_3D {L α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hdtn : HasEqualWeakAnisoDtN L A₁ A₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have h22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := fun hE => by
    have h := ((hE p₀).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hA1_22 : 0 < A₁ p₀ 2 2 := h22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := h22_pos hE₂
  have hQ_eq : ∀ ξ : R2, ξ ≠ 0 →
      A₁ p₀ 2 2 * (A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2) =
      A₂ p₀ 2 2 * (A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2) := by
    intro ξ hξ
    have hQ_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := fun {A} hE => by
      have hsym10 : A p₀ 1 0 = A p₀ 0 1 := by
        have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
      have h := ((hE p₀).2 ![ξ 0, ξ 1, 0]).1
      have hdot : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
          A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym10]; ring
      have hsum : 0 < ∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_pow two_ne_zero, add_zero]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        exact hξ (by ext j; match j with | 0 => exact h0 | 1 => exact h1)
      rw [hdot] at h; nlinarith
    set Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
    set Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
    have hQ₁ : 0 < Q₁ := hQ_pos hE₁
    have hQ₂ : 0 < Q₂ := hQ_pos hE₂
    set ρ₁ := Real.sqrt (Q₁ / A₁ p₀ 2 2)
    set ρ₂ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ₁ hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ₂ hA2_22)
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ₁.le hA1_22.le)]; field_simp [hA1_22.ne']
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ₂.le hA2_22.le)]; field_simp [hA2_22.ne']
    set r₀ : ℝ := L / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
    have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
    set s_max : ℝ := min 1 (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 2)
    have hs_max : 0 < s_max := lt_min zero_lt_one (by
      have := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1); positivity)
    set C_tot : ℝ := roughBdryAsympC L r₀ c_min C_max L_A ρ₁ ‖ξ‖ +
      roughBdryAsympC L r₀ c_min C_max L_A ρ₂ ‖ξ‖
    have hdiff_le : ∀ s : ℝ, 0 < s → s ≤ s_max →
        roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
          C_tot * (s ^ α + s) := fun s hs hsm => by
      have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
      have hx0s : |x₀ 0| + s < L / 2 := by
        have h := hsm.trans (min_le_right _ _)
        have h' : min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) ≤ L / 2 - |x₀ 0| := min_le_left _ _
        linarith [sub_pos.mpr hx0]
      have hx1s : |x₀ 1| + s < L / 2 := by
        have h := hsm.trans (min_le_right _ _)
        have h' : min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) ≤ L / 2 - |x₀ 1| := min_le_right _ _
        linarith [sub_pos.mpr hx1]
      obtain ⟨u₁c, u₂c, hu₁c, hu₂c, hh₁c, hh₂c, ht₁c, ht₂c, heq_c⟩ :=
        hdtn (roughWkbCosBdry L r₀ x₀ ξ s) (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
      obtain ⟨u₁s, u₂s, hu₁s, hu₂s, hh₁s, hh₂s, ht₁s, ht₂s, heq_s⟩ :=
        hdtn (roughWkbSinBdry L r₀ x₀ ξ s) (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
      have h1 := rough_holder_aniso_bdry_energy_asymp_3D hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₁_cont hE₁ hx0s hx1s ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol hρ₁ heik₁
        hu₁c hu₁s hh₁c hh₁s ht₁c ht₁s
      have h2 := rough_holder_aniso_bdry_energy_asymp_3D hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₂_cont hE₂ hx0s hx1s ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol hρ₂ heik₂
        hu₂c hu₂s hh₂c hh₂s ht₂c ht₂s
      have hsub : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
          (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s -
            roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) -
          (anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s -
            roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) := by linarith [heq_c, heq_s]
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hsub]
      refine (abs_sub _ _).trans ?_
      dsimp only [C_tot]; linarith
    -- Send s → 0⁺
    have hsqrt_eq : Real.sqrt (A₁ p₀ 2 2 * Q₁) = Real.sqrt (A₂ p₀ 2 2 * Q₂) := by
      by_contra hne
      have hpos : 0 < roughTanMass *
          |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| :=
        mul_pos roughTanMass_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      set M_pos : ℝ := max C_tot 1
      have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set ε : ℝ := roughTanMass *
        |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| / (4 * M_pos)
      have hε : 0 < ε := by positivity
      set s : ℝ := min s_max (min ε (ε ^ (1 / α)))
      have hs : 0 < s := lt_min hs_max (lt_min hε (Real.rpow_pos_of_pos hε _))
      have hsm : s ≤ s_max := min_le_left _ _
      have hs_ε : s ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
      have hs_α : s ^ α ≤ ε := by
        have h1 : s ≤ ε ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
        calc s ^ α ≤ (ε ^ (1 / α)) ^ α := Real.rpow_le_rpow hs.le h1 hα0.le
          _ = ε ^ ((1 / α) * α) := (Real.rpow_mul hε.le _ _).symm
          _ = ε ^ (1 : ℝ) := by rw [one_div_mul_cancel hα0.ne']
          _ = ε := Real.rpow_one ε
      have hbd := hdiff_le s hs hsm
      have hbad : C_tot * (s ^ α + s) ≤ M_pos * (2 * ε) :=
        mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hM_pos.le
      have h2ε : M_pos * (2 * ε) =
          roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| / 2 := by
        dsimp only [ε]; field_simp [hM_pos.ne']; ring
      linarith
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  -- Extract all 3 tangential products A_k 2 2 * A_k α β and cancel A 2 2 via boundary normal gauge!
  have he0_ne : e2 0 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e2] at this
  have he1_ne : e2 1 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [e2] at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e2] at this
  have h00 : A₁ p₀ 2 2 * A₁ p₀ 0 0 = A₂ p₀ 2 2 * A₂ p₀ 0 0 := by
    have h := hQ_eq (e2 0) he0_ne; simpa [e2] using h
  have h11 : A₁ p₀ 2 2 * A₁ p₀ 1 1 = A₂ p₀ 2 2 * A₂ p₀ 1 1 := by
    have h := hQ_eq (e2 1) he1_ne; simpa [e2] using h
  have h01 : A₁ p₀ 2 2 * A₁ p₀ 0 1 = A₂ p₀ 2 2 * A₂ p₀ 0 1 := by
    have h := hQ_eq (e2 0 + e2 1) he01_ne
    simp [e2] at h; linarith
  have h22_sq : (A₁ p₀ 2 2) ^ 2 = (A₂ p₀ 2 2) ^ 2 := by
    have h1 : (A₁ p₀ 2 2 * A₁ p₀ 0 0) * (A₁ p₀ 2 2 * A₁ p₀ 1 1) -
        (A₁ p₀ 2 2 * A₁ p₀ 0 1) ^ 2 =
        (A₁ p₀ 2 2) ^ 2 * (A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2) := by ring
    have h2 : (A₂ p₀ 2 2 * A₂ p₀ 0 0) * (A₂ p₀ 2 2 * A₂ p₀ 1 1) -
        (A₂ p₀ 2 2 * A₂ p₀ 0 1) ^ 2 =
        (A₂ p₀ 2 2) ^ 2 * (A₂ p₀ 0 0 * A₂ p₀ 1 1 - A₂ p₀ 0 1 ^ 2) := by ring
    rw [hBNG₁.2.2, mul_one] at h1; rw [hBNG₂.2.2, mul_one] at h2
    rw [h00, h11, h01] at h1; linarith
  have h22 : A₁ p₀ 2 2 = A₂ p₀ 2 2 := by nlinarith
  have heq00 : A₁ p₀ 0 0 = A₂ p₀ 0 0 :=
    mul_left_cancel₀ hA1_22.ne' (by rw [← h22] at h00; exact h00)
  have heq11 : A₁ p₀ 1 1 = A₂ p₀ 1 1 :=
    mul_left_cancel₀ hA1_22.ne' (by rw [← h22] at h11; exact h11)
  have heq01 : A₁ p₀ 0 1 = A₂ p₀ 0 1 :=
    mul_left_cancel₀ hA1_22.ne' (by rw [← h22] at h01; exact h01)
  have hsym1 : ∀ i j : Fin 3, A₁ p₀ j i = A₁ p₀ i j := fun i j => by
    have := congrFun (congrFun (hE₁ p₀).1 i) j; simpa [Matrix.transpose_apply] using this
  have hsym2 : ∀ i j : Fin 3, A₂ p₀ j i = A₂ p₀ i j := fun i j => by
    have := congrFun (congrFun (hE₂ p₀).1 i) j; simpa [Matrix.transpose_apply] using this
  ext i j
  match i, j with
  | 0, 0 => exact heq00
  | 0, 1 => exact heq01
  | 0, 2 => rw [hBNG₁.1, hBNG₂.1]
  | 1, 0 => rw [hsym1 0 1, hsym2 0 1, heq01]
  | 1, 1 => exact heq11
  | 1, 2 => rw [hBNG₁.2.1, hBNG₂.2.1]
  | 2, 0 => rw [hsym1 0 2, hsym2 0 2, hBNG₁.1, hBNG₂.1]
  | 2, 1 => rw [hsym1 1 2, hsym2 1 2, hBNG₁.2.1, hBNG₂.2.1]
  | 2, 2 => exact h22

end RoughAnisoBoundaryDetermination

/-! ## Section 2: Rough `C^{0,α}` conformal factor recovery on curved 3D CTA manifolds -/

section RoughCTACurvedAnisotropicRecovery

private lemma continuous_mollify3D {h : ℝ} (hh : 0 < h) {γ : R3 → ℝ} (hγ : Continuous γ) :
    Continuous (mollify3D h γ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall x₀ (Real.sqrt 3 * h + 1)).exists_bound_of_continuousOn hγ.continuousOn
  set M := max M₀ 0
  have hphi := integrable_polyMollifier3D hh
  have hcont_on : ContinuousOn (mollify3D h γ) (Metric.ball x₀ 1) := by
    refine continuousOn_of_dominated (bound := fun y => polyMollifier3D h y * M)
      (fun x _ => hphi.aestronglyMeasurable.mul
        (hγ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x hx => Eventually.of_forall fun y => ?_) (hphi.mul_const M)
      (Eventually.of_forall fun y =>
        (continuous_const.mul (hγ.comp (continuous_id.sub continuous_const))).continuousOn)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    by_cases hgt : Real.sqrt 3 * h < ‖y‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
    · push Not at hgt
      have hmem : x - y ∈ Metric.closedBall x₀ (Real.sqrt 3 * h + 1) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖(x - y) - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ Real.sqrt 3 * h + 1 := by linarith
      have hgb : |γ (x - y)| ≤ M := by
        have := hM₀ (x - y) hmem; rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hgb (polyMollifier3D_nonneg hh y)
  exact hcont_on.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)

private lemma dirDeriv_dirDeriv_realCondSqrt_eq {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hgpos : ∀ x, 0 < g x) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (dirDeriv b3 j (realCondSqrt g)) x =
      (((fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) / (2 * Real.sqrt (g x)) -
        (fderiv ℝ g x (b3 j)) ^ 2 / (4 * g x * Real.sqrt (g x))) : ℝ) : ℂ) := by
  have hs := contDiff_realCondSqrt hg hgpos
  have hgx : 0 < g x := hgpos x
  have hsrx : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgx
  have hsr_c1 : ContDiff ℝ 1 (fun w => Real.sqrt (g w)) :=
    (hg.of_le (by norm_num)).sqrt fun w => (hgpos w).ne'
  have hd1_r : ∀ u : R3,
      fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j) =
        fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) := fun u => by
    have hl : HasDerivAt (fun t : ℝ => u + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add u
    have hgu : HasDerivAt (fun t : ℝ => g (u + t • b3 j)) (fderiv ℝ g u (b3 j)) 0 := by
      have hc : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) u).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hsu : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
        (fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u))) 0 := by
      have hne : g (u + (0 : ℝ) • b3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact (hgpos u).ne'
      simpa [zero_smul, add_zero] using hgu.sqrt hne
    have hsu' : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
        (fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j)) 0 := by
      have hc : HasFDerivAt (fun w => Real.sqrt (g w))
          (fderiv ℝ (fun w => Real.sqrt (g w)) u) (u + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hsr_c1.differentiable one_ne_zero u).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    exact hsu'.unique hsu
  have hd1_c : ∀ u : R3,
      dirDeriv b3 j (realCondSqrt g) u =
        ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ) := fun u => by
    have hl : HasDerivAt (fun t : ℝ => u + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add u
    have h1 : HasDerivAt (fun t : ℝ => realCondSqrt g (u + t • b3 j))
        (dirDeriv b3 j (realCondSqrt g) u) 0 := by
      have hc : HasFDerivAt (realCondSqrt g) (fderiv ℝ (realCondSqrt g) u)
          (u + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hs.differentiable (by norm_num) u).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have h2 : HasDerivAt (fun t : ℝ => ((Real.sqrt (g (u + t • b3 j)) : ℝ) : ℂ))
        (((fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j) : ℝ) : ℂ)) 0 := by
      have hr : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
          (fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j)) 0 := by
        have hc : HasFDerivAt (fun w => Real.sqrt (g w))
            (fderiv ℝ (fun w => Real.sqrt (g w)) u) (u + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hsr_c1.differentiable one_ne_zero u).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr
    rw [h1.unique h2, hd1_r u]
  have hfun : dirDeriv b3 j (realCondSqrt g) =
      fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ) :=
    funext hd1_c
  rw [hfun]
  have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
  have h_lhs : HasDerivAt
      (fun t : ℝ => ((fderiv ℝ g (x + t • b3 j) (b3 j) /
        (2 * Real.sqrt (g (x + t • b3 j))) : ℝ) : ℂ))
      (dirDeriv b3 j (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ)) x) 0 := by
    have hc1 : ContDiff ℝ 1 (fun u => ((fderiv ℝ g u (b3 j) /
        (2 * Real.sqrt (g u)) : ℝ) : ℂ)) := by
      rw [← hfun]; exact contDiff_dirDeriv b3 j hs
    have hc : HasFDerivAt (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ))
        (fderiv ℝ (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ)) x)
        (x + (0 : ℝ) • b3 j) := by
      rw [zero_smul, add_zero]; exact (hc1.differentiable one_ne_zero x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have h_rhs_r : HasDerivAt
      (fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j) / (2 * Real.sqrt (g (x + t • b3 j))))
      (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) / (2 * Real.sqrt (g x)) -
        (fderiv ℝ g x (b3 j)) ^ 2 / (4 * g x * Real.sqrt (g x))) 0 := by
    have hg1_c1 : ContDiff ℝ 1 (fun u => fderiv ℝ g u (b3 j)) :=
      ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
        (show ContDiff ℝ (1 + 1) g from hg)).2.2 (b3 j)
    have hnum : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j))
        (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j)) 0 := by
      have hc : HasFDerivAt (fun u => fderiv ℝ g u (b3 j))
          (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x) (x + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hg1_c1.differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hg0 : HasDerivAt (fun t : ℝ => g (x + t • b3 j)) (fderiv ℝ g x (b3 j)) 0 := by
      have hc : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
        (fderiv ℝ g x (b3 j) / Real.sqrt (g x)) 0 := by
      have hne : g (x + (0 : ℝ) • b3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact hgx.ne'
      have h1 := (hg0.sqrt hne).const_mul 2
      have h1' : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
          (2 * (fderiv ℝ g x (b3 j) / (2 * Real.sqrt (g x)))) 0 := by
        simpa only [zero_smul, add_zero] using h1
      exact h1'.congr_deriv (by field_simp [hsrx.ne'])
    have hden_ne : 2 * Real.sqrt (g (x + (0 : ℝ) • b3 j)) ≠ 0 := by
      rw [zero_smul, add_zero]; positivity
    have hq := hnum.div hden hden_ne
    have hq' : HasDerivAt
        ((fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j)) /
          fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
        ((fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) * (2 * Real.sqrt (g x)) -
            fderiv ℝ g x (b3 j) * (fderiv ℝ g x (b3 j) / Real.sqrt (g x))) /
          (2 * Real.sqrt (g x)) ^ 2) 0 := by
      simpa only [zero_smul, add_zero] using hq
    refine hq'.congr_deriv ?_
    have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx.le
    field_simp [hgx.ne', hsrx.ne']
    rw [hsq]; ring
  exact h_lhs.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h_rhs_r)

/-- Exact pointwise coordinate-derivative formula for the curved 3D CTA Liouville potential
`ctaPotential μ c x = Δ_g(√c) / √c` for any `C²` positive conformal factor `c` and arbitrary
transversal conformal factor `μ : R2 → ℝ` (zero smoothness needed on `μ`). -/
theorem ctaPotential_eq_sum_derivs {μ : R2 → ℝ} {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) (x : R3) :
    ctaPotential μ c x =
      (((fderiv ℝ (fun u => fderiv ℝ c u (b3 0)) x (b3 0) / (2 * c x) -
          (fderiv ℝ c x (b3 0)) ^ 2 / (4 * c x ^ 2)) +
        Real.exp (-2 * μ (yz2 x)) *
          ((fderiv ℝ (fun u => fderiv ℝ c u (b3 1)) x (b3 1) / (2 * c x) -
            (fderiv ℝ c x (b3 1)) ^ 2 / (4 * c x ^ 2)) +
          (fderiv ℝ (fun u => fderiv ℝ c u (b3 2)) x (b3 2) / (2 * c x) -
            (fderiv ℝ c x (b3 2)) ^ 2 / (4 * c x ^ 2))) : ℝ) : ℂ) := by
  have hcx : 0 < c x := hcpos x
  have hsrx : 0 < Real.sqrt (c x) := Real.sqrt_pos.mpr hcx
  have hsq : Real.sqrt (c x) ^ 2 = c x := Real.sq_sqrt hcx.le
  unfold ctaPotential ctaLaplacian
  rw [dirDeriv_dirDeriv_realCondSqrt_eq hc hcpos 0 x,
    dirDeriv_dirDeriv_realCondSqrt_eq hc hcpos 1 x,
    dirDeriv_dirDeriv_realCondSqrt_eq hc hcpos 2 x]
  unfold realCondSqrt
  have hdiv : ∀ a b : ℝ,
      (a / (2 * Real.sqrt (c x)) - b ^ 2 / (4 * c x * Real.sqrt (c x))) / Real.sqrt (c x) =
        a / (2 * c x) - b ^ 2 / (4 * c x ^ 2) := fun a b => by
    field_simp [hcx.ne', hsrx.ne']; rw [hsq]
  have hreal :
      ((fderiv ℝ (fun u => fderiv ℝ c u (b3 0)) x (b3 0) / (2 * Real.sqrt (c x)) -
          (fderiv ℝ c x (b3 0)) ^ 2 / (4 * c x * Real.sqrt (c x))) +
        Real.exp (-2 * μ (yz2 x)) *
          ((fderiv ℝ (fun u => fderiv ℝ c u (b3 1)) x (b3 1) / (2 * Real.sqrt (c x)) -
            (fderiv ℝ c x (b3 1)) ^ 2 / (4 * c x * Real.sqrt (c x))) +
          (fderiv ℝ (fun u => fderiv ℝ c u (b3 2)) x (b3 2) / (2 * Real.sqrt (c x)) -
            (fderiv ℝ c x (b3 2)) ^ 2 / (4 * c x * Real.sqrt (c x))))) / Real.sqrt (c x) =
      (fderiv ℝ (fun u => fderiv ℝ c u (b3 0)) x (b3 0) / (2 * c x) -
          (fderiv ℝ c x (b3 0)) ^ 2 / (4 * c x ^ 2)) +
        Real.exp (-2 * μ (yz2 x)) *
          ((fderiv ℝ (fun u => fderiv ℝ c u (b3 1)) x (b3 1) / (2 * c x) -
            (fderiv ℝ c x (b3 1)) ^ 2 / (4 * c x ^ 2)) +
          (fderiv ℝ (fun u => fderiv ℝ c u (b3 2)) x (b3 2) / (2 * c x) -
            (fderiv ℝ c x (b3 2)) ^ 2 / (4 * c x ^ 2))) := by
    rw [add_div, mul_div_assoc, add_div, hdiv, hdiv, hdiv]
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div]
  exact congrArg (fun r : ℝ => (r : ℂ)) hreal

/-- **Explicit Closed-Form `L^∞` Bound on the Mollified Curved 3D CTA Potential (`C^{0,α}` `c`):**
for ANY `C^{0,α}` conformal factor `c` (`0 < c_min ≤ c ≤ C_max`, zero smoothness required),
`μ ≥ μ_min`, and `h > 0`, `‖ctaPotential μ (mollify3D h c) x‖` is bounded explicitly by
`(1 + 2 e^{-2 μ_min}) · ((105 / (4 c_min)) L_c (√3)^α h^{α - 2} +
(1225 / (1024 c_min²)) L_c² (√3)^{2α} h^{2α - 2})`. -/
theorem norm_ctaPotential_mollify3D_le_holder {h α L_c c_min C_max μ_min : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLc : 0 ≤ L_c) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ_lb : ∀ y : R2, μ_min ≤ μ y)
    {c : R3 → ℝ} (hc_meas : AEStronglyMeasurable c volume)
    (hc_bnd : ∀ z : R3, c_min ≤ c z ∧ c z ≤ C_max)
    (hhol : ∀ x y : R3, |c x - c y| ≤ L_c * ‖x - y‖ ^ α) (x : R3) :
    ‖ctaPotential μ (mollify3D h c) x‖ ≤
      (1 + 2 * Real.exp (-2 * μ_min)) *
        ((105 / (4 * c_min)) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 2) +
          (1225 / (1024 * c_min ^ 2)) * L_c ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2)) := by
  set C_c : ℝ := max |c_min| |C_max|
  have hCc : 0 ≤ C_c := le_trans (abs_nonneg c_min) (le_max_left _ _)
  have hc_abs : ∀ z : R3, |c z| ≤ C_c := fun z =>
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c_min).trans (hc_bnd z).1),
      (hc_bnd z).2.trans ((le_abs_self C_max).trans (le_max_right _ _))⟩
  have hm2 := (contDiff_mollify3D_two hh hCc hc_meas hc_abs).1
  have hm_bnd : ∀ z : R3, c_min ≤ mollify3D h c z ∧ mollify3D h c z ≤ C_max :=
    fun z => mollify3D_bounds hh hc_meas hc_bnd z
  have hm_pos : ∀ z : R3, 0 < mollify3D h c z := fun z => lt_of_lt_of_le hc_min (hm_bnd z).1
  rw [ctaPotential_eq_sum_derivs hm2 hm_pos x, Complex.norm_real, Real.norm_eq_abs]
  set B : ℝ := (105 / (4 * c_min)) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 2) +
    (1225 / (1024 * c_min ^ 2)) * L_c ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hterm : ∀ j : Fin 3,
      |fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 j)) x (b3 j) / (2 * mollify3D h c x) -
          (fderiv ℝ (mollify3D h c) x (b3 j)) ^ 2 / (4 * mollify3D h c x ^ 2)| ≤ B := fun j => by
    have hg_ge : c_min ≤ mollify3D h c x := (hm_bnd x).1
    have hg_pos : 0 < mollify3D h c x := hm_pos x
    have hd1 := abs_fderiv_mollify3D_le_holder hh hα hLc hCc hc_meas hc_abs hhol j x
    have hd2 := abs_fderiv2_mollify3D_diag_le_holder hh hα hLc hCc hc_meas hc_abs hhol j x
    have h1 : |fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 j)) x (b3 j) /
        (2 * mollify3D h c x)| ≤
        (105 / (4 * c_min)) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * mollify3D h c x)]
      calc |fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 j)) x (b3 j)| / (2 * mollify3D h c x)
          ≤ ((105 / 2 : ℝ) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 2)) / (2 * c_min) :=
            div_le_div₀ (by positivity) hd2 (by positivity) (by linarith)
        _ = (105 / (4 * c_min)) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 2) := by ring
    have h2 : |(fderiv ℝ (mollify3D h c) x (b3 j)) ^ 2 / (4 * mollify3D h c x ^ 2)| ≤
        (1225 / (1024 * c_min ^ 2)) * L_c ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : 0 < 4 * mollify3D h c x ^ 2)]
      have hd1_sq : (fderiv ℝ (mollify3D h c) x (b3 j)) ^ 2 ≤
          ((35 / 16 : ℝ) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
      have hpow_sr : ((Real.sqrt 3) ^ α) ^ 2 = (Real.sqrt 3) ^ (2 * α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg 3)]; congr 1; push_cast; ring
      have hpow_h : (h ^ (α - 1)) ^ 2 = h ^ (2 * α - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
      have hden_le : 4 * c_min ^ 2 ≤ 4 * mollify3D h c x ^ 2 := by
        have := pow_le_pow_left₀ hc_min.le hg_ge 2; linarith
      calc (fderiv ℝ (mollify3D h c) x (b3 j)) ^ 2 / (4 * mollify3D h c x ^ 2)
          ≤ ((35 / 16 : ℝ) * L_c * (Real.sqrt 3) ^ α * h ^ (α - 1)) ^ 2 / (4 * c_min ^ 2) :=
            div_le_div₀ (by positivity) hd1_sq (by positivity) hden_le
        _ = (1225 / (1024 * c_min ^ 2)) * L_c ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
            rw [mul_pow, mul_pow, mul_pow, hpow_sr, hpow_h]; ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hexp_le : Real.exp (-2 * μ (yz2 x)) ≤ Real.exp (-2 * μ_min) :=
    Real.exp_le_exp.mpr (by linarith [hμ_lb (yz2 x)])
  have h12 :
      |Real.exp (-2 * μ (yz2 x)) *
        ((fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 1)) x (b3 1) / (2 * mollify3D h c x) -
          (fderiv ℝ (mollify3D h c) x (b3 1)) ^ 2 / (4 * mollify3D h c x ^ 2)) +
        (fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 2)) x (b3 2) / (2 * mollify3D h c x) -
          (fderiv ℝ (mollify3D h c) x (b3 2)) ^ 2 / (4 * mollify3D h c x ^ 2)))| ≤
      Real.exp (-2 * μ_min) * (2 * B) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs : |(fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 1)) x (b3 1) /
          (2 * mollify3D h c x) -
          (fderiv ℝ (mollify3D h c) x (b3 1)) ^ 2 / (4 * mollify3D h c x ^ 2)) +
        (fderiv ℝ (fun u => fderiv ℝ (mollify3D h c) u (b3 2)) x (b3 2) / (2 * mollify3D h c x) -
          (fderiv ℝ (mollify3D h c) x (b3 2)) ^ 2 / (4 * mollify3D h c x ^ 2))| ≤ 2 * B :=
      (abs_add_le _ _).trans ((add_le_add (hterm 1) (hterm 2)).trans_eq (by ring))
    exact mul_le_mul hexp_le hs (abs_nonneg _) (Real.exp_pos _).le
  refine (abs_add_le _ _).trans ((add_le_add (hterm 0) h12).trans_eq (by ring))

/-- Weak complex bilinear energy `∫_{Q_L} (∇u₁)ᵀ A_{μ, c} (∇u₂) dx` for the curved 3D CTA
conductivity tensor `ctaAnisoMat μ c` (requires zero differentiability on `c`). -/
noncomputable def ctaWeakEnergy (L : ℝ) (μ : R2 → ℝ) (c : R3 → ℝ) (u₁ u₂ : R3 → ℂ) : ℂ :=
  ∫ x in boxSetND b3 L,
    ∑ i : Fin 3, ∑ j : Fin 3, ctaAnisoMat μ c x i j * dirDeriv b3 i u₁ x * dirDeriv b3 j u₂ x

/-- **Curved 3D CTA Weak-to-Mollified Perturbation Bound (Zero Smoothness on `c`):**
for ANY `C^{0,α}` conformal factor `c`, continuous `μ ≤ μ_max`, and `C¹` complex fields `u₁, u₂`,
replacing `c` by `mollify3D h c` in `ctaWeakEnergy` perturbs the energy by at most
`max(e^{2 μ_max}, 1) · L_c (√3 h)^α ‖∇u₁‖_{L²(Q_L)} ‖∇u₂‖_{L²(Q_L)}`. -/
theorem cta_weak_to_mollified_alessandrini_perturb_3D {L h α L_c μ_max : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLc : 0 ≤ L_c)
    {μ : R2 → ℝ} (hμ_c : Continuous μ) (hμ_ub : ∀ y : R2, μ y ≤ μ_max)
    {c : R3 → ℝ} (hc_c : Continuous c)
    (hhol : ∀ x y : R3, |c x - c y| ≤ L_c * ‖x - y‖ ^ α)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) :
    ‖ctaWeakEnergy L μ c u₁ u₂ - ctaWeakEnergy L μ (mollify3D h c) u₁ u₂‖ ≤
      max (Real.exp (2 * μ_max)) 1 * L_c * (Real.sqrt 3 * h) ^ α *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
  have hd1_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₁) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₁.continuous_fderiv one_ne_zero)
  have hd2_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₂) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₂.continuous_fderiv one_ne_zero)
  have hm_c : Continuous (mollify3D h c) := continuous_mollify3D hh hc_c
  have hexp_c : Continuous (fun x : R3 => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (hμ_c.comp contDiff_yz2.continuous)))
  let g : R3 → ℂ := fun x =>
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * dirDeriv b3 0 u₁ x * dirDeriv b3 0 u₂ x +
      dirDeriv b3 1 u₁ x * dirDeriv b3 1 u₂ x +
      dirDeriv b3 2 u₁ x * dirDeriv b3 2 u₂ x
  have hg_c : Continuous g := by
    have h1 := hd1_c; have h2 := hd2_c; fun_prop
  have hdiag : ∀ (f : R3 → ℝ) (x : R3),
      (∑ i : Fin 3, ∑ j : Fin 3,
        ctaAnisoMat μ f x i j * dirDeriv b3 i u₁ x * dirDeriv b3 j u₂ x) =
      ((f x : ℝ) : ℂ) * g x := fun f x => by
    simp only [Fin.sum_univ_three, ctaAnisoMat, anisoRealToC, ctaAnisoMatR, Matrix.of_apply, g]
    push_cast; ring
  have hi1 : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      ctaAnisoMat μ c x i j * dirDeriv b3 i u₁ x * dirDeriv b3 j u₂ x) (boxSetND b3 L) volume := by
    simp_rw [hdiag c]
    exact integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_ofReal.comp hc_c).mul hg_c)
  have hi2 : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      ctaAnisoMat μ (mollify3D h c) x i j * dirDeriv b3 i u₁ x * dirDeriv b3 j u₂ x)
      (boxSetND b3 L) volume := by
    simp_rw [hdiag (mollify3D h c)]
    exact integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_ofReal.comp hm_c).mul hg_c)
  have hsub : ctaWeakEnergy L μ c u₁ u₂ - ctaWeakEnergy L μ (mollify3D h c) u₁ u₂ =
      ∫ x in boxSetND b3 L, ((c x - mollify3D h c x : ℝ) : ℂ) * g x := by
    unfold ctaWeakEnergy
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hdiag c x, hdiag (mollify3D h c) x]; push_cast; ring
  rw [hsub]
  set M_μ : ℝ := max (Real.exp (2 * μ_max)) 1
  have hMμ_nn : 0 ≤ M_μ := le_trans zero_le_one (le_max_right _ _)
  set E : ℝ := M_μ * L_c * (Real.sqrt 3 * h) ^ α
  have hE : 0 ≤ E := by positivity
  let n1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2)
  let n2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2)
  have hn1_c : Continuous n1 := by have h1 := hd1_c; fun_prop
  have hn2_c : Continuous n2 := by have h2 := hd2_c; fun_prop
  have hgx_le : ∀ x : R3, ‖g x‖ ≤ M_μ * (n1 x * n2 x) := fun x => by
    have hexp_le : Real.exp (2 * μ (yz2 x)) ≤ M_μ :=
      (Real.exp_le_exp.mpr (by linarith [hμ_ub (yz2 x)])).trans (le_max_left _ _)
    have h1_le : (1 : ℝ) ≤ M_μ := le_max_right _ _
    have h0 : ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * dirDeriv b3 0 u₁ x * dirDeriv b3 0 u₂ x‖ ≤
        M_μ * (‖dirDeriv b3 0 u₁ x‖ * ‖dirDeriv b3 0 u₂ x‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h1 : ‖dirDeriv b3 1 u₁ x * dirDeriv b3 1 u₂ x‖ ≤
        M_μ * (‖dirDeriv b3 1 u₁ x‖ * ‖dirDeriv b3 1 u₂ x‖) := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_le
    have h2 : ‖dirDeriv b3 2 u₁ x * dirDeriv b3 2 u₂ x‖ ≤
        M_μ * (‖dirDeriv b3 2 u₁ x‖ * ‖dirDeriv b3 2 u₂ x‖) := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_le
    have hg_sum : ‖g x‖ ≤ M_μ * (∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ * ‖dirDeriv b3 j u₂ x‖) := by
      have htri : ‖g x‖ ≤
          ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * dirDeriv b3 0 u₁ x * dirDeriv b3 0 u₂ x‖ +
          ‖dirDeriv b3 1 u₁ x * dirDeriv b3 1 u₂ x‖ +
          ‖dirDeriv b3 2 u₁ x * dirDeriv b3 2 u₂ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [Fin.sum_univ_three]
      linarith
    have hcs_d : ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ * ‖dirDeriv b3 j u₂ x‖ ≤ n1 x * n2 x := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => ‖dirDeriv b3 j u₁ x‖) (fun j => ‖dirDeriv b3 j u₂ x‖)
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp (by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hsq)
    exact hg_sum.trans (mul_le_mul_of_nonneg_left hcs_d hMμ_nn)
  have hint_real : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) volume :=
    fun {f} hf => by
      simpa [Complex.ofReal_re] using
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hcs_int : ∫ x in boxSetND b3 L, n1 x * n2 x ≤
      Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
    set A := ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2
    set B := ∫ x in boxSetND b3 L, n1 x * n2 x
    set C := ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2
    have hAnn : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBnn : 0 ≤ B := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCnn : 0 ≤ C := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA_eq : A = ∫ x in boxSetND b3 L, n1 x ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hC_eq : C = ∫ x in boxSetND b3 L, n2 x ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, (t * n1 x + n2 x) ^ 2 :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
      have hexp : (fun x => (t * n1 x + n2 x) ^ 2) =
          fun x => (t ^ 2 * n1 x ^ 2 + (2 * t) * (n1 x * n2 x)) + n2 x ^ 2 := by funext x; ring
      have hi_1 : IntegrableOn (fun x => t ^ 2 * n1 x ^ 2) (boxSetND b3 L) volume :=
        hint_real (continuous_const.mul (hn1_c.pow 2))
      have hi_2 : IntegrableOn (fun x => (2 * t) * (n1 x * n2 x)) (boxSetND b3 L) volume :=
        hint_real (continuous_const.mul (hn1_c.mul hn2_c))
      have hi_12 : IntegrableOn (fun x => t ^ 2 * n1 x ^ 2 + (2 * t) * (n1 x * n2 x))
          (boxSetND b3 L) volume := hi_1.add hi_2
      have hi_3 : IntegrableOn (fun x => n2 x ^ 2) (boxSetND b3 L) volume :=
        hint_real (hn2_c.pow 2)
      rw [hexp, integral_add hi_12 hi_3, integral_add hi_1 hi_2,
        integral_const_mul, integral_const_mul, ← hA_eq, ← hC_eq] at hnn
      linarith
    have hB2 : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hne
          have := hq (-(C + 1) / (2 * B))
          rw [hA0, zero_mul, zero_add] at this
          have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
          linarith
        simp [hA0, hB0]
      · have hAp : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
        have := hq (-B / A)
        have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
          field_simp [hA0]; ring
        nlinarith only [mul_nonneg hAp.le this, hsimp]
    exact (sq_le_sq₀ hBnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      (by rw [mul_pow, Real.sq_sqrt hAnn, Real.sq_sqrt hCnn]; exact hB2)
  have hnorm_le : ‖∫ x in boxSetND b3 L, ((c x - mollify3D h c x : ℝ) : ℂ) * g x‖ ≤
      E * ∫ x in boxSetND b3 L, n1 x * n2 x := by
    calc ‖∫ x in boxSetND b3 L, ((c x - mollify3D h c x : ℝ) : ℂ) * g x‖
        ≤ ∫ x in boxSetND b3 L, ‖((c x - mollify3D h c x : ℝ) : ℂ) * g x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, E * (n1 x * n2 x) := by
          refine setIntegral_mono_on
            ((integrableOn_boxSetND_of_continuous b3 L
              ((Complex.continuous_ofReal.comp (hc_c.sub hm_c)).mul hg_c)).norm)
            (hint_real (continuous_const.mul (hn1_c.mul hn2_c)))
            (measurableSet_boxSetND b3 L) fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          have hhol_x := abs_mollify3D_sub_le_holder hh hα hLc hc_c.aestronglyMeasurable hhol x
          calc |mollify3D h c x - c x| * ‖g x‖
              ≤ (L_c * (Real.sqrt 3 * h) ^ α) * (M_μ * (n1 x * n2 x)) :=
                mul_le_mul hhol_x (hgx_le x) (norm_nonneg _) (by positivity)
            _ = E * (n1 x * n2 x) := by dsimp only [E]; ring
      _ = E * ∫ x in boxSetND b3 L, n1 x * n2 x := integral_const_mul _ _
  calc _ ≤ E * ∫ x in boxSetND b3 L, n1 x * n2 x := hnorm_le
    _ ≤ E * (Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_int hE
    _ = M_μ * L_c * (Real.sqrt 3 * h) ^ α *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
        dsimp only [E]; ring

/-- **Unified Explicit Closed-Form Rough `C^{0,α}` Curved 3D CTA Stability Rate:**
for ANY positive stability schedule `Φ > 0` (covering both standard `Φ = log(1/δ)` and curved
DKSU double-logarithmic `Φ = log log(1/δ)` rates) and ANY `C^{0,α}` conformal factors `c₁, c₂`
(zero differentiability required), balancing mollification at `h = Φ^{-θ / (α + β)}` yields
`‖c₁ - c₂‖_{L²(Q_L)} ≤ (2 L^{3/2} L_c (√3)^α + C₀) · Φ^{-(α θ / (α + β))}`! -/
theorem rough_cta_curved_anisotropic_stability_3D {L α β θ L_c C₀ Φ : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hLc : 0 ≤ L_c) (hC₀ : 0 ≤ C₀)
    (hΦ : 0 < Φ) {c₁ c₂ : R3 → ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hhol₁ : ∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α)
    (hstab_moll : ∀ h > 0,
      Real.sqrt (∫ x in boxSetND b3 L, (mollify3D h c₁ x - mollify3D h c₂ x) ^ 2) ≤
        C₀ * h ^ (-β) * Φ ^ (-θ)) :
    Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
      (2 * L ^ (3 / 2 : ℝ) * L_c * (Real.sqrt 3) ^ α + C₀) *
        Φ ^ (-(α * θ / (α + β))) := by
  have hlog_eq : Real.log (1 / Real.exp (-Φ)) = Φ := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hlog_pos : 0 < Real.log (1 / Real.exp (-Φ)) := by rwa [hlog_eq]
  have hres := caro_garcia_reyes_explicit_rough_stability_3D (δ := Real.exp (-Φ))
    hL hα hβ hθ hLc hC₀ hlog_pos hc₁ hc₂ hhol₁ hhol₂
    (fun h hh => by rw [hlog_eq]; exact hstab_moll h hh)
  rwa [hlog_eq] at hres

/-- Passing `h → 0⁺` from mollified uniqueness (`mollify3D h c₁ = mollify3D h c₂` on `Q_L` for
all small `0 < h < h₀`) to exact pointwise uniqueness `c₁ = c₂` on `Q_L` for `C^{0,α}` `c₁, c₂`. -/
theorem rough_cta_curved_anisotropic_uniqueness_of_mollified_3D {L α L_c h₀ : ℝ}
    (hα : 0 < α) (hLc : 0 ≤ L_c) (hh₀ : 0 < h₀)
    {c₁ c₂ : R3 → ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hhol₁ : ∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α)
    (hmoll : ∀ h, 0 < h → h < h₀ → ∀ x ∈ boxSetND b3 L, mollify3D h c₁ x = mollify3D h c₂ x) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := fun x hx => by
  by_contra hne
  have hpos : 0 < |c₁ x - c₂ x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set M : ℝ := max (2 * L_c * (Real.sqrt 3) ^ α) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε : ℝ := |c₁ x - c₂ x| / (4 * M)
  have hε : 0 < ε := by positivity
  set h : ℝ := min (h₀ / 2) (ε ^ (1 / α))
  have hh : 0 < h := lt_min (by positivity) (Real.rpow_pos_of_pos hε _)
  have hh_lt : h < h₀ := (min_le_left _ _).trans_lt (by linarith)
  have hh_α : h ^ α ≤ ε := by
    calc h ^ α ≤ (ε ^ (1 / α)) ^ α := Real.rpow_le_rpow hh.le (min_le_right _ _) hα.le
      _ = ε ^ ((1 / α) * α) := (Real.rpow_mul hε.le _ _).symm
      _ = ε ^ (1 : ℝ) := by rw [one_div_mul_cancel hα.ne']
      _ = ε := Real.rpow_one ε
  have h1 := abs_mollify3D_sub_le_holder hh hα hLc hc₁.aestronglyMeasurable hhol₁ x
  have h2 := abs_mollify3D_sub_le_holder hh hα hLc hc₂.aestronglyMeasurable hhol₂ x
  have heq := hmoll h hh hh_lt x hx
  have htri : |c₁ x - c₂ x| ≤ |mollify3D h c₁ x - c₁ x| + |mollify3D h c₂ x - c₂ x| := by
    have hrew : c₁ x - c₂ x = -(mollify3D h c₁ x - c₁ x) + (mollify3D h c₂ x - c₂ x) := by
      rw [heq]; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have hle : |c₁ x - c₂ x| ≤ M * ε := by
    calc |c₁ x - c₂ x| ≤ L_c * (Real.sqrt 3 * h) ^ α + L_c * (Real.sqrt 3 * h) ^ α :=
          htri.trans (add_le_add h1 h2)
      _ = (2 * L_c * (Real.sqrt 3) ^ α) * h ^ α := by
          rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le]; ring
      _ ≤ M * ε := mul_le_mul (le_max_left _ _) hh_α (by positivity) hM.le
  have hMe : M * ε = |c₁ x - c₂ x| / 4 := by dsimp only [ε]; field_simp [hM.ne']
  linarith

/-- **Full Rough `C^{0,α}` Curved 3D CTA Anisotropic Calderón Uniqueness Theorem:**
for ANY `C^{0,α}` positive bounded conformal factors `c₁, c₂` (ZERO smoothness required on `c₁, c₂`)
on a curved 3D CTA manifold `g_c = c² (dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²))` with `K ≤ 0`,
if for all small mollification scales `0 < h < h₀` the smooth mollified metrics `mollify3D h c₁`
and `mollify3D h c₂` share boundary values on `∂Q_L` and satisfy the curved DKSU small-frequency
attenuated geodesic transport condition (`|λ| < ε`, `ε² D² ≤ 2`), then **`c₁ x = c₂ x` for EVERY
`x ∈ Q_L`**! -/
theorem rough_cta_curved_anisotropic_uniqueness_3D {L D ε α L_c c_min C_max h₀ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hεD : ε ^ 2 * D ^ 2 ≤ 2)
    (hα : 0 < α) (hLc : 0 ≤ L_c) (hc_min : 0 < c_min) (hh₀ : 0 < h₀)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {c₁ c₂ : R3 → ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hbnd₁ : ∀ z : R3, c_min ≤ c₁ z ∧ c₁ z ≤ C_max)
    (hbnd₂ : ∀ z : R3, c_min ≤ c₂ z ∧ c₂ z ≤ C_max)
    (hhol₁ : ∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α)
    (hbdry_moll : ∀ h, 0 < h → h < h₀ → ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      mollify3D h c₁ (boxPoint b3 j (L / 2) y) = mollify3D h c₂ (boxPoint b3 j (L / 2) y) ∧
      mollify3D h c₁ (boxPoint b3 j (-L / 2) y) = mollify3D h c₂ (boxPoint b3 j (-L / 2) y))
    (hpot_trans_moll : ∀ h, 0 < h → h < h₀ → ∀ lam : ℝ, |lam| < ε →
      (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
        smNormSq L μ (vfV u_re) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
        smNormSq L μ u_re ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
        ∀ p : R3, vfX μ u_re p + lam * u_re p =
          -(partialFourierX0 L (fun x =>
            ctaPotential μ (mollify3D h c₁) x - ctaPotential μ (mollify3D h c₂) x) lam
            (xy2 p)).re) ∧
      (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
        smNormSq L μ (vfV u_im) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
        smNormSq L μ u_im ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
        ∀ p : R3, vfX μ u_im p + lam * u_im p =
          -(partialFourierX0 L (fun x =>
            ctaPotential μ (mollify3D h c₁) x - ctaPotential μ (mollify3D h c₂) x) lam
            (xy2 p)).im)) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  set C_c : ℝ := max |c_min| |C_max|
  have hCc : 0 ≤ C_c := le_trans (abs_nonneg c_min) (le_max_left _ _)
  have habs : ∀ {c : R3 → ℝ}, (∀ z, c_min ≤ c z ∧ c z ≤ C_max) → ∀ z, |c z| ≤ C_c :=
    fun hb z => abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c_min).trans (hb z).1),
        (hb z).2.trans ((le_abs_self C_max).trans (le_max_right _ _))⟩
  have hmoll_eq : ∀ h, 0 < h → h < h₀ → ∀ x ∈ boxSetND b3 L,
      mollify3D h c₁ x = mollify3D h c₂ x := fun h hh hh_lt => by
    have hm1 := (contDiff_mollify3D_two hh hCc hc₁.aestronglyMeasurable (habs hbnd₁)).1
    have hm2 := (contDiff_mollify3D_two hh hCc hc₂.aestronglyMeasurable (habs hbnd₂)).1
    have hp1 : ∀ x, 0 < mollify3D h c₁ x := fun x =>
      lt_of_lt_of_le hc_min (mollify3D_bounds hh hc₁.aestronglyMeasurable hbnd₁ x).1
    have hp2 : ∀ x, 0 < mollify3D h c₂ x := fun x =>
      lt_of_lt_of_le hc_min (mollify3D_bounds hh hc₂.aestronglyMeasurable hbnd₂ x).1
    exact dksu_curved_anisotropic_calderon_3D_uniqueness hL hε hεD hμ hK hm1 hm2 hp1 hp2
      (hbdry_moll h hh hh_lt) (hpot_trans_moll h hh hh_lt)
  exact rough_cta_curved_anisotropic_uniqueness_of_mollified_3D hα hLc hh₀ hc₁ hc₂ hhol₁ hhol₂
    hmoll_eq

end RoughCTACurvedAnisotropicRecovery

/-! ## Section 3: Kohn–Vogelius piecewise real-analytic 3D anisotropic jump uniqueness -/

section KohnVogeliusAnisoJumpUniqueness

/-- Piecewise discontinuous anisotropic jump conductivity `(1 + c · 1_D) · A_bg` (zero smoothness
across the inclusion interface `∂D`). -/
noncomputable def anisoJumpCond (A_bg : AnisoMatR 3) (c : ℝ) (D : Set R3) : AnisoMatR 3 :=
  fun x => (1 + D.indicator (fun _ => c) x) • A_bg x

/-- Uniform ellipticity preservation for anisotropic jump conductivities `(1 + c · 1_D) · A_bg`
whenever `1 + c > 0` (`c > -1`): exact constants `min(1, 1 + c) c_min` and `max(1, 1 + c) C_max`. -/
theorem isAnisoElliptic_anisoJumpCond {c_min C_max c : ℝ} (hc_min : 0 < c_min) (hc : -1 < c)
    {A_bg : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A_bg) (D : Set R3) :
    IsAnisoElliptic (min 1 (1 + c) * c_min) (max 1 (1 + c) * C_max) (anisoJumpCond A_bg c D) := by
  intro x
  set s : ℝ := 1 + D.indicator (fun _ => c) x
  have hs_bounds : min 1 (1 + c) ≤ s ∧ s ≤ max 1 (1 + c) := by
    dsimp only [s]
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rw [Set.indicator_of_notMem hxD, add_zero]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_min zero_lt_one (by linarith)) hs_bounds.1
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [anisoJumpCond, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have hsym := congrFun (congrFun (hE x).1 i) j
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]
  · have hquad : dotProduct v ((anisoJumpCond A_bg c D x).mulVec v) =
        s * dotProduct v ((A_bg x).mulVec v) := by
      simp only [anisoJumpCond, s, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad]
    have hEv := (hE x).2 v
    have hsum_nn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq_nn : 0 ≤ dotProduct v ((A_bg x).mulVec v) :=
      le_trans (mul_nonneg hc_min.le hsum_nn) hEv.1
    constructor
    · calc min 1 (1 + c) * c_min * ∑ i : Fin 3, v i ^ 2
          = min 1 (1 + c) * (c_min * ∑ i : Fin 3, v i ^ 2) := by ring
        _ ≤ s * dotProduct v ((A_bg x).mulVec v) :=
            mul_le_mul hs_bounds.1 hEv.1 (mul_nonneg hc_min.le hsum_nn) hs_pos.le
    · calc s * dotProduct v ((A_bg x).mulVec v)
          ≤ max 1 (1 + c) * (C_max * ∑ i : Fin 3, v i ^ 2) :=
            mul_le_mul hs_bounds.2 hEv.2 hq_nn (le_trans zero_le_one (le_max_left _ _))
        _ = max 1 (1 + c) * C_max * ∑ i : Fin 3, v i ^ 2 := by ring

private lemma volume_boxSetND_lt_top {L : ℝ} (hL : 0 < L) : volume (boxSetND b3 L) < ⊤ := by
  have hsub : boxSetND b3 L ⊆ Metric.closedBall (0 : R3) (2 * L) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
        have hk := hx k
        have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
        rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
      have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
      have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
      nlinarith only [h0, h1, h2, hL]
    exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private lemma gradVec_eq_fderiv_b3 (u : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec u x j = fderiv ℝ u x (b3 j) := by
  simp [gradVec, b3, EuclideanSpace.basisFun_apply]

/-- **Exact Anisotropic Jump Alessandrini Identity (`A_k = (1 + c_k · 1_{D_k}) · A_bg`):**
for any measurable inclusions `D₁, D₂ ⊆ Q_L`, symmetric bounded measurable `A_bg`, and `C¹` real
test fields `u₁, u₂`, the weak anisotropic bilinear energy difference equals
`c₁ · anisoWeakEnergy D₁ A_bg u₁ u₂ - c₂ · anisoWeakEnergy D₂ A_bg u₁ u₂`. -/
theorem aniso_jump_alessandrini_identity_3D {L C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
    {A_bg : AnisoMatR 3}
    (hA_sym : ∀ x : R3, (A_bg x).IsSymm)
    (hA_m : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A_bg x i j)
      (volume.restrict (boxSetND b3 L)))
    (hA_b : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A_bg x i j| ≤ C₀)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    {u₁ u₂ : R3 → ℝ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) :
    anisoWeakBilin L (anisoJumpCond A_bg c₁ D₁) u₁ u₂ -
        anisoWeakBilin L (anisoJumpCond A_bg c₂ D₂) u₂ u₁ =
      c₁ * anisoWeakEnergy D₁ A_bg u₁ u₂ - c₂ * anisoWeakEnergy D₂ A_bg u₁ u₂ := by
  let q : R3 → ℝ := fun x => dotProduct (gradVec u₁ x) ((A_bg x).mulVec (gradVec u₂ x))
  have hsym_pt : ∀ x : R3,
      dotProduct (gradVec u₂ x) ((A_bg x).mulVec (gradVec u₁ x)) = q x := fun x => by
    dsimp only [q]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs := congrFun (congrFun (hA_sym x) i) j
    simp only [Matrix.transpose_apply] at hs
    rw [hs]; ring
  have hg_c : ∀ i j : Fin 3, Continuous (fun x => gradVec u₁ x i * gradVec u₂ x j) := fun i j =>
    (continuous_gradVec_coord hu₁ i).mul (continuous_gradVec_coord hu₂ j)
  have hq_m : AEStronglyMeasurable q (volume.restrict (boxSetND b3 L)) := by
    have heq : q = fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        A_bg x i j * (gradVec u₁ x i * gradVec u₂ x j) := by
      funext x; dsimp only [q]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (hA_m i j).mul (hg_c i j).aestronglyMeasurable
  have hbound_c : Continuous (fun x : R3 =>
      C₀ * ∑ i : Fin 3, ∑ j : Fin 3, |gradVec u₁ x i * gradVec u₂ x j|) := by
    have h1 := hg_c; fun_prop
  have hbound_int : IntegrableOn (fun x : R3 =>
      C₀ * ∑ i : Fin 3, ∑ j : Fin 3, |gradVec u₁ x i * gradVec u₂ x j|)
      (boxSetND b3 L) volume := by
    simpa [Complex.ofReal_re] using
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hbound_c)).re
  have hq_int : IntegrableOn q (boxSetND b3 L) volume := by
    refine hbound_int.mono' hq_m ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    rw [Real.norm_eq_abs]
    have hq_eq : q x = ∑ i : Fin 3, ∑ j : Fin 3,
        A_bg x i j * (gradVec u₁ x i * gradVec u₂ x j) := by
      dsimp only [q]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq_eq, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA_b x hx i j) (abs_nonneg _)
  have hint_j : ∀ (c : ℝ) (D : Set R3), MeasurableSet D →
      IntegrableOn (fun x => (1 + D.indicator (fun _ => c) x) * q x) (boxSetND b3 L) volume :=
    fun c D hD => by
      have heq : (fun x => (1 + D.indicator (fun _ => c) x) * q x) =
          fun x => q x + c * D.indicator q x := by
        funext x; by_cases hx : x ∈ D <;> simp [hx]; ring
      rw [heq]; exact hq_int.add ((hq_int.indicator hD).const_mul c)
  have h1_eq : anisoWeakBilin L (anisoJumpCond A_bg c₁ D₁) u₁ u₂ =
      ∫ x in boxSetND b3 L, (1 + D₁.indicator (fun _ => c₁) x) * q x := by
    unfold anisoWeakBilin anisoWeakEnergy anisoJumpCond
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, q]
  have h2_eq : anisoWeakBilin L (anisoJumpCond A_bg c₂ D₂) u₂ u₁ =
      ∫ x in boxSetND b3 L, (1 + D₂.indicator (fun _ => c₂) x) * q x := by
    unfold anisoWeakBilin anisoWeakEnergy anisoJumpCond
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hsym_pt x]
  rw [h1_eq, h2_eq, ← integral_sub (hint_j c₁ D₁ hD₁) (hint_j c₂ D₂ hD₂)]
  have hcongr : ∫ x in boxSetND b3 L,
        ((1 + D₁.indicator (fun _ => c₁) x) * q x - (1 + D₂.indicator (fun _ => c₂) x) * q x) =
      ∫ x in boxSetND b3 L, (c₁ * D₁.indicator q x - c₂ * D₂.indicator q x) := by
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    by_cases h1 : x ∈ D₁ <;> by_cases h2 : x ∈ D₂ <;> simp [h1, h2] <;> ring
  rw [hcongr,
    integral_sub ((hq_int.indicator hD₁).const_mul c₁) ((hq_int.indicator hD₂).const_mul c₂),
    integral_const_mul, integral_const_mul, setIntegral_indicator hD₁, setIntegral_indicator hD₂,
    Set.inter_eq_right.mpr hD₁sub, Set.inter_eq_right.mpr hD₂sub]
  rfl

/-- **Anisotropic Jump-Amplitude & Nested-Inclusion Uniqueness (`A_k = (1 + c_k 1_{D_k}) A_bg`):**
for ANY uniformly elliptic measurable background `A_bg`, testing the coordinate linear function
`u(x) = x 0` (`(∇u)ᵀ A_bg (∇u) = A_bg x 0 0 ≥ c_min > 0`) yields:
1. If `D₁ = D₂` has positive measure and equal weak energies on `u`, then `c₁ = c₂`.
2. If `c₁ = c₂ ≠ 0`, `D₂ ⊆ D₁`, and equal weak energies on `u`, then `volume (D₁ \ D₂) = 0`. -/
theorem aniso_jump_amplitude_and_nested_uniqueness_3D {L c_min C_max C₀ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hC₀ : 0 ≤ C₀)
    {A_bg : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A_bg)
    (hA_m : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A_bg x i j)
      (volume.restrict (boxSetND b3 L)))
    (hA_b : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A_bg x i j| ≤ C₀)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (heq : anisoWeakBilin L (anisoJumpCond A_bg c₁ D₁) (fun x => x 0) (fun x => x 0) =
      anisoWeakBilin L (anisoJumpCond A_bg c₂ D₂) (fun x => x 0) (fun x => x 0)) :
    (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
    (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0) := by
  have hu : ContDiff ℝ 1 (fun x : R3 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top
  have hdiff := aniso_jump_alessandrini_identity_3D (c₁ := c₁) (c₂ := c₂) hC₀
    (fun x => (hE x).1) hA_m hA_b hD₁ hD₂ hD₁sub hD₂sub hu hu
  rw [heq, sub_self] at hdiff
  have hbal : c₁ * anisoWeakEnergy D₁ A_bg (fun x => x 0) (fun x => x 0) =
      c₂ * anisoWeakEnergy D₂ A_bg (fun x => x 0) (fun x => x 0) := by linarith
  have hgrad0 : ∀ x : R3, gradVec (fun y : R3 => y 0) x = Pi.single 0 (1 : ℝ) := fun x => by
    ext j
    have hfd : fderiv ℝ (fun y : R3 => y 0) x = EuclideanSpace.proj (0 : Fin 3) :=
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).fderiv
    rw [gradVec_eq_fderiv_b3, hfd]
    match j with
    | 0 => simp [b3, EuclideanSpace.basisFun_apply]
    | 1 => simp [b3, EuclideanSpace.basisFun_apply]
    | 2 => simp [b3, EuclideanSpace.basisFun_apply]
  have hA00_ge : ∀ x : R3, c_min ≤ dotProduct (gradVec (fun y : R3 => y 0) x)
      ((A_bg x).mulVec (gradVec (fun y : R3 => y 0) x)) := fun x => by
    have h1 := ((hE x).2 (gradVec (fun y : R3 => y 0) x)).1
    have hsum : ∑ i : Fin 3, (gradVec (fun y : R3 => y 0) x i) ^ 2 = 1 := by
      rw [hgrad0 x, Fin.sum_univ_three]; simp
    rw [hsum, mul_one] at h1; exact h1
  have hfin_box : volume (boxSetND b3 L) < ⊤ := volume_boxSetND_lt_top hL
  have hq_eq : ∀ x : R3, dotProduct (gradVec (fun y : R3 => y 0) x)
      ((A_bg x).mulVec (gradVec (fun y : R3 => y 0) x)) = A_bg x 0 0 := fun x => by
    rw [hgrad0 x]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hq_int : IntegrableOn (fun x => dotProduct (gradVec (fun y : R3 => y 0) x)
      ((A_bg x).mulVec (gradVec (fun y : R3 => y 0) x))) (boxSetND b3 L) volume := by
    simp_rw [hq_eq]
    refine (integrableOn_const (C := C₀) (hs := hfin_box.ne) (hC := by finiteness)).mono'
      (hA_m 0 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    rw [Real.norm_eq_abs]; exact hA_b x hx 0 0
  have hlb : ∀ {S : Set R3}, MeasurableSet S → S ⊆ boxSetND b3 L →
      c_min * (volume S).toReal ≤ anisoWeakEnergy S A_bg (fun x => x 0) (fun x => x 0) :=
    fun {S} hS hSsub => by
      have hfinS : volume S < ⊤ := (measure_mono hSsub).trans_lt hfin_box
      have hconst : ∫ _x in S, c_min = c_min * (volume S).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := hfinS.ne) (hC := by finiteness))
        (hq_int.mono_set hSsub) hS fun x _ => hA00_ge x
  refine ⟨fun hD hpos => ?_, fun hc hc0 hsub => ?_⟩
  · rw [hD] at hbal hpos
    have hEpos : 0 < anisoWeakEnergy D₂ A_bg (fun x => x 0) (fun x => x 0) :=
      lt_of_lt_of_le (mul_pos hc_min hpos) (hlb hD₂ hD₂sub)
    exact mul_right_cancel₀ hEpos.ne' hbal
  · rw [hc] at hbal
    have heqE : anisoWeakEnergy D₁ A_bg (fun x => x 0) (fun x => x 0) =
        anisoWeakEnergy D₂ A_bg (fun x => x 0) (fun x => x 0) :=
      mul_left_cancel₀ (hc ▸ hc0) hbal
    have hsplit : anisoWeakEnergy D₁ A_bg (fun x => x 0) (fun x => x 0) =
        anisoWeakEnergy D₂ A_bg (fun x => x 0) (fun x => x 0) +
        anisoWeakEnergy (D₁ \ D₂) A_bg (fun x => x 0) (fun x => x 0) := by
      unfold anisoWeakEnergy
      rw [← setIntegral_union disjoint_sdiff_self_right (hD₁.diff hD₂)
        (hq_int.mono_set hD₂sub) (hq_int.mono_set (Set.sdiff_subset.trans hD₁sub)),
        Set.union_sdiff_cancel hsub]
    have hsdiff0 : anisoWeakEnergy (D₁ \ D₂) A_bg (fun x => x 0) (fun x => x 0) = 0 := by linarith
    have hvol_le := hlb (hD₁.diff hD₂) (Set.sdiff_subset.trans hD₁sub)
    rw [hsdiff0] at hvol_le
    have hvol0 : (volume (D₁ \ D₂)).toReal = 0 :=
      le_antisymm (by nlinarith only [hvol_le, hc_min]) ENNReal.toReal_nonneg
    have hfin_d : volume (D₁ \ D₂) < ⊤ :=
      (measure_mono (Set.sdiff_subset.trans hD₁sub)).trans_lt hfin_box
    exact (ENNReal.toReal_eq_zero_iff _).mp hvol0 |>.resolve_right hfin_d.ne

/-- **Anisotropic Singular Green-Function `Ω(1 / ε)` Ball Blowup (`A_bg ≥ c_min I`):**
if `‖ν‖ = 1`, `z_ε = x* + ε ν`, and `closedBall (x* - (2 ε) ν) ε ⊆ D₁`, then
`anisoWeakEnergy D₁ A_bg G_{z_ε} G_{z_ε} ≥ c_min · (π / 192) · ε⁻¹`. -/
theorem aniso_greenHarmonic3D_ball_blowup_3D {c_min C_max ε : ℝ}
    (hc_min : 0 < c_min) (hε : 0 < ε) {A_bg : AnisoMatR 3}
    (hE : IsAnisoElliptic c_min C_max A_bg)
    {x_star ν : R3} (hν : ‖ν‖ = 1) {D₁ : Set R3} (hD₁ : MeasurableSet D₁)
    (hball : Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁)
    (hint_g : IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume)
    (hint_A : IntegrableOn (fun x => dotProduct
      (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
      ((A_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₁ volume) :
    c_min * (Real.pi / 192) * ε⁻¹ ≤
      anisoWeakEnergy D₁ A_bg (greenHarmonic3D (x_star + ε • ν))
        (greenHarmonic3D (x_star + ε • ν)) := by
  have h1 := greenHarmonic3D_ball_blowup_3D hν hε hD₁ hball hint_g
  have h2 : c_min * ∫ x in D₁, ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2 ≤
      anisoWeakEnergy D₁ A_bg (greenHarmonic3D (x_star + ε • ν))
        (greenHarmonic3D (x_star + ε • ν)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_g.const_mul c_min) hint_A hD₁ fun x _ => ?_
    have he := ((hE x).2 (gradVec (greenHarmonic3D (x_star + ε • ν)) x)).1
    simp_rw [gradVec_eq_fderiv_b3] at he
    exact he
  have h3 : c_min * ((Real.pi / 192) * ε⁻¹) ≤
      c_min * ∫ x in D₁, ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hc_min.le
  linarith [h3.trans h2]

/-- **Anisotropic Uniform `O(1)` Green-Function Bound Away from the Pole (`A_bg ≤ C_max I`):**
if `D₂ ⊆ Q_L` stays at distance `≥ d₀ > 0` from `x*`, then for `0 < ε ≤ d₀ / 2`,
`anisoWeakEnergy D₂ A_bg G_{x* + ε ν} G_{x* + ε ν} ≤ C_max · L³ (2 / d₀)⁴`. -/
theorem aniso_greenHarmonic3D_away_bound_3D {L c_min C_max d₀ ε : ℝ}
    (hL : 0 < L) (hC_max : 0 ≤ C_max) (hd₀ : 0 < d₀) (hε : 0 < ε) (hε_le : ε ≤ d₀ / 2)
    {A_bg : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A_bg)
    {x_star ν : R3} (hν : ‖ν‖ = 1) {D₂ : Set R3} (hD₂ : MeasurableSet D₂)
    (hD₂sub : D₂ ⊆ boxSetND b3 L) (hsep : ∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖)
    (hint_g : IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume)
    (hint_A : IntegrableOn (fun x => dotProduct
      (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
      ((A_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₂ volume) :
    anisoWeakEnergy D₂ A_bg (greenHarmonic3D (x_star + ε • ν))
        (greenHarmonic3D (x_star + ε • ν)) ≤
      C_max * (L ^ 3 * (2 / d₀) ^ 4) := by
  have h1 := greenHarmonic3D_away_bound_3D hL hd₀ hε hε_le hν hD₂ hD₂sub hsep hint_g
  have h2 : anisoWeakEnergy D₂ A_bg (greenHarmonic3D (x_star + ε • ν))
        (greenHarmonic3D (x_star + ε • ν)) ≤
      C_max * ∫ x in D₂, ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_A (hint_g.const_mul C_max) hD₂ fun x _ => ?_
    have he := ((hE x).2 (gradVec (greenHarmonic3D (x_star + ε • ν)) x)).2
    simp_rw [gradVec_eq_fderiv_b3] at he
    exact he
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hC_max)

/-- **Anisotropic Isakov Exposed-Point Discontinuous Inclusion Uniqueness Theorem:**
for ANY uniformly elliptic anisotropic background `A_bg`, if the anisotropic Green-function jump
energy discrepancy `|anisoWeakEnergy D₁ A_bg G G - anisoWeakEnergy D₂ A_bg G G|` (`G = G_{z_ε}`)
stays uniformly bounded by `M` as `z_ε = x* + ε ν → x*`, then `D₁` CANNOT have interior balls
`closedBall (x* - (2 ε) ν) ε ⊆ D₁` touching `x*` at positive distance `d₀ > 0` from `D₂`. -/
theorem aniso_isakov_exposed_inclusion_uniqueness_3D {L c_min C_max d₀ ε₀ M : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hC_max : 0 ≤ C_max)
    (hd₀ : 0 < d₀) (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    {A_bg : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A_bg)
    {x_star ν : R3} (hν : ‖ν‖ = 1)
    {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (hsep : ∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖)
    (hball : ∀ ε, 0 < ε → ε < ε₀ → Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁)
    (hint_g₁ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume)
    (hint_g₂ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume)
    (hint_A₁ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
      (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
      ((A_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₁ volume)
    (hint_A₂ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
      (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
      ((A_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₂ volume)
    (hbd : ∀ ε, 0 < ε → ε < ε₀ →
      |anisoWeakEnergy D₁ A_bg (greenHarmonic3D (x_star + ε • ν))
          (greenHarmonic3D (x_star + ε • ν)) -
        anisoWeakEnergy D₂ A_bg (greenHarmonic3D (x_star + ε • ν))
          (greenHarmonic3D (x_star + ε • ν))| ≤ M) :
    False := by
  set B_tot : ℝ := (M + C_max * (L ^ 3 * (2 / d₀) ^ 4) + 1) / c_min
  have hB_pos : 0 < B_tot := by dsimp only [B_tot]; positivity
  set ε : ℝ := min (min (ε₀ / 2) (d₀ / 2)) (Real.pi / (192 * B_tot))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by positivity) (by positivity)) (div_pos Real.pi_pos (by positivity))
  have hε_lt : ε < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hε_d : ε ≤ d₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_B : ε ≤ Real.pi / (192 * B_tot) := min_le_right _ _
  have hlow := aniso_greenHarmonic3D_ball_blowup_3D hc_min hε_pos hE hν hD₁
    (hball ε hε_pos hε_lt) (hint_g₁ ε hε_pos hε_lt) (hint_A₁ ε hε_pos hε_lt)
  have hup := aniso_greenHarmonic3D_away_bound_3D hL hC_max hd₀ hε_pos hε_d hE hν hD₂ hD₂sub
    hsep (hint_g₂ ε hε_pos hε_lt) (hint_A₂ ε hε_pos hε_lt)
  have hdiff := (abs_le.mp (hbd ε hε_pos hε_lt)).2
  have hblow : B_tot ≤ (Real.pi / 192) * ε⁻¹ := by
    have h1 : 192 * B_tot * ε ≤ Real.pi := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 192 * B_tot)).mp hε_B
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hε_pos]
    linarith
  have hcmB : c_min * B_tot = M + C_max * (L ^ 3 * (2 / d₀) ^ 4) + 1 := by
    dsimp only [B_tot]; field_simp [hc_min.ne']
  have hcm_blow : M + C_max * (L ^ 3 * (2 / d₀) ^ 4) + 1 ≤ c_min * (Real.pi / 192) * ε⁻¹ := by
    calc M + C_max * (L ^ 3 * (2 / d₀) ^ 4) + 1 = c_min * B_tot := hcmB.symm
      _ ≤ c_min * ((Real.pi / 192) * ε⁻¹) := mul_le_mul_of_nonneg_left hblow hc_min.le
      _ = c_min * (Real.pi / 192) * ε⁻¹ := by ring
  linarith

/-- **Kohn–Vogelius (1985) Piecewise Real-Analytic 3D Anisotropic Metric + Jump Uniqueness:**
combines two-stage recovery for piecewise real-analytic 3D anisotropic conductivities with a
discontinuous inclusion jump:
1. **Exterior real-analytic layer (`U`):** from equal anisotropic DtN maps on `Q_L` in boundary
   normal gauge on `B(p₀, r_g) ⊆ U`, `A₁_bg x = A₂_bg x` identically on the entire preconnected
   exterior component `U` (`real_analytic_anisotropic_calderon_bdryNormal_3D`).
2. **Interior discontinuous jump (`(1 + c_k 1_{D_k}) · A₁_bg`):** on `Q_L`, equal weak bilinear
   energy on `u(x) = x 0` forces `c₁ = c₂` (for identical positive-measure `D₁ = D₂`) and
   `volume (D₁ \ D₂) = 0` (for nested `D₂ ⊆ D₁` with `c₁ = c₂ ≠ 0`), while no exposed point `x*`
   of `D₁ \ D₂` can coexist with uniformly bounded singular Green-function jump energy. -/
theorem kohn_vogelius_piecewise_analytic_aniso_3D {L c_min C_max C₀ r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hC_max : 0 ≤ C_max) (hC₀ : 0 ≤ C₀) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁_bg A₂_bg : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁_bg x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂_bg x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁_bg x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂_bg x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁_bg) (hE₂ : IsAnisoElliptic c_min C_max A₂_bg)
    (hA₁_b : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₁_bg x i j| ≤ C₀)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁_bg)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂_bg)
    (hdtn : HasEqualAnisoDtN L A₁_bg A₂_bg)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (heq_jump : anisoWeakBilin L (anisoJumpCond A₁_bg c₁ D₁) (fun x => x 0) (fun x => x 0) =
      anisoWeakBilin L (anisoJumpCond A₁_bg c₂ D₂) (fun x => x 0) (fun x => x 0)) :
    (∀ x ∈ U, A₁_bg x = A₂_bg x) ∧
    (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
    (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0) ∧
    (∀ {d₀ ε₀ M : ℝ}, 0 < d₀ → 0 < ε₀ → 0 ≤ M → ∀ {x_star ν : R3}, ‖ν‖ = 1 →
      (∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖) →
      (∀ ε, 0 < ε → ε < ε₀ → Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ →
        |anisoWeakEnergy D₁ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν)) -
          anisoWeakEnergy D₂ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν))| ≤ M) →
      False) := by
  have hbg := real_analytic_anisotropic_calderon_bdryNormal_3D hL hc_min hr_g hU_conn hx0 hx1
    hball_sub hA₁_sm hA₂_sm hA₁_an hA₂_an hE₁ hE₂ hBNG₁ hBNG₂ hdtn
  have hA₁_m : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A₁_bg x i j)
      (volume.restrict (boxSetND b3 L)) := fun i j => (hA₁_sm i j).continuous.aestronglyMeasurable
  have hj := aniso_jump_amplitude_and_nested_uniqueness_3D hL hc_min hC₀ hE₁ hA₁_m hA₁_b
    hD₁ hD₂ hD₁sub hD₂sub heq_jump
  refine ⟨hbg, hj.1, hj.2, ?_⟩
  intro d₀ ε₀ M hd₀ hε₀ hM x_star ν hν hsep hball hg1 hg2 hA1 hA2 hbd
  exact aniso_isakov_exposed_inclusion_uniqueness_3D hL hc_min hC_max hd₀ hε₀ hM hE₁ hν
    hD₁ hD₂ hD₂sub hsep hball hg1 hg2 hA1 hA2 hbd

end KohnVogeliusAnisoJumpUniqueness

/-! ## Section 4: Capstone -/

/-- **ROUGH 3D ANISOTROPIC CALDERÓN INVERSE CONDUCTIVITY CAPSTONE (AH36):**
bundles all three provable rough 3D anisotropic regimes with 100% explicit closed-form constants
and zero existential parameters:
1. **Zero-smoothness `C^{0,α}` 3D anisotropic boundary value determination** in boundary normal
   gauge (`rough_holder_aniso_bdry_determination_3D`, `rough_holder_aniso_bdry_energy_asymp_3D`),
2. **Explicit closed-form `C^{0,α}` curved 3D CTA stability** for any schedule `Φ > 0`
   (`rough_cta_curved_anisotropic_stability_3D`),
3. **Zero-smoothness `C^{0,α}` curved 3D CTA uniqueness** under `K ≤ 0`
   (`rough_cta_curved_anisotropic_uniqueness_3D`),
4. **Kohn–Vogelius (1985) piecewise real-analytic 3D anisotropic background + discontinuous
   jump-inclusion uniqueness** (`kohn_vogelius_piecewise_analytic_aniso_3D`).

> **Honest Mathematical Scope:** General smooth (or rough `C^{0,α}` / Lipschitz) 3D anisotropic
> Calderón uniqueness up to boundary-fixing diffeomorphism *without* real-analyticity or
> CTA/product geometric structure remains an open problem. -/
theorem rough_anisotropic_calderon_3D_capstone :
    (∀ {L α c_min C_max L_A : ℝ}, 0 < L → 0 < α → α ≤ 1 → 0 < c_min → 0 ≤ L_A →
      ∀ {A₁ A₂ : AnisoMatR 3},
        (∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) →
        (∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) →
        IsAnisoElliptic c_min C_max A₁ → IsAnisoElliptic c_min C_max A₂ →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
        (A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
          A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
            A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
        (A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
          A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
            A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
        (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤
          L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
        (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
          L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
        HasEqualWeakAnisoDtN L A₁ A₂ →
        A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2))) ∧
    (∀ {L α β θ L_c C₀ Φ : ℝ}, 0 < L → 0 < α → 0 < β → 0 < θ → 0 ≤ L_c → 0 ≤ C₀ → 0 < Φ →
      ∀ {c₁ c₂ : R3 → ℝ}, Continuous c₁ → Continuous c₂ →
        (∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α) →
        (∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α) →
        (∀ h > 0, Real.sqrt (∫ x in boxSetND b3 L, (mollify3D h c₁ x - mollify3D h c₂ x) ^ 2) ≤
          C₀ * h ^ (-β) * Φ ^ (-θ)) →
        Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
          (2 * L ^ (3 / 2 : ℝ) * L_c * (Real.sqrt 3) ^ α + C₀) *
            Φ ^ (-(α * θ / (α + β)))) ∧
    (∀ {L D ε α L_c c_min C_max h₀ : ℝ},
      0 < L → 0 < ε → ε ^ 2 * D ^ 2 ≤ 2 → 0 < α → 0 ≤ L_c → 0 < c_min → 0 < h₀ →
      ∀ {μ : R2 → ℝ}, ContDiff ℝ 3 μ →
        (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
          gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ {c₁ c₂ : R3 → ℝ}, Continuous c₁ → Continuous c₂ →
        (∀ z : R3, c_min ≤ c₁ z ∧ c₁ z ≤ C_max) →
        (∀ z : R3, c_min ≤ c₂ z ∧ c₂ z ≤ C_max) →
        (∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α) →
        (∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α) →
        (∀ h, 0 < h → h < h₀ → ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
          mollify3D h c₁ (boxPoint b3 j (L / 2) y) = mollify3D h c₂ (boxPoint b3 j (L / 2) y) ∧
          mollify3D h c₁ (boxPoint b3 j (-L / 2) y) = mollify3D h c₂ (boxPoint b3 j (-L / 2) y)) →
        (∀ h, 0 < h → h < h₀ → ∀ lam : ℝ, |lam| < ε →
          (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
            smNormSq L μ (vfV u_re) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
            smNormSq L μ u_re ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
            ∀ p : R3, vfX μ u_re p + lam * u_re p =
              -(partialFourierX0 L (fun x =>
                ctaPotential μ (mollify3D h c₁) x - ctaPotential μ (mollify3D h c₂) x) lam
                (xy2 p)).re) ∧
          (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
            smNormSq L μ (vfV u_im) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
            smNormSq L μ u_im ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
            ∀ p : R3, vfX μ u_im p + lam * u_im p =
              -(partialFourierX0 L (fun x =>
                ctaPotential μ (mollify3D h c₁) x - ctaPotential μ (mollify3D h c₂) x) lam
                (xy2 p)).im)) →
        ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x) ∧
    (∀ {L c_min C_max C₀ r_g : ℝ}, 0 < L → 0 < c_min → 0 ≤ C_max → 0 ≤ C₀ → 0 < r_g →
      ∀ {U : Set R3}, IsPreconnected U →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U →
      ∀ {A₁_bg A₂_bg : AnisoMatR 3},
        (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁_bg x i j)) →
        (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂_bg x i j)) →
        (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁_bg x i j) U) →
        (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂_bg x i j) U) →
        IsAnisoElliptic c_min C_max A₁_bg → IsAnisoElliptic c_min C_max A₂_bg →
        (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₁_bg x i j| ≤ C₀) →
        IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁_bg →
        IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂_bg →
        HasEqualAnisoDtN L A₁_bg A₂_bg →
      ∀ {c₁ c₂ : ℝ} {D₁ D₂ : Set R3}, MeasurableSet D₁ → MeasurableSet D₂ →
        D₁ ⊆ boxSetND b3 L → D₂ ⊆ boxSetND b3 L →
        anisoWeakBilin L (anisoJumpCond A₁_bg c₁ D₁) (fun x => x 0) (fun x => x 0) =
          anisoWeakBilin L (anisoJumpCond A₁_bg c₂ D₂) (fun x => x 0) (fun x => x 0) →
        (∀ x ∈ U, A₁_bg x = A₂_bg x) ∧
        (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
        (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L α c_min C_max L_A hL hα0 hα1 hcm hLA A₁ A₂ hA1 hA2 hE1 hE2 x₀ hx0 hx1
      hb1 hb2 hh1 hh2 hdtn
    exact rough_holder_aniso_bdry_determination_3D hL hα0 hα1 hcm hLA hA1 hA2 hE1 hE2
      hx0 hx1 hb1 hb2 hh1 hh2 hdtn
  · intro L α β θ L_c C₀ Φ hL hα hβ hθ hLc hC0 hΦ c₁ c₂ hc1 hc2 hh1 hh2 hsm
    exact rough_cta_curved_anisotropic_stability_3D hL hα hβ hθ hLc hC0 hΦ hc1 hc2 hh1 hh2 hsm
  · intro L D ε α L_c c_min C_max h₀ hL hε hεD hα hLc hcm hh0 μ hμ hK c₁ c₂ hc1 hc2
      hb1 hb2 hh1 hh2 hbm hpm
    exact rough_cta_curved_anisotropic_uniqueness_3D hL hε hεD hα hLc hcm hh0 hμ hK hc1 hc2
      hb1 hb2 hh1 hh2 hbm hpm
  · intro L c_min C_max C₀ r_g hL hcm hCM hC0 hrg U hU x₀ hx0 hx1 hbs A₁_bg A₂_bg
      hA1s hA2s hA1a hA2a hE1 hE2 hAb hb1 hb2 hdtn c₁ c₂ D₁ D₂ hD1 hD2 hD1s hD2s hj
    have r := kohn_vogelius_piecewise_analytic_aniso_3D hL hcm hCM hC0 hrg hU hx0 hx1 hbs
      hA1s hA2s hA1a hA2a hE1 hE2 hAb hb1 hb2 hdtn hD1 hD2 hD1s hD2s hj
    exact ⟨r.1, r.2.1, r.2.2.1⟩

end MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
