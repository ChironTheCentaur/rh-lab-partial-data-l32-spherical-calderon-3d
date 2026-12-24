/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/-!
# Elementary closed-form constants for the 3D explicit resolvent bound (Track AG rung `AG2`)

The 3D mirror of `ElementaryConstants2D` (rung `AF4a`). The explicit resolvent bound
`ExplicitResolventBound3D.explicitResolventBound k hR M` (rung E2b-2 + E3) is a closed-form
expression in `k`, `R`, `M` and six unevaluated quantities:

1. the cutoff suprema `shellM₁ hR 1 = sup ‖Dχ‖`, `shellM₂ hR 1 = sup ‖Δχ‖` (bounded by
   `elemShellM₁3D (R + 1) 1`, `elemShellM₂3D (R + 1) 1` via the explicit `C^∞` radial cutoff of
   `SmoothRadialCutoff3D`, now wired into `NoisyDualRunge3D.shellCutoff`);
2. the four angular-spectrum Bochner integrals over `ℝ²`
   `ibW0 = ∫ B_1`, `ibW1 = ∫ B_{1/2}`, `ibD0 = ∫ (4π|ξ| + k) B_1`, `ibD1 = ∫ (4π|ξ| + k) B_{1/2}`,
   where `B_d(r) = helmholtzBoundRadial k d r`.

For (2), polar coordinates give `∫_{ℝ²} f(‖ξ‖) = 2π ∫_0^∞ r f(r) dr`, and the radial integral is
split at the cut-off radius `r = k/(2π)`. With `s = √(4π² r² - k²)`:

* on `(0, k/(2π)]`, `r B_d(r) = r / (2 √(k² - 4π² r²))` has antiderivative
  `-√(k² - 4π² r²) / (8π²)`, total `k / (8π²)`;
* on `(k/(2π), ∞)`, `r B_d(r) = r e^{-d s} / (2 s)` has antiderivative `-e^{-d s} / (8π² d)`,
  total `1 / (8π² d)`, and `r e^{-d s}` has antiderivative `-(1 + d s) e^{-d s} / (4π² d²)`,
  total `1 / (4π² d²)`; the weight satisfies `4π r + k ≤ 2 s + 3 k`.

Hence `ibW0 k ≤ (k + 1)/(4π)`, `ibW1 k ≤ (k + 2)/(4π)` (both are equalities) and
`ibD_d k ≤ 3k²/(4π) + 3k/(4π d) + 1/(2π d²)`. All integrability facts come for free from the
nonnegative-derivative forms of the fundamental theorem of calculus.

The remaining ingredients of `lowerConst` are already elementary: `ballVol`, `massBound`,
`energyConst` (via `farFieldLip`), `kappa`, `couplingZ`, `linA`, and Hähner's constant
`hahnerC k R M = hahnerSourceConst (k² (1 + M)) (R + 2) = L² / (2π) · exp t` with
`t = max (k² (1 + M)) 0 · L² / (2π) + 1` and `L = boxSide (R + 2) = 2 (|R + 2| + 1)`; no `sSup`,
`⨆`, `⨅` or `∫` occurs in them. So
`elemResolventBound3D k R M` is built ONLY from rational arithmetic, `Real.pi`, `Real.sqrt`,
`Real.exp`, `Real.log`, real powers, `max`, `min` and `|·|`.

## Main results

* `integral_helmholtzBoundRadial_le`, `integral_weighted_helmholtzBoundRadial_le`: the general
  closed-form bounds; `ibW0_le_elem`, `ibW1_le_elem`, `ibD0_le_elem`, `ibD1_le_elem`.
* `shellP_le_elem`, `shellQ_le_elem`, `elemLowerConst3D_le`, `explicitResolventBound_le_elem`.
* `norm_lsResolvent_le_elem_3D`: `‖(1 - V_k(η))⁻¹‖ ≤ elemResolventBound3D k R M` for passive
  `‖η‖_∞ ≤ M`.
* `physical_diffraction_tomography_3D_rate_elementary`: the explicit 3D capstone with clause 9 in
  elementary form. Its clauses 1-8 are unchanged and still contain existential thresholds and the
  non-elementary noisy dual Runge modulus (see the docstring there).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ElementaryConstants3D

open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

section AngularIntegrals

/-- Polar coordinates in `ℝ²` for a radial integrand: `∫_{ℝ²} f(‖ξ‖) = 2π ∫_0^∞ r f(r) dr`. -/
theorem integral_fun_norm_R2 (f : ℝ → ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), f ‖ξ‖ = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, hball]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Split an integral over `(0, ∞)` at `a ≥ 0` and dominate each piece. No measurability or
integrability of the integrand `φ ≥ 0` is needed. -/
theorem setIntegral_Ioi_le_of_split {φ F G : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r)
    (hF : IntegrableOn F (Ioc 0 a)) (hG : IntegrableOn G (Ioi a))
    (hφF : ∀ r ∈ Ioc 0 a, φ r ≤ F r) (hφG : ∀ r ∈ Ioi a, φ r ≤ G r) :
    ∫ r in Ioi (0 : ℝ), φ r ≤ (∫ r in Ioc 0 a, F r) + ∫ r in Ioi a, G r := by
  have hF' := hF.integrable_indicator measurableSet_Ioc
  have hG' := hG.integrable_indicator measurableSet_Ioi
  have hle : ∫ r in Ioi (0 : ℝ), φ r ≤
      ∫ r in Ioi (0 : ℝ), ((Ioc 0 a).indicator F r + (Ioi a).indicator G r) := by
    refine integral_mono_of_nonneg ?_ (hF'.add hG').integrableOn ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hφ)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
      rcases le_or_gt r a with h | h
      · have hmem : r ∈ Ioc 0 a := ⟨hr, h⟩
        have hnot : r ∉ Ioi a := not_lt.mpr h
        change φ r ≤ (Ioc 0 a).indicator F r + (Ioi a).indicator G r
        rw [indicator_of_mem hmem, indicator_of_notMem hnot, add_zero]
        exact hφF r hmem
      · have hmem : r ∈ Ioi a := h
        have hnot : r ∉ Ioc 0 a := fun h' => absurd h'.2 (not_le.mpr h)
        change φ r ≤ (Ioc 0 a).indicator F r + (Ioi a).indicator G r
        rw [indicator_of_mem hmem, indicator_of_notMem hnot, zero_add]
        exact hφG r hmem
  refine hle.trans (le_of_eq ?_)
  rw [integral_add hF'.integrableOn hG'.integrableOn,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr Ioc_subset_Ioi_self, inter_eq_right.mpr (Ioi_subset_Ioi ha)]

/-- The near-field radial density `r / (2 √(k² - 4π² r²))` on `0 < r ≤ k/(2π)`. -/
def nearDens (k r : ℝ) : ℝ := r / (2 * Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2))

/-- The far-field radial density `r e^{-c s} / (2 s)`, `s = √(4π² r² - k²)`, on `r > k/(2π)`. -/
def farDens (k c r : ℝ) : ℝ :=
  r * Real.exp (-c * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
    (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))

/-- The weighted far-field radial density `r e^{-c s}`, `s = √(4π² r² - k²)`. -/
def farDens₂ (k c r : ℝ) : ℝ := r * Real.exp (-c * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))

theorem two_pi_mul_lt_of_lt {k r : ℝ} (hr : k / (2 * Real.pi) < r) : k < 2 * Real.pi * r := by
  have hπ := Real.pi_pos
  have := mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * Real.pi)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

theorem two_pi_mul_le_of_le {k r : ℝ} (hr : r ≤ k / (2 * Real.pi)) : 2 * Real.pi * r ≤ k := by
  have hπ := Real.pi_pos
  have := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * Real.pi)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

/-- `∫_0^{k/(2π)} r / (2 √(k² - 4π² r²)) dr = k / (8π²)`. -/
theorem nearDens_integral {k : ℝ} (hk : 0 < k) :
    IntegrableOn (nearDens k) (Ioc 0 (k / (2 * Real.pi))) ∧
      ∫ r in Ioc 0 (k / (2 * Real.pi)), nearDens k r = k / (8 * Real.pi ^ 2) := by
  have hπ := Real.pi_pos
  have ha : 0 ≤ k / (2 * Real.pi) := by positivity
  set F : ℝ → ℝ := fun r => -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2) / (8 * Real.pi ^ 2)
    with hFdef
  have hcont : ContinuousOn F (Icc 0 (k / (2 * Real.pi))) :=
    (by rw [hFdef]; fun_prop : Continuous F).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 (k / (2 * Real.pi)), HasDerivAt F (nearDens k r) r := by
    intro r hr
    have h1 : 2 * Real.pi * r < k := by
      have := mul_lt_mul_of_pos_left hr.2 (by positivity : 0 < 2 * Real.pi)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h0 : 0 < 2 * Real.pi * r := mul_pos (by positivity) hr.1
    have hpos : 0 < k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2 := by
      nlinarith [mul_self_lt_mul_self h0.le h1]
    have hg : HasDerivAt (fun r => k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2)
        (-(4 * Real.pi ^ 2 * (2 * r))) r := by
      have := ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi ^ 2)).const_sub (k ^ 2)
      convert this using 1; ring
    have hs := ((hg.sqrt hpos.ne').neg).div_const (8 * Real.pi ^ 2)
    have hsq : 0 < Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2) := Real.sqrt_pos.mpr hpos
    convert hs using 1
    unfold nearDens
    field_simp
    ring
  have hnn : ∀ r ∈ Ioo 0 (k / (2 * Real.pi)), 0 ≤ nearDens k r := fun r hr => by
    unfold nearDens; have := hr.1; positivity
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr hint)]
  have hz : k ^ 2 - 4 * Real.pi ^ 2 * (k / (2 * Real.pi)) ^ 2 = 0 := by
    field_simp; ring
  simp only [hFdef, hz, Real.sqrt_zero]
  rw [show k ^ 2 - 4 * Real.pi ^ 2 * 0 ^ 2 = k ^ 2 by ring, Real.sqrt_sq hk.le]
  ring

/-- The far-field square root `s(r) = √(4π² r² - k²)` tends to `∞`. -/
theorem tendsto_farSqrt (k : ℝ) :
    Tendsto (fun r : ℝ => Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) atTop atTop := by
  have hπ := Real.pi_pos
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h := tendsto_atTop_add_const_right atTop (-k ^ 2)
    ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by positivity : 0 < 4 * Real.pi ^ 2))
  simpa [sub_eq_add_neg] using h

theorem hasDerivAt_farSqrt {k r : ℝ} (hk : 0 < k) (hr : k / (2 * Real.pi) < r) :
    HasDerivAt (fun r : ℝ => Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))
      (4 * Real.pi ^ 2 * (2 * r) / (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))) r := by
  have h1 := two_pi_mul_lt_of_lt hr
  have hpos : 0 < 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 := by nlinarith
  have hg : HasDerivAt (fun r => 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
      (4 * Real.pi ^ 2 * (2 * r)) r := by
    have := ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi ^ 2)).sub_const (k ^ 2)
    convert this using 1; ring
  exact hg.sqrt hpos.ne'

/-- `∫_{k/(2π)}^∞ r e^{-c s} / (2 s) dr = 1 / (8π² c)`. -/
theorem farDens_integral {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    IntegrableOn (farDens k c) (Ioi (k / (2 * Real.pi))) ∧
      ∫ r in Ioi (k / (2 * Real.pi)), farDens k c r = 1 / (8 * Real.pi ^ 2 * c) := by
  have hπ := Real.pi_pos
  set G : ℝ → ℝ := fun r =>
    -Real.exp (-c * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) / (8 * Real.pi ^ 2 * c)
    with hGdef
  have hcont : ContinuousWithinAt G (Ici (k / (2 * Real.pi))) (k / (2 * Real.pi)) :=
    (by rw [hGdef]; fun_prop : Continuous G).continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (k / (2 * Real.pi)), HasDerivAt G (farDens k c r) r := by
    intro r hr
    have hs := hasDerivAt_farSqrt hk hr
    have h1 := two_pi_mul_lt_of_lt hr
    have hsq : 0 < Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have he := (((hs.const_mul (-c)).exp).neg).div_const (8 * Real.pi ^ 2 * c)
    convert he using 1
    unfold farDens
    field_simp
    ring
  have hnn : ∀ r ∈ Ioi (k / (2 * Real.pi)), 0 ≤ farDens k c r := fun r hr => by
    have : 0 < r := lt_of_le_of_lt (by positivity) hr
    unfold farDens; positivity
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_farSqrt k).const_mul_atTop hc)).neg.div_const (8 * Real.pi ^ 2 * c)
    simp only [neg_zero, zero_div] at h
    refine h.congr fun r => ?_
    simp only [hGdef, Function.comp_apply, neg_mul]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  have hz : 4 * Real.pi ^ 2 * (k / (2 * Real.pi)) ^ 2 - k ^ 2 = 0 := by
    field_simp; ring
  simp only [hGdef, hz, Real.sqrt_zero, mul_zero, Real.exp_zero]
  ring

/-- `∫_{k/(2π)}^∞ r e^{-c s} dr = 1 / (4π² c²)`. -/
theorem farDens₂_integral {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    IntegrableOn (farDens₂ k c) (Ioi (k / (2 * Real.pi))) ∧
      ∫ r in Ioi (k / (2 * Real.pi)), farDens₂ k c r = 1 / (4 * Real.pi ^ 2 * c ^ 2) := by
  have hπ := Real.pi_pos
  set H : ℝ → ℝ := fun r =>
    -((1 + c * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) *
      Real.exp (-c * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2))) / (4 * Real.pi ^ 2 * c ^ 2)
    with hHdef
  have hcont : ContinuousWithinAt H (Ici (k / (2 * Real.pi))) (k / (2 * Real.pi)) :=
    (by rw [hHdef]; fun_prop : Continuous H).continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (k / (2 * Real.pi)), HasDerivAt H (farDens₂ k c r) r := by
    intro r hr
    have hs := hasDerivAt_farSqrt hk hr
    have h1 := two_pi_mul_lt_of_lt hr
    have hsq : 0 < Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have he := ((((hs.const_mul c).const_add 1).mul ((hs.const_mul (-c)).exp)).neg).div_const
      (4 * Real.pi ^ 2 * c ^ 2)
    convert he using 1
    unfold farDens₂
    set s := Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) with hs_def
    field_simp
    ring
  have hnn : ∀ r ∈ Ioi (k / (2 * Real.pi)), 0 ≤ farDens₂ k c r := fun r hr => by
    have : 0 < r := lt_of_le_of_lt (by positivity) hr
    unfold farDens₂; positivity
  have hlim : Tendsto H atTop (𝓝 0) := by
    have ht := (tendsto_farSqrt k).const_mul_atTop hc
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).comp ht).neg.div_const
        (4 * Real.pi ^ 2 * c ^ 2)
    simp only [add_zero, neg_zero, zero_div] at h
    refine h.congr fun r => ?_
    simp only [hHdef, Function.comp_apply, neg_mul, pow_one]
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  have hz : 4 * Real.pi ^ 2 * (k / (2 * Real.pi)) ^ 2 - k ^ 2 = 0 := by
    field_simp; ring
  simp only [hHdef, hz, Real.sqrt_zero, mul_zero, Real.exp_zero]
  ring

/-- On `0 < r ≤ k/(2π)` the radial integrand is exactly the near-field density. -/
theorem mul_helmholtzBoundRadial_near {k x₃ r : ℝ}
    (hr : r ∈ Ioc 0 (k / (2 * Real.pi))) :
    r * helmholtzBoundRadial k x₃ r = nearDens k r := by
  have h1 := two_pi_mul_le_of_le hr.2
  have h0 : 0 ≤ 2 * Real.pi * r := mul_nonneg (by positivity) hr.1.le
  have hneg : 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 ≤ 0 := by
    nlinarith [mul_self_le_mul_self h0 h1]
  rw [helmholtzBoundRadial, Real.sqrt_eq_zero'.mpr hneg, mul_zero, Real.exp_zero,
    abs_of_nonpos hneg, neg_sub, nearDens, mul_one_div]

/-- On `r > k/(2π)` the radial integrand is exactly the far-field density. -/
theorem mul_helmholtzBoundRadial_far {k x₃ r : ℝ} (hk : 0 < k)
    (hr : r ∈ Ioi (k / (2 * Real.pi))) :
    r * helmholtzBoundRadial k x₃ r = farDens k |x₃| r := by
  have h1 := two_pi_mul_lt_of_lt hr
  have hpos : 0 < 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 := by nlinarith
  rw [helmholtzBoundRadial, abs_of_pos hpos, farDens, mul_div_assoc]

theorem mul_weighted_helmholtzBoundRadial_near {k x₃ r : ℝ}
    (hr : r ∈ Ioc 0 (k / (2 * Real.pi))) :
    r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r) ≤ 3 * k * nearDens k r := by
  have heq := mul_helmholtzBoundRadial_near (x₃ := x₃) hr
  have h1 := two_pi_mul_le_of_le hr.2
  have hnd : 0 ≤ nearDens k r := by unfold nearDens; have := hr.1; positivity
  calc r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r)
      = (4 * Real.pi * r + k) * (r * helmholtzBoundRadial k x₃ r) := by ring
    _ = (4 * Real.pi * r + k) * nearDens k r := by rw [heq]
    _ ≤ 3 * k * nearDens k r := mul_le_mul_of_nonneg_right (by linarith) hnd

theorem mul_weighted_helmholtzBoundRadial_far {k x₃ r : ℝ} (hk : 0 < k)
    (hr : r ∈ Ioi (k / (2 * Real.pi))) :
    r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r) ≤
      farDens₂ k |x₃| r + 3 * k * farDens k |x₃| r := by
  have hπ := Real.pi_pos
  have heq := mul_helmholtzBoundRadial_far (x₃ := x₃) hk hr
  have h1 := two_pi_mul_lt_of_lt hr
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) (mem_Ioi.mp hr)
  have hpos : 0 < 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 := by nlinarith
  have hs0 : 0 < Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := Real.sqrt_pos.mpr hpos
  have hss : Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) ^ 2 = 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 :=
    Real.sq_sqrt hpos.le
  have hfd : 0 ≤ farDens k |x₃| r := by unfold farDens; positivity
  have hfd2 : farDens₂ k |x₃| r =
      2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) * farDens k |x₃| r := by
    unfold farDens farDens₂
    generalize Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) = S at hs0 ⊢
    field_simp
  have h2 : 2 * Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) + k :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by nlinarith [mul_nonneg hs0.le hk.le])
  calc r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r)
      = (4 * Real.pi * r + k) * farDens k |x₃| r := by rw [← heq]; ring
    _ ≤ (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) + 3 * k) * farDens k |x₃| r :=
        mul_le_mul_of_nonneg_right (by linarith) hfd
    _ = farDens₂ k |x₃| r + 3 * k * farDens k |x₃| r := by rw [hfd2]; ring

/-- **Elementary bound for the 2D angular-spectrum integral**
`∫_{ℝ²} B_{x₃}(‖ξ‖) dξ ≤ (k + 1/|x₃|) / (4π)` (in fact an equality). -/
theorem integral_helmholtzBoundRadial_le {k x₃ : ℝ} (hk : 0 < k) (hx₃ : x₃ ≠ 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), helmholtzBoundRadial k x₃ ‖ξ‖ ≤
      (k + 1 / |x₃|) / (4 * Real.pi) := by
  have hπ := Real.pi_pos
  have hc : 0 < |x₃| := abs_pos.mpr hx₃
  have ha : 0 ≤ k / (2 * Real.pi) := by positivity
  obtain ⟨hFi, hFv⟩ := nearDens_integral hk
  obtain ⟨hGi, hGv⟩ := farDens_integral hk hc
  have hsplit := setIntegral_Ioi_le_of_split (φ := fun r => r * helmholtzBoundRadial k x₃ r) ha
    (fun r hr => mul_nonneg (mem_Ioi.mp hr).le (helmholtzBoundRadial_nonneg _ _ _)) hFi hGi
    (fun r hr => le_of_eq (mul_helmholtzBoundRadial_near hr))
    (fun r hr => le_of_eq (mul_helmholtzBoundRadial_far hk hr))
  rw [hFv, hGv] at hsplit
  rw [integral_fun_norm_R2 (helmholtzBoundRadial k x₃)]
  calc 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * helmholtzBoundRadial k x₃ r
      ≤ 2 * Real.pi * (k / (8 * Real.pi ^ 2) + 1 / (8 * Real.pi ^ 2 * |x₃|)) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = (k + 1 / |x₃|) / (4 * Real.pi) := by field_simp; ring

/-- **Elementary bound for the weighted 2D angular-spectrum integral**
`∫_{ℝ²} (4π‖ξ‖ + k) B_{x₃}(‖ξ‖) dξ ≤ 3k²/(4π) + 3k/(4π|x₃|) + 1/(2π x₃²)`. -/
theorem integral_weighted_helmholtzBoundRadial_le {k x₃ : ℝ} (hk : 0 < k) (hx₃ : x₃ ≠ 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k x₃ ‖ξ‖ ≤
      3 * k ^ 2 / (4 * Real.pi) + 3 * k / (4 * Real.pi * |x₃|) +
        1 / (2 * Real.pi * |x₃| ^ 2) := by
  have hπ := Real.pi_pos
  have hc : 0 < |x₃| := abs_pos.mpr hx₃
  have ha : 0 ≤ k / (2 * Real.pi) := by positivity
  obtain ⟨hFi, hFv⟩ := nearDens_integral hk
  obtain ⟨hGi, hGv⟩ := farDens_integral hk hc
  obtain ⟨hG2i, hG2v⟩ := farDens₂_integral hk hc
  have hsplit := setIntegral_Ioi_le_of_split
    (φ := fun r => r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r))
    (F := fun r => 3 * k * nearDens k r)
    (G := fun r => farDens₂ k |x₃| r + 3 * k * farDens k |x₃| r) ha
    (fun r hr => by
      have := (mem_Ioi.mp hr).le
      exact mul_nonneg this (mul_nonneg (by positivity) (helmholtzBoundRadial_nonneg _ _ _)))
    (hFi.const_mul (3 * k)) (hG2i.add (hGi.const_mul (3 * k)))
    (fun r hr => mul_weighted_helmholtzBoundRadial_near hr)
    (fun r hr => mul_weighted_helmholtzBoundRadial_far hk hr)
  have hF : ∫ r in Ioc 0 (k / (2 * Real.pi)), 3 * k * nearDens k r =
      3 * k * (k / (8 * Real.pi ^ 2)) := by
    rw [integral_const_mul, hFv]
  have hG : ∫ r in Ioi (k / (2 * Real.pi)), (farDens₂ k |x₃| r + 3 * k * farDens k |x₃| r) =
      1 / (4 * Real.pi ^ 2 * |x₃| ^ 2) + 3 * k * (1 / (8 * Real.pi ^ 2 * |x₃|)) := by
    rw [integral_add hG2i (hGi.const_mul _), integral_const_mul, hG2v, hGv]
  have h := integral_fun_norm_R2 (fun r => (4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r)
  beta_reduce at h
  rw [h]
  calc 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * ((4 * Real.pi * r + k) * helmholtzBoundRadial k x₃ r)
      ≤ 2 * Real.pi * (3 * k * (k / (8 * Real.pi ^ 2)) +
          (1 / (4 * Real.pi ^ 2 * |x₃| ^ 2) + 3 * k * (1 / (8 * Real.pi ^ 2 * |x₃|)))) :=
        mul_le_mul_of_nonneg_left (hsplit.trans (le_of_eq (by rw [hF, hG]))) (by positivity)
    _ = 3 * k ^ 2 / (4 * Real.pi) + 3 * k / (4 * Real.pi * |x₃|) +
          1 / (2 * Real.pi * |x₃| ^ 2) := by
        field_simp; ring

/-- Elementary upper bound for `ibW0 k = ∫_{ℝ²} B_1`: `(k + 1) / (4π)`. -/
def elemIbW0 (k : ℝ) : ℝ := (k + 1) / (4 * Real.pi)

/-- Elementary upper bound for `ibW1 k = ∫_{ℝ²} B_{1/2}`: `(k + 2) / (4π)`. -/
def elemIbW1 (k : ℝ) : ℝ := (k + 2) / (4 * Real.pi)

/-- Elementary upper bound for `ibD0 k = ∫_{ℝ²} (4π|ξ| + k) B_1`. -/
def elemIbD0 (k : ℝ) : ℝ := 3 * k ^ 2 / (4 * Real.pi) + 3 * k / (4 * Real.pi) + 1 / (2 * Real.pi)

/-- Elementary upper bound for `ibD1 k = ∫_{ℝ²} (4π|ξ| + k) B_{1/2}`. -/
def elemIbD1 (k : ℝ) : ℝ := 3 * k ^ 2 / (4 * Real.pi) + 3 * k / (2 * Real.pi) + 2 / Real.pi

theorem ibW0_le_elem {k : ℝ} (hk : 0 < k) : ibW0 k ≤ elemIbW0 k := by
  refine (integral_helmholtzBoundRadial_le hk one_ne_zero).trans (le_of_eq ?_)
  rw [abs_one, div_one]; rfl

theorem ibW1_le_elem {k : ℝ} (hk : 0 < k) : ibW1 k ≤ elemIbW1 k := by
  refine (integral_helmholtzBoundRadial_le hk (by norm_num : (1 / 2 : ℝ) ≠ 0)).trans
    (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), elemIbW1]
  norm_num

theorem ibD0_le_elem {k : ℝ} (hk : 0 < k) : ibD0 k ≤ elemIbD0 k := by
  refine (integral_weighted_helmholtzBoundRadial_le hk one_ne_zero).trans (le_of_eq ?_)
  rw [abs_one, elemIbD0]
  ring

theorem ibD1_le_elem {k : ℝ} (hk : 0 < k) : ibD1 k ≤ elemIbD1 k := by
  refine (integral_weighted_helmholtzBoundRadial_le hk (by norm_num : (1 / 2 : ℝ) ≠ 0)).trans
    (le_of_eq ?_)
  have hπ := Real.pi_pos
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), elemIbD1]
  field_simp
  ring

theorem elemIbW0_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ elemIbW0 k := by
  have := Real.pi_pos; unfold elemIbW0; positivity

theorem elemIbW1_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ elemIbW1 k := by
  have := Real.pi_pos; unfold elemIbW1; positivity

theorem elemIbD0_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ elemIbD0 k := by
  have := Real.pi_pos; unfold elemIbD0; positivity

theorem elemIbD1_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ elemIbD1 k := by
  have := Real.pi_pos; unfold elemIbD1; positivity

end AngularIntegrals
/-! ### Section 2: the elementary resolvent bound -/

section ElemResolvent

open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D

/-- Elementary upper bound for `shellP k hR`: the cutoff suprema and the angular-spectrum integrals
replaced by `elemShellM₁3D (R + 1) 1`, `elemShellM₂3D (R + 1) 1`, `elemIbD0 k`, `elemIbW0 k`. -/
def elemShellP3D (k R : ℝ) : ℝ :=
  k ^ 2 * (6 * elemShellM₁3D (R + 1) 1 * elemIbD0 k + elemShellM₂3D (R + 1) 1 * elemIbW0 k)

/-- Elementary upper bound for `shellQ k hR M`. -/
def elemShellQ3D (k R M : ℝ) : ℝ :=
  k ^ 2 * massBound R M *
    (6 * elemShellM₁3D (R + 1) 1 * elemIbD1 k + elemShellM₂3D (R + 1) 1 * elemIbW1 k)

/-- `cutK` with `shellQ` replaced by `elemShellQ3D`. -/
def elemCutK3D (k R M : ℝ) : ℝ :=
  k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * elemShellQ3D k R M))

/-- `logK` with `cutK` replaced by `elemCutK3D`. -/
def elemLogK3D (k R M : ℝ) : ℝ := Real.log (1 + 4 * Real.pi * elemCutK3D k R M / k)

/-- `ampH` with `logK` replaced by `elemLogK3D`. -/
def elemAmpH3D (k R M : ℝ) : ℝ :=
  (massBound R M * Real.exp (2 * k * R * Real.exp (2 * elemLogK3D k R M))) ^ (1 / 2 : ℝ)

/-- `psiC` with `shellP`, `ampH` replaced by `elemShellP3D`, `elemAmpH3D`. -/
def elemPsiC3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * elemShellP3D k R * elemAmpH3D k R M) + 1) ^ 2)

/-- **The elementary lower constant** `c_elem(k, R, M) ≤ lowerConst k hR M`. -/
def elemLowerConst3D (k R M : ℝ) : ℝ :=
  min (1 / (4 * linA k R M + 1)) (elemPsiC3D k R M ^ 10 / (energyConst k R M + 1))

/-- **The elementary resolvent bound** `Λ_elem(k, R, M) = c_elem(k, R, M)⁻¹`. -/
def elemResolventBound3D (k R M : ℝ) : ℝ := (elemLowerConst3D k R M)⁻¹

variable {k R M : ℝ}

theorem elemShellM₁3D_one_nonneg (hR : 0 < R) : 0 ≤ elemShellM₁3D (R + 1) 1 :=
  elemShellM₁3D_nonneg (by linarith) one_pos

theorem elemShellM₂3D_one_nonneg (hR : 0 < R) : 0 ≤ elemShellM₂3D (R + 1) 1 :=
  elemShellM₂3D_nonneg (by linarith) one_pos

theorem elemShellP3D_nonneg (hk : 0 ≤ k) (hR : 0 < R) : 0 ≤ elemShellP3D k R := by
  have := elemShellM₁3D_one_nonneg hR; have := elemShellM₂3D_one_nonneg hR
  have := elemIbD0_nonneg hk; have := elemIbW0_nonneg hk
  unfold elemShellP3D; positivity

theorem elemShellQ3D_nonneg (hk : 0 ≤ k) (hR : 0 < R) (hM : 0 ≤ M) : 0 ≤ elemShellQ3D k R M := by
  have := elemShellM₁3D_one_nonneg hR; have := elemShellM₂3D_one_nonneg hR
  have := elemIbD1_nonneg hk; have := elemIbW1_nonneg hk
  have := massBound_nonneg hR.le hM
  unfold elemShellQ3D; positivity

theorem shellP_le_elem (hk : 0 < k) (hR : 0 < R) : shellP k hR ≤ elemShellP3D k R := by
  unfold shellP elemShellP3D
  have hA : 6 * shellM₁ hR one_pos * ibD0 k ≤ 6 * elemShellM₁3D (R + 1) 1 * elemIbD0 k :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_elem hR one_pos) (by norm_num))
      (ibD0_le_elem hk) (ibD0_nonneg hk.le)
      (mul_nonneg (by norm_num) (elemShellM₁3D_one_nonneg hR))
  have hB : shellM₂ hR one_pos * ibW0 k ≤ elemShellM₂3D (R + 1) 1 * elemIbW0 k :=
    mul_le_mul (shellM₂_le_elem hR one_pos) (ibW0_le_elem hk) (ibW0_nonneg k)
      (elemShellM₂3D_one_nonneg hR)
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

theorem shellQ_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    shellQ k hR M ≤ elemShellQ3D k R M := by
  unfold shellQ elemShellQ3D
  have hA : 6 * shellM₁ hR one_pos * ibD1 k ≤ 6 * elemShellM₁3D (R + 1) 1 * elemIbD1 k :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellM₁_le_elem hR one_pos) (by norm_num))
      (ibD1_le_elem hk) (ibD1_nonneg hk.le)
      (mul_nonneg (by norm_num) (elemShellM₁3D_one_nonneg hR))
  have hB : shellM₂ hR one_pos * ibW1 k ≤ elemShellM₂3D (R + 1) 1 * elemIbW1 k :=
    mul_le_mul (shellM₂_le_elem hR one_pos) (ibW1_le_elem hk) (ibW1_nonneg k)
      (elemShellM₂3D_one_nonneg hR)
  have hm := massBound_nonneg hR.le hM
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

theorem cutK_nonneg (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) : 0 ≤ cutK k hR M := by
  have := Real.pi_pos
  have := couplingZ_nonneg k R hM
  have := shellQ_nonneg hk.le hR hM
  have hlog : 0 ≤ Real.log (1 + 2 * (couplingZ k R M * shellQ k hR M)) :=
    Real.log_nonneg (by nlinarith [mul_nonneg this ‹0 ≤ couplingZ k R M›])
  unfold cutK; positivity

theorem cutK_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    cutK k hR M ≤ elemCutK3D k R M := by
  have hπ := Real.pi_pos
  have hZ := couplingZ_nonneg k R hM
  have hQ := shellQ_nonneg hk.le hR hM
  have hQQ := mul_le_mul_of_nonneg_left (shellQ_le_elem hk hR hM) hZ
  have hlog : Real.log (1 + 2 * (couplingZ k R M * shellQ k hR M)) ≤
      Real.log (1 + 2 * (couplingZ k R M * elemShellQ3D k R M)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : 0 ≤ 2 / Real.pi := by positivity
  unfold cutK elemCutK3D
  linarith [mul_le_mul_of_nonneg_left hlog h2]

theorem logK_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    logK k hR M ≤ elemLogK3D k R M := by
  have hπ := Real.pi_pos
  have hK := cutK_le_elem hk hR hM
  have hK0 := cutK_nonneg hk hR hM
  unfold logK elemLogK3D
  refine Real.log_le_log (by positivity) ?_
  gcongr

theorem ampH_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    ampH k hR M ≤ elemAmpH3D k R M := by
  have hL := logK_le_elem hk hR hM
  have hm := massBound_nonneg hR.le hM
  unfold ampH elemAmpH3D
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem elemAmpH3D_nonneg (hR : 0 < R) (hM : 0 ≤ M) : 0 ≤ elemAmpH3D k R M :=
  Real.rpow_nonneg (mul_nonneg (massBound_nonneg hR.le hM) (Real.exp_pos _).le) _

theorem elemPsiC3D_pos (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) : 0 < elemPsiC3D k R M := by
  have := Real.pi_pos
  have := couplingZ_nonneg k R hM
  have := elemShellP3D_nonneg hk.le hR
  have := elemAmpH3D_nonneg (k := k) hR hM
  have : 0 ≤ couplingZ k R M * elemShellP3D k R * elemAmpH3D k R M := by positivity
  unfold elemPsiC3D; positivity

theorem elemPsiC3D_le (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    elemPsiC3D k R M ≤ psiC k hR M := by
  have hπ := Real.pi_pos
  have hZ := couplingZ_nonneg k R hM
  have hP := shellP_nonneg hk.le hR
  have hH := ampH_nonneg k hR hM
  have hP' := elemShellP3D_nonneg hk.le hR
  have hprod : couplingZ k R M * shellP k hR * ampH k hR M ≤
      couplingZ k R M * elemShellP3D k R * elemAmpH3D k R M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (shellP_le_elem hk hR) hZ) (ampH_le_elem hk hR hM) hH
      (mul_nonneg hZ hP')
  have hX : 0 ≤ couplingZ k R M * shellP k hR * ampH k hR M := by positivity
  unfold elemPsiC3D psiC
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by positivity)

theorem elemLowerConst3D_pos (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemLowerConst3D k R M := by
  have := one_le_linA (k := k) (R := R) hM
  have := elemPsiC3D_pos hk hR hM
  have := energyConst_nonneg hk.le hR.le hM
  unfold elemLowerConst3D
  exact lt_min (by positivity) (by positivity)

theorem elemLowerConst3D_le (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    elemLowerConst3D k R M ≤ lowerConst k hR M := by
  have hγ := energyConst_nonneg hk.le hR.le hM
  unfold elemLowerConst3D lowerConst
  refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (elemPsiC3D_pos hk hR hM).le (elemPsiC3D_le hk hR hM) 10

theorem elemResolventBound3D_pos (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemResolventBound3D k R M :=
  inv_pos.mpr (elemLowerConst3D_pos hk hR hM)

/-- **`Λ ≤ Λ_elem`**: the explicit resolvent bound is dominated by the elementary one. -/
theorem explicitResolventBound_le_elem (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    explicitResolventBound k hR M ≤ elemResolventBound3D k R M :=
  inv_anti₀ (elemLowerConst3D_pos hk hR hM) (elemLowerConst3D_le hk hR hM)

end ElemResolvent

/-! ### Section 3: the elementary headline theorems -/

section Capstone

open MeasureTheory Filter Topology Set FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Pointwise Laplacian SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
open MathlibExt.Analysis.Scattering.CutoffWeakForm3D
open MathlibExt.Analysis.Scattering.HahnerSourceEstimateND
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.PassiveResolventBound3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

variable {X : Set R3}

/-- **Elementary resolvent bound** (3D, passive media): for passive `η` with `‖η‖_∞ ≤ M`,
`‖(1 - V_k(η))⁻¹‖ ≤ elemResolventBound3D k R M`, a closed form in `k`, `R`, `M` built only from
rational arithmetic, `π`, `√`, `exp`, `log`, real powers, `max`, `min` and `|·|`. -/
theorem norm_lsResolvent_le_elem_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) :
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      elemResolventBound3D k R M :=
  (norm_lsResolvent_le_explicit hX hR hXsub hk hM η hp hηM).trans
    (explicitResolventBound_le_elem hk hR hM)

/-- **Elementary resolvent bound on the passive class** (clause 9, elementary form). -/
def ElemResolventBoundPassive3D (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ η : LInfR3 X, IsPassive η → ‖η‖ ≤ M →
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ elemResolventBound3D k R M

theorem elemResolventBoundPassive3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) :
    ElemResolventBoundPassive3D k hX hR hXsub := fun M hM η hp hηM =>
  (explicitResolventBoundPassive hk hX hR hXsub M hM η hp hηM).trans
    (explicitResolventBound_le_elem hk hR hM)

/-- **Physical diffraction tomography in 3D with an elementary resolvent bound.** Clauses 1-8 are
those of `physical_diffraction_tomography_3D_rate_explicit`; clause 9 has the elementary closed
form `Λ = elemResolventBound3D k R M`.

Honest scope: only the resolvent constant `Λ` of clause 9 is made elementary here. Clauses 1-8 are
unchanged and are not closed-form statements: clauses 5-8 contain existential thresholds and
constants (`∃ δ₀ C_opt`, and the `δ₀` of `NoisyPlaneWaveStabilityRatePassive`), and the moduli
behind clauses 6-7 (`NoisyDualRunge3D.noisyDualRungeModulus`) still contain the infimum
`dualRungeModulus`, the source-mass constant `sourceMassConst` and the CGO shell integral
`cgoShellMass`. -/
theorem physical_diffraction_tomography_3D_rate_elementary {k : ℝ} (hk : 0 < k)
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
    ElemResolventBoundPassive3D k hX hR hXsub := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    physical_diffraction_tomography_3D_rate_explicit hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, elemResolventBoundPassive3D hk hX hR hXsub⟩

end Capstone

end MathlibExt.Analysis.Scattering.ElementaryConstants3D
