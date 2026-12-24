/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

/-!
# Noisy plane-wave data: the logarithmic rate step (3D)

`NoisyPlaneWaveStability3D` (rung R1 of the noisy-stability line) bounds the Fourier transform of
the contrast difference `f = η₁ - η₂` at every frequency and every CGO parameter `s` by a dual
Runge term plus the CGO error `L³ ‖f‖ (ε₁ + ε₂ + ε₁ ε₂)`. Once the dual Runge modulus is known to
have the classical shape `A e^{c s} ω` (rung R3, quantitative Rellich + noisy dual Runge), the
Fourier bound reads `‖𝓕 f(ζ)‖ ≤ A e^{c s} ω + B / s` for all large `s`. This file is rung R4:
it turns that family of bounds into a **logarithmic `L²` stability estimate**, independently of
how `ω` is obtained from the data.

1. **Choice of `s` (`le_log_rate_of_exp_add_inv`):** `F ≤ A e^{c s} ω + B / s` for all
   `s ≥ s₀` and `0 < ω ≤ e^{-2 c s₀}`, `ω < 1` give `F ≤ (A + 2 c B) / log(1/ω)`, taking
   `s = log(1/ω) / (2c)`; the leftover `A √ω` is absorbed by `x e^{-x/2} ≤ 1`.
2. **CGO error as `O(1/s)` (`cgoError_le_inv`):** for `‖ηⱼ‖ ≤ M` and `s ≥ L k² M / π`, the R1
   error term is at most `6 L³ M (L k² M / π) / s`.
3. **`L²` from a Fourier bound on a ball (`norm_contrastL2_le_of_fourier_ball`):**
   `‖𝓕 f‖ ≤ E` on `closedBall 0 ρ` plus the a priori Sobolev bound `S_H` give
   `‖f‖_{L²} ≤ √(4π/3) E ρ^{3/2} + S_H / ρ^α`.
4. **Logarithmic `L²` rate (`norm_contrastL2_le_log_of_fourier_bound`):** with
   `ρ = log(1/ω)^{2/(2α+3)}`,
   `‖f‖_{L²} ≤ (√(4π/3)(A + 2cB) + S_H) · (log(1/ω))^{-2α/(2α+3)}`.
5. **Plane-wave form (`norm_sub_le_log_of_noisy_farField_passive`):** the same rate for passive
   bounded contrasts with plane-wave far fields within `δ`, under a modulus hypothesis on the
   composed dual Runge term of R1 of the form `≤ A e^{c s} ω` for `‖ξ‖ ≤ 2πρ`, `s ≥ L k² M / π`.

## What is a hypothesis here

The shape `A e^{c s} ω` of the dual Runge term is a hypothesis (`hmod`). Discharging it, with
`ω → 0` as `δ → 0`, is rung R3 of the noisy-stability line (thread "Prove noisy dual Runge").
Composing both gives the classical Hähner–Hohage / Stefanov log-log type estimate in `δ`.
Mandache's theorem (`MandacheLogStabilityOptimalityND`) shows a logarithmic rate cannot be
improved to a Hölder one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

/-! ### Section 1: choosing `s` -/

/-- `x e^{-x/2} ≤ 1` for `x ≥ 0` (the maximum is `2/e`). -/
theorem mul_exp_neg_half_le_one {x : ℝ} (hx : 0 ≤ x) : x * Real.exp (-(x / 2)) ≤ 1 := by
  have h1 : x / 2 - 1 + 1 ≤ Real.exp (x / 2 - 1) := Real.add_one_le_exp _
  have h2 : Real.exp (x / 2 - 1) = Real.exp (x / 2) / Real.exp 1 := by
    rw [Real.exp_sub]
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have h3 : x ≤ Real.exp (x / 2) := by
    rw [h2] at h1
    have h4 : x / 2 * Real.exp 1 ≤ Real.exp (x / 2) := by
      have h5 : x / 2 ≤ Real.exp (x / 2) / Real.exp 1 := by linarith
      exact (le_div_iff₀ (Real.exp_pos 1)).1 h5
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  exact h3

/-- **Choice of the CGO parameter.** If `F ≤ A e^{c s} ω + B / s` for every `s ≥ s₀`, `s > 0`,
and `0 < ω < 1` with `ω ≤ e^{-2 c s₀}`, then `F ≤ (A + 2 c B) / log(1/ω)`
(take `s = log(1/ω) / (2 c)`). -/
theorem le_log_rate_of_exp_add_inv {F A B c ω s₀ : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hωs : ω ≤ Real.exp (-(2 * c * s₀)))
    (hF : ∀ s : ℝ, s₀ ≤ s → 0 < s → F ≤ A * Real.exp (c * s) * ω + B / s) :
    F ≤ (A + 2 * c * B) / Real.log (1 / ω) := by
  set x := Real.log (1 / ω) with hxdef
  have hx : 0 < x := by
    rw [hxdef]; exact Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hω0, hω1⟩)
  have hωx : ω = Real.exp (-x) := by
    rw [hxdef, Real.log_div one_ne_zero hω0.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hω0]
  have hs0 : s₀ ≤ x / (2 * c) := by
    have hlog : Real.log ω ≤ -(2 * c * s₀) := by
      rw [← Real.log_exp (-(2 * c * s₀))]; exact Real.log_le_log hω0 hωs
    have hx' : x = -Real.log ω := by
      rw [hxdef, Real.log_div one_ne_zero hω0.ne', Real.log_one, zero_sub]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hspos : 0 < x / (2 * c) := by positivity
  have h := hF (x / (2 * c)) hs0 hspos
  have hexp : Real.exp (c * (x / (2 * c))) * ω = Real.exp (-(x / 2)) := by
    rw [hωx, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlead : A * Real.exp (c * (x / (2 * c))) * ω ≤ A / x := by
    rw [mul_assoc, hexp, le_div_iff₀ hx]
    have := mul_exp_neg_half_le_one hx.le
    calc A * Real.exp (-(x / 2)) * x = A * (x * Real.exp (-(x / 2))) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left this hA
      _ = A := mul_one A
  have htail : B / (x / (2 * c)) = 2 * c * B / x := by
    field_simp
  calc F ≤ A * Real.exp (c * (x / (2 * c))) * ω + B / (x / (2 * c)) := h
    _ ≤ A / x + 2 * c * B / x := by rw [htail]; linarith
    _ = (A + 2 * c * B) / x := by ring

/-! ### Section 2: the CGO error term is `O(1/s)` -/

/-- One CGO error ratio: for `0 ≤ m ≤ M` and `s ≥ L k² M / π`, `s > 0`,
`L k² m / (2π s - L k² m) ≤ (L k² M / π) / s`. -/
theorem cgoRatio_le {L k m M s : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hmM : m ≤ M) (hs : 0 < s)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) :
    L * k ^ 2 * m / (2 * Real.pi * s - L * k ^ 2 * m) ≤ L * k ^ 2 * M / Real.pi / s := by
  have hπ := Real.pi_pos
  have hq0 : 0 ≤ L * k ^ 2 * m := by positivity
  have hqM : L * k ^ 2 * m ≤ L * k ^ 2 * M := by
    have : 0 ≤ L * k ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hmM this
  have hMs : L * k ^ 2 * M ≤ Real.pi * s := by
    rw [div_le_iff₀ hπ] at hsM; linarith
  have hden : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * m := by nlinarith
  have hden0 : 0 < Real.pi * s := by positivity
  calc L * k ^ 2 * m / (2 * Real.pi * s - L * k ^ 2 * m)
      ≤ L * k ^ 2 * m / (Real.pi * s) := div_le_div_of_nonneg_left hq0 hden0 hden
    _ ≤ L * k ^ 2 * M / (Real.pi * s) := div_le_div_of_nonneg_right hqM hden0.le
    _ = L * k ^ 2 * M / Real.pi / s := by rw [div_div]

/-- **The R1 CGO error is `O(1/s)`.** For `‖η₁‖, ‖η₂‖ ≤ M`, `‖f‖ ≤ 2M` and `s ≥ L k² M / π`,
`L³ ‖f‖ (ε₁ + ε₂ + ε₁ ε₂) ≤ 6 L³ M (L k² M / π) / s`. -/
theorem cgoError_le_inv {L k M m₁ m₂ nf s : ℝ} (hL : 0 < L) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁M : m₁ ≤ M) (hm₂M : m₂ ≤ M) (hnf0 : 0 ≤ nf) (hnf : nf ≤ 2 * M) (hs : 0 < s)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) :
    L ^ 3 * nf *
        (L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) +
          L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂) +
          L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) *
            (L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂))) ≤
      6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi) / s := by
  have hπ := Real.pi_pos
  have hM : 0 ≤ M := le_trans hm₁ hm₁M
  set a := L * k ^ 2 * M / Real.pi / s with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hs]; exact hsM
  have he₁ := cgoRatio_le (k := k) hL hm₁ hm₁M hs hsM
  have he₂ := cgoRatio_le (k := k) hL hm₂ hm₂M hs hsM
  have hπs : 0 < 2 * Real.pi * s := by positivity
  have hMs : L * k ^ 2 * M ≤ Real.pi * s := by
    rw [div_le_iff₀ hπ] at hsM; linarith
  have hd₁ : 0 < 2 * Real.pi * s - L * k ^ 2 * m₁ := by
    have : L * k ^ 2 * m₁ ≤ L * k ^ 2 * M :=
      mul_le_mul_of_nonneg_left hm₁M (by positivity)
    nlinarith
  have hd₂ : 0 < 2 * Real.pi * s - L * k ^ 2 * m₂ := by
    have : L * k ^ 2 * m₂ ≤ L * k ^ 2 * M :=
      mul_le_mul_of_nonneg_left hm₂M (by positivity)
    nlinarith
  have he₁0 : 0 ≤ L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) := by positivity
  have he₂0 : 0 ≤ L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂) := by positivity
  have hsum : L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) +
        L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂) +
        L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) *
          (L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂)) ≤ 3 * a := by
    have hprod : L * k ^ 2 * m₁ / (2 * Real.pi * s - L * k ^ 2 * m₁) *
        (L * k ^ 2 * m₂ / (2 * Real.pi * s - L * k ^ 2 * m₂)) ≤ a := by
      calc _ ≤ a * a := mul_le_mul he₁ he₂ he₂0 ha0
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha1 ha0
        _ = a := mul_one a
    linarith
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have hsum0 : 0 ≤ 3 * a := by positivity
  calc L ^ 3 * nf * _ ≤ L ^ 3 * nf * (3 * a) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L ^ 3 * (2 * M) * (3 * a) := by gcongr
    _ = 6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi) / s := by rw [ha]; ring

/-! ### Section 3: `L²` from a Fourier bound on a ball -/

/-- **`L²` norm from a Fourier bound on a ball plus a Sobolev tail.** If
`‖𝓕(1_X η)(ζ)‖ ≤ E` on `closedBall 0 ρ` and `∫ ‖ζ‖^{2α} ‖𝓕(1_X η)(ζ)‖² ≤ S_H²`, then
`‖1_X η‖_{L²(ℝ³)} ≤ √(4π/3) E ρ^{3/2} + S_H / ρ^α`. -/
theorem norm_contrastL2_le_of_fourier_ball {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {α S_H ρ E : ℝ}
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hρ : 0 < ρ) (hE : 0 ≤ E)
    (hF : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖𝓕 (contrastExt X η) ζ‖ ≤ E)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
      Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α := by
  have hF0 : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖(fun _ : R3 => (0 : ℂ)) ζ - 𝓕 (contrastExt X η) ζ‖ ≤ E := by
    intro ζ hζ
    rw [zero_sub, norm_neg]
    exact hF ζ hζ
  have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hE
    (aestronglyMeasurable_const) hF0
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int
    hsob_le
  simp only at hband htail
  set hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hE
    (aestronglyMeasurable_const) hF0
  set η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  set P := spectralProj (Metric.closedBall (0 : R3) ρ)
    (isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet) η_L2
  have hrec : ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem‖ = 0 := by
    unfold cgoBandlimitedRecon
    rw [show ‖(𝓕⁻ (hmem.toLp ((Metric.closedBall (0 : R3) ρ).indicator
          (fun _ : R3 => (0 : ℂ)))) : L2R 3)‖ =
        ‖hmem.toLp ((Metric.closedBall (0 : R3) ρ).indicator (fun _ : R3 => (0 : ℂ)))‖ from
        (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _]
    rw [Lp.norm_toLp]
    simp
  have hP : ‖P‖ ≤ Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) := by
    have h2 : ‖P‖ ≤ ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem - P‖ +
        ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem‖ := by
      have := norm_sub_le (cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem)
        (cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem - P)
      rw [sub_sub_cancel] at this
      linarith
    rw [hrec, add_zero] at h2
    exact h2.trans hband
  calc ‖η_L2‖ = ‖(η_L2 - P) + P‖ := by rw [sub_add_cancel]
    _ ≤ ‖η_L2 - P‖ + ‖P‖ := norm_add_le _ _
    _ ≤ S_H / ρ ^ α + Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) := add_le_add htail hP
    _ = _ := add_comm _ _

/-! ### Section 4: the logarithmic `L²` rate -/

/-- **Logarithmic `L²` stability from a CGO-type Fourier bound.** Let `ε = (log(1/ω))⁻¹` and
`ρ = ε^{-2/(2α+3)} = log(1/ω)^{2/(2α+3)}`. If for every `ζ` with `‖ζ‖ ≤ ρ` and every `s ≥ s₀`,
`s > 0`, `‖𝓕(1_X η)(ζ)‖ ≤ A e^{c s} ω + B / s`, then for `0 < ω < 1`, `ω ≤ e^{-2 c s₀}`,
`‖1_X η‖_{L²(ℝ³)} ≤ (√(4π/3)(A + 2cB) + S_H) ε^{2α/(2α+3)}`. -/
theorem norm_contrastL2_le_log_of_fourier_bound {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    {A B c s₀ ω α S_H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hωs : ω ≤ Real.exp (-(2 * c * s₀)))
    (hfour : ∀ ζ ∈ Metric.closedBall (0 : R3)
        (((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3)))),
      ∀ s : ℝ, s₀ ≤ s → 0 < s → ‖𝓕 (contrastExt X η) ζ‖ ≤ A * Real.exp (c * s) * ω + B / s)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
      (Real.sqrt (4 * Real.pi / 3) * (A + 2 * c * B) + S_H) *
        ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hlog : 0 < Real.log (1 / ω) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hω0, hω1⟩)
  set ε := (Real.log (1 / ω))⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.2 hlog
  set ρ := ε ^ (-(2 / (2 * α + 3))) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hE : 0 ≤ (A + 2 * c * B) * ε := by positivity
  have hF : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖𝓕 (contrastExt X η) ζ‖ ≤ (A + 2 * c * B) * ε := by
    intro ζ hζ
    have := le_log_rate_of_exp_add_inv hA hc hω0 hω1 hωs (hfour ζ hζ)
    rw [hεdef, ← div_eq_mul_inv]
    exact this
  have hL2 := norm_contrastL2_le_of_fourier_ball hX hR hXsub η hα hSH hρ hE hF hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * (A + 2 * c * B))
    (B := S_H) hα hε
  simp only at hbal
  calc _ ≤ Real.sqrt (4 * Real.pi / 3) * ((A + 2 * c * B) * ε) * ρ ^ ((3 : ℝ) / 2) +
        S_H / ρ ^ α := hL2
    _ = Real.sqrt (4 * Real.pi / 3) * (A + 2 * c * B) * ε * ρ ^ ((3 : ℝ) / 2) +
        S_H / ρ ^ α := by ring
    _ = _ := hbal

/-! ### Section 5: plane-wave far-field form -/

/-- **Logarithmic `L²` stability from noisy plane-wave far fields, given the dual Runge shape
(3D, passive media).** Let `η₁, η₂ ∈ L^∞(X)` be passive with `‖ηⱼ‖ ≤ M`, plane-wave far fields
within `δ` on `S² × S²`, quantitative dual Runge moduli `Φ₁`, `Φ₂` as in R1, and suppose the
composed dual Runge term of `norm_fourier_sub_le_of_noisy_farField_passive` is at most
`A e^{c s} ω` for `‖ξ‖ ≤ 2πρ` and `s ≥ L k² M / π` (`ρ = log(1/ω)^{2/(2α+3)}`; this is the
hypothesis rung R3 discharges). Then for `0 < ω < 1`, `ω ≤ e^{-2c L k² M / π}`,
`‖1_X (η₁ - η₂)‖_{L²(ℝ³)} ≤ (√(4π/3)(A + 2c · 6L³M(Lk²M/π)) + S_H) (log(1/ω))^{-2α/(2α+3)}`. -/
theorem norm_sub_le_log_of_noisy_farField_passive {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) {M : ℝ}
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Φ₁ Φ₂ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
      (fun ξ _ hs => admissible_cgoVec2 ξ k hs) (by linarith : 0 < L) Φ₁)
    (hΦ₂ : NoisyDualRunge k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
      (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L) Φ₂)
    {A c ω α S_H : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hωs : ω ≤ Real.exp (-(2 * c * (L * k ^ 2 * M / Real.pi))))
    (hmod : ∀ (ξ : R3) (s : ℝ) (hs : 0 < s), L * k ^ 2 * M / Real.pi ≤ s →
      ‖ξ‖ ≤ 2 * Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) →
      Φ₂ ξ s (Φ₁ ξ s (4 * Real.pi * δ / k ^ 2)
          (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
            (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
              ((volume : Measure R3).restrict X)).toReal))
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
            (by linarith : 0 < L))) 2 ((volume : Measure R3).restrict X)).toReal) ≤
        A * Real.exp (c * s) * ω)
    (hsob_int : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      (Real.sqrt (4 * Real.pi / 3) *
          (A + 2 * c * (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H) *
        ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hπ := Real.pi_pos
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hM₁
  have hB : 0 ≤ 6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi) := by positivity
  refine norm_contrastL2_le_log_of_fourier_bound hX hR hXsub (η₁ - η₂) hA hB hc hα hSH hω0 hω1
    hωs ?_ hsob_int hsob_le
  intro ζ hζ s hs₀ hs
  have hthr : ∀ m : ℝ, m ≤ M → L * k ^ 2 * m / (2 * Real.pi) < s := by
    intro m hm
    have h1 : L * k ^ 2 * m / (2 * Real.pi) ≤ L * k ^ 2 * M / (2 * Real.pi) := by
      have : L * k ^ 2 * m ≤ L * k ^ 2 * M := mul_le_mul_of_nonneg_left hm (by positivity)
      exact div_le_div_of_nonneg_right this (by positivity)
    have h2 : L * k ^ 2 * M / (2 * Real.pi) = (L * k ^ 2 * M / Real.pi) / 2 := by
      field_simp
    linarith
  have hξ : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) = ζ := by
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hR1 := norm_fourier_sub_le_of_noisy_farField_passive hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata
    hRL hΦ₁ hΦ₂ ((2 * Real.pi) • ζ) hs (hthr _ hM₁) (hthr _ hM₂)
  rw [hξ] at hR1
  have hnorm : ‖(2 * Real.pi) • ζ‖ ≤
      2 * Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖ζ‖ ≤ ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hm := hmod ((2 * Real.pi) • ζ) s hs hs₀ hnorm
  have herr := cgoError_le_inv (k := k) hL (norm_nonneg η₁) (norm_nonneg η₂) hM₁ hM₂
    (norm_nonneg (η₁ - η₂)) ((norm_sub_le η₁ η₂).trans (by linarith)) hs hs₀
  linarith

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
