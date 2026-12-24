/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Sobolev-scaling stability exponents: aligned `H^α` classes in 2D and 3D (AF7)

This file puts the 2D noisy plane-wave stability results (#854 full aperture, #861 open arcs) and
the 3D ones (`NoisyStabilityExplicitRate3D`, `LimitedApertureStability3D`) on one `H^α` footing
and one statement shape, and records exactly which exponent depends on the regularity `α`.

* **One `H^α` predicate** (`HasSobolevBound α S f`): `ζ ↦ ‖ζ‖^{2α} ‖𝓕 f ζ‖²` is integrable with
  integral `≤ S²`, on any finite-dimensional real inner product space. This is the hypothesis
  form of `NoisyStabilityExplicitRate3D`. `HasSobolevBound.of_ae_sub`: a difference of two
  `L¹ ∩ L²` functions with bound `S` has bound `2S`.
* **Classes.** `InSobolevClass3D X M α S_H η` (passive, `‖η‖_∞ ≤ M`, `H^α` bound on `1_X η`) and
  `InSobolevClass2D ρ L M α S_H η` (the #854 class `Lip_c(D_ρ)`, `Lip ≤ L`, `|η| ≤ M`, passive,
  and the same `H^α` bound on `η`). `hasSobolevBound_sub` in both dimensions.
* **Interpolation** (`HasSobolevBound.integral_weighted_le`, `le_mul_rpow_of_split`): for
  `0 ≤ s ≤ α` and every `t > 0`, `∫ ‖ζ‖^{2s} |𝓕 f|² ≤ t^{2s} ‖f‖²_{L²} + t^{2(s-α)} S²`. So an
  `L²` rate `ℓ^{-θ}`, `ℓ = log (1/δ)`, gives the `Ḣ^s` rate `ℓ^{-θ (1 - s/α)}`
  (`sobolevScaleExponent θ α s`).
* **Log-type wrapper** (`SobolevLogStabilityBound Adm err C θ δ₀`): `err ≤ C (log 1/δ)^{-θ}` for
  all admissible pairs at noise `0 < δ ≤ δ₀ < 1`. `tendsto_logModulus`: the modulus tends to `0`
  as `δ → 0⁺`; `SobolevLogStabilityBound.exists_noiseLevel`: a uniform vanishing modulus;
  `SobolevLogStabilityBound.sq_le`: the squared form `err² ≤ C² (log 1/δ)^{-2θ}`.
* **2D** (`θ = theta2D = 1/44` for the `L²` norm, `1/22` for its square):
  `sobolevLogStabilityBound_full2D` (`S¹ × S¹`), `sobolevLogStabilityBound_arcs2D` (two open
  arcs), the squared forms `integral_norm_sq_sub_le_full2D`, `integral_norm_sq_sub_le_arcs2D`,
  and the `Ḣ^s` forms `integral_weighted_fourier_sub_le_full2D`,
  `integral_weighted_fourier_sub_le_arcs2D`.
* **3D** (`θ = rateExponent α γ = 2α/((2α+3)(1+γ)²)`): `norm_sub_le_log_full3D`,
  `norm_sub_le_log_caps3D` (`log (k²/(4πδ))` and `log (k²/(4π capRate δ))` converted to
  `log (1/δ)`, closed-form constants and thresholds), `sobolevLogStabilityBound_full3D`,
  `sobolevLogStabilityBound_caps3D`, and the `Ḣ^s` form `integral_weighted_fourier_sub_le_full3D`.
* **Exponent facts.** `rateExponent_pos'`, `rateExponent_strictMonoOn`,
  `tendsto_rateExponent_nhdsGT_zero` (`→ 0` as `α → 0⁺`), `tendsto_rateExponent_atTop`
  (`→ (1+γ)^{-2}`), `rateExponent_lt_two_thirds`; `sobolevScaleExponent_pos`,
  `sobolevScaleExponent_le`, `sobolevScaleExponent_strictMonoOn`,
  `tendsto_sobolevScaleExponent_atTop` (`→ θ`), `tendsto_sobolevScaleExponent_nhdsGT`
  (`→ 0` as `α → s⁺`); the ratios to `α/2`: `half_div_theta2D`, `half_div_rateExponent`,
  `theta2D_le_half_iff`, `rateExponent_le_half_iff`.

## Honest scope

* **The 2D `L²` exponent does not scale with `α`; no `α`-dependent `θ_2D(α)` is claimed.** The
  exponent `1/22` (squared norm) is set as follows. R5 (`NoisyPlaneWaveStabilityAssembly2D`)
  gives `k⁴‖η₁ - η₂‖² ≤ 8R²((2τ/π)(k²β + Dτ^{-12/11}))² + K/√τ`.
  - `D τ^{-12/11}` is Bukhgeim's oscillatory remainder: the decay `σ^{-6/11}` of
    `∂̄⁻¹(e^{2iσψ} f)` (`BukhgeimRemainderDecay2D`, `BukhgeimSobolevDecay2D`), which needs
    `W^{1,2}` data and does not improve with `H^α`. `(τ · τ^{-12/11})² = τ^{-2/11}` is the
    dominant term.
  - `K/√τ` is the centre-average error `‖a E_a q - q‖²_{L²} ≤ 32πR³L²/√a` for Lipschitz `q`,
    `a = 2τ/π` (`BukhgeimQuantitativeStationaryPhase2D`). This is the only step where `H^α` could
    enter: the convolution has a unimodular multiplier, which would give `a^{-α}` for `α ≤ 2`.
    That multiplier is not formalised here, and the gain would not help: `τ^{-1/2} ≤ τ^{-2/11}`
    already.
  - `τ = γ ℓ^{1/4}` (`exists_cgo_parameter`): the dual Runge modulus loses a square root at each
    of its two stages.
  Hence `(2/11)·(1/4) = 1/22` for every `α`. Also, `Lip_c` functions are already in `H^1`, so
  for `α ≤ 1` the `H^α` hypothesis of `InSobolevClass2D` only fixes the value of `S_H`. A truly
  `α`-scaling 2D `L²` exponent would need a 2D Fourier-ball recovery of `𝓕(η₁ - η₂)` (as in 3D)
  or a Bukhgeim remainder that improves with regularity. Neither is in the repository.
* **What does scale with `α`.** In both dimensions the `Ḣ^s` seminorm of `η₁ - η₂`
  (`0 ≤ s ≤ α`) is stable with exponent `θ (1 - s/α)` (squared: `2θ(1 - s/α)`). This exponent
  strictly increases in `α`, tends to `θ` as `α → ∞` and to `0` as `α → s⁺`. It is plain
  interpolation of the proved `L²` rate against the `H^α` bound, not a better `L²` rate.
* **3D.** `rateExponent α γ = 2α/(2α+3) · (1+γ)^{-2}`. The factor `2α/(2α+3)` balances the
  Fourier ball (`|B_ρ| ∝ ρ³`, pointwise CGO bound) against the `H^α` tail `ρ^{-α}`
  (`NoisyPlaneWaveLogRate3D.norm_contrastL2_le_log_of_fourier_bound`). The factor `(1+γ)^{-2}`
  comes from the two spectral cuts with `log u ≤ u^γ/γ`.
* **Gap to the Mandache exponent `α/2`.** The repository's lower bound
  (`MandacheLogStabilityOptimalityND.gaussian_farField_mandache_log_minimax_lower_bound_ND`) is
  `Ω((log k²/δ)^{-α/2})`. It is for `H^α` Gaussian packets (not compactly supported) and **Born**
  far-field data, so it is not a lower bound for the classes here and no comparison theorem is
  proved. The ratios are `(α/2)/θ_2D = 22α` (`half_div_theta2D`) and
  `(α/2)/θ_3D = (2α+3)(1+γ)²/4` (`half_div_rateExponent`). By `rateExponent_le_half_iff`,
  `θ_3D > α/2` exactly when `(2α+3)(1+γ)² < 4`, for example for small `α` and `γ`; and
  `θ_2D > α/2` exactly when `α < 1/22` (`theta2D_le_half_iff`). This confirms that the two
  bounds are for different classes and data: the upper bounds use compact support, `L^∞` (and,
  in 2D, Lipschitz) control that the Gaussian packets do not have.
* **Not attacked.** An `α`-dependent 2D `L²` exponent (see above). The `H^α` multiplier estimate
  for the Bukhgeim centre average. Optimality of any exponent here. The Mandache lower bound for
  the compactly supported classes of this file. The 3D limited-aperture `Ḣ^s` form (only the
  full-aperture 3D `Ḣ^s` form is stated). Numerical values of the constants, which inherit the
  sizes of #854, #861, R6a and #827.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent

open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-! ### Section 1: the `H^α` predicate on a finite-dimensional space -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The `H^α` bound** in the weighted Plancherel form of `NoisyStabilityExplicitRate3D`:
`ζ ↦ ‖ζ‖^{2α} ‖𝓕 f ζ‖²` is integrable and `∫ ‖ζ‖^{2α} ‖𝓕 f ζ‖² ≤ S²`. -/
def HasSobolevBound (α S : ℝ) (f : V → ℂ) : Prop :=
  Integrable (fun ζ : V => ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) ∧
    ∫ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 ≤ S ^ 2

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The Fourier transform of a difference of integrable functions. -/
theorem fourier_sub_apply {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (f - g) w = 𝓕 f w - 𝓕 g w := by
  simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff w).2 hf)
    ((Real.fourierIntegral_convergent_iff w).2 hg)

/-- **Closure under differences.** If `h = f - g` a.e., `f, g ∈ L¹ ∩ L²` and both have `H^α`
bound `S`, then `h` has `H^α` bound `2S`. -/
theorem HasSobolevBound.of_ae_sub {f g h : V → ℂ} {α S : ℝ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) (hg1 : Integrable g) (hg2 : MemLp g 2) (hh : h =ᵐ[volume] f - g)
    (Hf : HasSobolevBound α S f) (Hg : HasSobolevBound α S g) :
    HasSobolevBound α (2 * S) h := by
  have hh1 : Integrable h := (hf1.sub hg1).congr hh.symm
  have hh2 : MemLp h 2 := (hf2.sub hg2).ae_eq hh.symm
  have hF : ∀ ζ, 𝓕 h ζ = 𝓕 f ζ - 𝓕 g ζ := fun ζ => by
    rw [Real.fourier_congr_ae hh ζ, fourier_sub_apply hf1 hg1]
  have hpt : ∀ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 h ζ‖ ^ 2 ≤
      2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) + 2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 g ζ‖ ^ 2) := fun ζ => by
    rw [hF]
    have hw : 0 ≤ ‖ζ‖ ^ (2 * α) := Real.rpow_nonneg (norm_nonneg _) _
    calc ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ - 𝓕 g ζ‖ ^ 2
        ≤ ‖ζ‖ ^ (2 * α) * (2 * ‖𝓕 f ζ‖ ^ 2 + 2 * ‖𝓕 g ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sub_sq_le _ _) hw
      _ = _ := by ring
  have hbd : Integrable (fun ζ : V =>
      2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) + 2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 g ζ‖ ^ 2)) :=
    (Hf.1.const_mul 2).add (Hg.1.const_mul 2)
  have hmeas : AEStronglyMeasurable (fun ζ : V => ‖ζ‖ ^ (2 * α) * ‖𝓕 h ζ‖ ^ 2) volume :=
    (measurable_norm.pow_const _).aestronglyMeasurable.mul
      ((memLp_two_fourier hh1 hh2).aestronglyMeasurable.norm.pow 2)
  have hint : Integrable (fun ζ : V => ‖ζ‖ ^ (2 * α) * ‖𝓕 h ζ‖ ^ 2) :=
    hbd.mono' hmeas (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ζ)
  refine ⟨hint, ?_⟩
  calc ∫ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 h ζ‖ ^ 2
      ≤ ∫ ζ : V, (2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) +
          2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 g ζ‖ ^ 2)) := integral_mono hint hbd hpt
    _ = 2 * (∫ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) +
          2 * ∫ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 g ζ‖ ^ 2 := by
      rw [integral_add (Hf.1.const_mul 2) (Hg.1.const_mul 2), integral_const_mul,
        integral_const_mul]
    _ ≤ (2 * S) ^ 2 := by nlinarith [Hf.2, Hg.2]

/-- Pointwise splitting: for `r ≥ 0`, `t > 0`, `0 ≤ s ≤ α`,
`r^{2s} ≤ t^{2s} + t^{2(s-α)} r^{2α}`. -/
theorem rpow_two_mul_le_split {r t s α : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (hs : 0 ≤ s)
    (hsα : s ≤ α) : r ^ (2 * s) ≤ t ^ (2 * s) + t ^ (2 * (s - α)) * r ^ (2 * α) := by
  rcases le_or_gt r t with hrt | htr
  · have h1 := Real.rpow_le_rpow hr hrt (by linarith : (0 : ℝ) ≤ 2 * s)
    have h2 : 0 ≤ t ^ (2 * (s - α)) * r ^ (2 * α) := by positivity
    linarith
  · have hr0 : 0 < r := ht.trans htr
    have h1 : r ^ (2 * s) = r ^ (2 * (s - α)) * r ^ (2 * α) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have h2 : r ^ (2 * (s - α)) ≤ t ^ (2 * (s - α)) :=
      Real.rpow_le_rpow_of_nonpos ht htr.le (by linarith)
    have h3 : 0 ≤ r ^ (2 * α) := by positivity
    have h4 : 0 ≤ t ^ (2 * s) := by positivity
    calc r ^ (2 * s) = r ^ (2 * (s - α)) * r ^ (2 * α) := h1
      _ ≤ t ^ (2 * (s - α)) * r ^ (2 * α) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ _ := le_add_of_nonneg_left h4

/-- **Interpolation between `L²` and `H^α`.** For `f ∈ L¹ ∩ L²` with `H^α` bound `S`,
`0 ≤ s ≤ α` and `t > 0`: `∫ ‖ζ‖^{2s} ‖𝓕 f ζ‖² ≤ t^{2s} ∫ ‖f‖² + t^{2(s-α)} S²`. -/
theorem HasSobolevBound.integral_weighted_le {f : V → ℂ} {α S s t : ℝ}
    (hS : HasSobolevBound α S f) (hf1 : Integrable f) (hf2 : MemLp f 2) (hs : 0 ≤ s)
    (hsα : s ≤ α) (ht : 0 < t) :
    ∫ ζ : V, ‖ζ‖ ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 ≤
      t ^ (2 * s) * (∫ x : V, ‖f x‖ ^ 2) + t ^ (2 * (s - α)) * S ^ 2 := by
  have hF2 : Integrable (fun ζ : V => ‖𝓕 f ζ‖ ^ 2) :=
    (memLp_two_fourier hf1 hf2).integrable_norm_pow two_ne_zero
  have hg : Integrable (fun ζ : V => t ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 +
      t ^ (2 * (s - α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2)) :=
    (hF2.const_mul _).add (hS.1.const_mul _)
  have hpt : ∀ ζ : V, ‖ζ‖ ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 ≤ t ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 +
      t ^ (2 * (s - α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2) := fun ζ => by
    have h := rpow_two_mul_le_split (norm_nonneg ζ) ht hs hsα
    calc ‖ζ‖ ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2
        ≤ (t ^ (2 * s) + t ^ (2 * (s - α)) * ‖ζ‖ ^ (2 * α)) * ‖𝓕 f ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring
  have hnn : 0 ≤ᵐ[volume] fun ζ : V => ‖ζ‖ ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 :=
    ae_of_all _ fun ζ => by simp only [Pi.zero_apply]; positivity
  calc ∫ ζ : V, ‖ζ‖ ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2
      ≤ ∫ ζ : V, (t ^ (2 * s) * ‖𝓕 f ζ‖ ^ 2 +
          t ^ (2 * (s - α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2)) :=
        integral_mono_of_nonneg hnn hg (ae_of_all _ hpt)
    _ = t ^ (2 * s) * (∫ ζ : V, ‖𝓕 f ζ‖ ^ 2) +
          t ^ (2 * (s - α)) * ∫ ζ : V, ‖ζ‖ ^ (2 * α) * ‖𝓕 f ζ‖ ^ 2 := by
      rw [integral_add (hF2.const_mul _) (hS.1.const_mul _), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := by
      rw [integral_norm_sq_fourier_eq hf1 hf2]
      have : 0 ≤ t ^ (2 * (s - α)) := by positivity
      gcongr
      exact hS.2

/-- The `L²` norm of `MemLp.toLp` squared is the integral of `‖f‖²`. -/
theorem norm_toLp_sq_eq_integral {f : V → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : V, ‖f x‖ ^ 2 := by
  have h1 : ‖hf.toLp f‖ ^ 2 = RCLike.re (inner ℂ (hf.toLp f) (hf.toLp f)) :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hx]

end Generic

/-! ### Section 2: real arithmetic of logarithmic rates -/

section RealRate

/-- `log (1/δ) > 0` for `0 < δ < 1`. -/
theorem log_inv_pos_of_lt_one {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) : 0 < Real.log δ⁻¹ :=
  Real.log_pos ((one_lt_inv₀ hδ).2 h1)

/-- `ℓ^{-2θ} = (ℓ^{-θ})²` for `ℓ ≥ 0`. -/
theorem rpow_neg_two_mul {ℓ θ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ ^ (-(2 * θ)) = (ℓ ^ (-θ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ]; congr 1; push_cast; ring

/-- Square root of a squared-norm rate: `E ≤ C ℓ^{-2θ}` gives `√E ≤ √C ℓ^{-θ}`. -/
theorem sqrt_le_of_le_mul_rpow {E C ℓ θ : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (h : E ≤ C * ℓ ^ (-(2 * θ))) : √E ≤ √C * ℓ ^ (-θ) := by
  calc √E ≤ √(C * ℓ ^ (-(2 * θ))) := Real.sqrt_le_sqrt h
    _ = √C * ℓ ^ (-θ) := by
      rw [rpow_neg_two_mul hℓ, Real.sqrt_mul hC, Real.sqrt_sq (Real.rpow_nonneg hℓ _)]

/-- Square of a norm rate: `0 ≤ e ≤ C ℓ^{-θ}` gives `e² ≤ C² ℓ^{-2θ}`. -/
theorem sq_le_of_le_mul_rpow {e C ℓ θ : ℝ} (he : 0 ≤ e) (hℓ : 0 ≤ ℓ)
    (h : e ≤ C * ℓ ^ (-θ)) : e ^ 2 ≤ C ^ 2 * ℓ ^ (-(2 * θ)) := by
  rw [rpow_neg_two_mul hℓ, ← mul_pow]
  exact pow_le_pow_left₀ he h 2

/-- A rescaled logarithm: `c ℓ ≤ ℓ'` gives `ℓ'^{-θ} ≤ c^{-θ} ℓ^{-θ}`. -/
theorem rpow_neg_le_of_mul_le {c ℓ ℓ' θ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hθ : 0 ≤ θ)
    (h : c * ℓ ≤ ℓ') : ℓ' ^ (-θ) ≤ c ^ (-θ) * ℓ ^ (-θ) := by
  rw [← Real.mul_rpow hc.le hℓ.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hℓ) h (by linarith)

/-- `x ≤ a²` gives `(1/2) log (1/x) ≤ log (a/x)`. -/
theorem half_log_inv_le_log_div {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hxa : x ≤ a ^ 2) :
    1 / 2 * Real.log x⁻¹ ≤ Real.log (a / x) := by
  have h1 : Real.log x ≤ 2 * Real.log a := by
    have := Real.log_le_log hx hxa
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  rw [Real.log_inv, Real.log_div ha.ne' hx.ne']
  linarith

/-- A Hölder data level: `δ^{κ/2} A ≤ 1` gives `(κ/2) log (1/δ) ≤ log (1/(δ^κ A))`. -/
theorem half_mul_log_inv_le {δ κ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (h : δ ^ (κ / 2) * A ≤ 1) : κ / 2 * Real.log δ⁻¹ ≤ Real.log (δ ^ κ * A)⁻¹ := by
  have h1 : Real.log (δ ^ (κ / 2) * A) ≤ 0 :=
    Real.log_nonpos (mul_pos (Real.rpow_pos_of_pos hδ _) hA).le h
  rw [Real.log_mul (Real.rpow_pos_of_pos hδ _).ne' hA.ne', Real.log_rpow hδ] at h1
  rw [Real.log_inv, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hδ _).ne' hA.ne',
    Real.log_rpow hδ]
  linarith

/-- **Interpolated rate.** If `W ≤ t^{2s} E + t^{2(s-α)} S²` for every `t > 0` and
`E ≤ C ℓ^{-θ}` with `ℓ > 0`, `α > 0`, then `W ≤ (C + S²) ℓ^{-θ(1 - s/α)}`
(take `t = ℓ^{θ/(2α)}`). -/
theorem le_mul_rpow_of_split {W E C S ℓ θ α s : ℝ} (hℓ : 0 < ℓ) (hα : 0 < α)
    (hsplit : ∀ t : ℝ, 0 < t → W ≤ t ^ (2 * s) * E + t ^ (2 * (s - α)) * S ^ 2)
    (hE : E ≤ C * ℓ ^ (-θ)) : W ≤ (C + S ^ 2) * ℓ ^ (-(θ * (1 - s / α))) := by
  have hα' : α ≠ 0 := hα.ne'
  have ht0 : 0 < ℓ ^ (θ / (2 * α)) := Real.rpow_pos_of_pos hℓ _
  have h1 : (ℓ ^ (θ / (2 * α))) ^ (2 * s) = ℓ ^ (θ * s / α) := by
    rw [← Real.rpow_mul hℓ.le]; congr 1; field_simp
  have h2 : (ℓ ^ (θ / (2 * α))) ^ (2 * (s - α)) = ℓ ^ (-(θ * (1 - s / α))) := by
    rw [← Real.rpow_mul hℓ.le]; congr 1; field_simp; ring
  have h3 : ℓ ^ (θ * s / α) * ℓ ^ (-θ) = ℓ ^ (-(θ * (1 - s / α))) := by
    rw [← Real.rpow_add hℓ]; congr 1; field_simp; ring
  have hmain := hsplit _ ht0
  rw [h1, h2] at hmain
  have hp : 0 ≤ ℓ ^ (θ * s / α) := (Real.rpow_pos_of_pos hℓ _).le
  calc W ≤ ℓ ^ (θ * s / α) * E + ℓ ^ (-(θ * (1 - s / α))) * S ^ 2 := hmain
    _ ≤ ℓ ^ (θ * s / α) * (C * ℓ ^ (-θ)) + ℓ ^ (-(θ * (1 - s / α))) * S ^ 2 := by gcongr
    _ = (C + S ^ 2) * ℓ ^ (-(θ * (1 - s / α))) := by rw [← h3]; ring

end RealRate

/-! ### Section 3: the logarithmic-type stability wrapper -/

section Wrapper

/-- **Logarithmic-type stability bound.** For an admissibility relation `Adm δ x y` (both in the
a priori class, data within `δ`) and an error `err x y`: `0 < θ`, `0 < δ₀ < 1`, and
`err x y ≤ C (log 1/δ)^{-θ}` for every admissible pair at noise `0 < δ ≤ δ₀`. -/
def SobolevLogStabilityBound {E : Type*} (Adm : ℝ → E → E → Prop) (err : E → E → ℝ)
    (C θ δ₀ : ℝ) : Prop :=
  0 < θ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ x y : E, Adm δ x y → err x y ≤ C * (Real.log δ⁻¹) ^ (-θ)

/-- **The logarithmic modulus vanishes:** `C (log 1/δ)^{-θ} → 0` as `δ → 0⁺`, for `θ > 0`. -/
theorem tendsto_logModulus (C : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun δ : ℝ => C * (Real.log δ⁻¹) ^ (-θ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => Real.log δ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h2 := ((tendsto_rpow_neg_atTop hθ).comp h1).const_mul C
  rw [mul_zero] at h2
  exact h2

/-- **Uniform vanishing modulus.** A logarithmic-type bound gives, for every `ε > 0`, a noise
level `δ₁ > 0` below which every admissible pair has error at most `ε`. -/
theorem SobolevLogStabilityBound.exists_noiseLevel {E : Type*} {Adm : ℝ → E → E → Prop}
    {err : E → E → ℝ} {C θ δ₀ : ℝ} (h : SobolevLogStabilityBound Adm err C θ δ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∀ x y : E, Adm δ x y → err x y ≤ ε := by
  obtain ⟨hθ, hδ₀, -, hb⟩ := h
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * (Real.log δ⁻¹) ^ (-θ) < ε :=
    tendsto_logModulus C hθ (Iio_mem_nhds hε)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : 0 < u := hu
  refine ⟨min δ₀ (u / 2), lt_min hδ₀ (half_pos hu0), fun δ hδ hδ₁ x y hxy => ?_⟩
  have hδu : δ ∈ Ioo 0 u := ⟨hδ, (hδ₁.trans (min_le_right _ _)).trans_lt (half_lt_self hu0)⟩
  exact (hb δ hδ (hδ₁.trans (min_le_left _ _)) x y hxy).trans (hsub hδu).le

/-- **Squared form** of a logarithmic-type bound for a nonnegative error:
`err² ≤ C² (log 1/δ)^{-2θ}`. -/
theorem SobolevLogStabilityBound.sq_le {E : Type*} {Adm : ℝ → E → E → Prop}
    {err : E → E → ℝ} {C θ δ₀ : ℝ} (h : SobolevLogStabilityBound Adm err C θ δ₀)
    (herr : ∀ x y : E, 0 ≤ err x y) {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) {x y : E}
    (hxy : Adm δ x y) : err x y ^ 2 ≤ C ^ 2 * (Real.log δ⁻¹) ^ (-(2 * θ)) :=
  sq_le_of_le_mul_rpow (herr x y) (log_inv_pos_of_lt_one hδ (hδ₀.trans_lt h.2.2.1)).le
    (h.2.2.2 δ hδ hδ₀ x y hxy)

end Wrapper

/-! ### Section 4: the exponents -/

section Exponents

open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-- **The 2D exponent** for the `L²` norm: `θ_2D = 1/44` (`1/22` for the squared norm, #854).
It does not depend on `α` (see the module docstring). -/
def theta2D : ℝ := 1 / 44

theorem theta2D_pos : 0 < theta2D := by norm_num [theta2D]

theorem two_mul_theta2D : 2 * theta2D = 1 / 22 := by norm_num [theta2D]

/-- **The `Ḣ^s` exponent** obtained by interpolating an `L²` exponent `θ` against an `H^α`
bound: `θ (1 - s/α)`. -/
def sobolevScaleExponent (θ α s : ℝ) : ℝ := θ * (1 - s / α)

theorem sobolevScaleExponent_zero (θ α : ℝ) : sobolevScaleExponent θ α 0 = θ := by
  simp [sobolevScaleExponent]

theorem sobolevScaleExponent_pos {θ α s : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hsα : s < α) :
    0 < sobolevScaleExponent θ α s := by
  have : s / α < 1 := (div_lt_one hα).2 hsα
  unfold sobolevScaleExponent
  exact mul_pos hθ (by linarith)

theorem sobolevScaleExponent_le {θ α s : ℝ} (hθ : 0 ≤ θ) (hα : 0 < α) (hs : 0 ≤ s) :
    sobolevScaleExponent θ α s ≤ θ := by
  have : 0 ≤ s / α := div_nonneg hs hα.le
  unfold sobolevScaleExponent
  nlinarith

/-- The `Ḣ^s` exponent strictly increases with the regularity `α`. -/
theorem sobolevScaleExponent_strictMonoOn {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    StrictMonoOn (fun α => sobolevScaleExponent θ α s) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have : s / b < s / a := div_lt_div_of_pos_left hs ha0 hab
  simp only [sobolevScaleExponent]
  nlinarith

/-- As `α → ∞` the `Ḣ^s` exponent tends to the `L²` exponent `θ`. -/
theorem tendsto_sobolevScaleExponent_atTop (θ s : ℝ) :
    Tendsto (fun α => sobolevScaleExponent θ α s) atTop (𝓝 θ) := by
  have h : Tendsto (fun α : ℝ => s / α) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h2 := (h1.sub h).const_mul θ
  simp only [sub_zero, mul_one] at h2
  exact h2

/-- As `α → s⁺` the `Ḣ^s` exponent tends to `0`. -/
theorem tendsto_sobolevScaleExponent_nhdsGT (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun α => sobolevScaleExponent θ α s) (𝓝[>] s) (𝓝 0) := by
  have hc : ContinuousAt (fun α => sobolevScaleExponent θ α s) s :=
    continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.div continuousAt_id hs.ne'))
  have hv : sobolevScaleExponent θ s s = 0 := by
    simp [sobolevScaleExponent, div_self hs.ne']
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))
  rwa [hv] at h

theorem rateExponent_pos' {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) : 0 < rateExponent α γ := by
  unfold rateExponent; positivity

/-- The 3D exponent is below `2α/3`. -/
theorem rateExponent_lt_two_thirds {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    rateExponent α γ < 2 * α / 3 := by
  unfold rateExponent
  have h1 : 2 * α / (2 * α + 3) < 2 * α / 3 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) (by linarith)
  have h2 : (1 / (1 + γ)) ^ 2 < 1 := by
    have : 1 / (1 + γ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h0 : 0 < 1 / (1 + γ) := by positivity
    nlinarith
  have h3 : 0 < 2 * α / (2 * α + 3) := by positivity
  nlinarith

/-- The 3D exponent strictly increases with `α`. -/
theorem rateExponent_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (fun α => rateExponent α γ) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : 2 * a / (2 * a + 3) < 2 * b / (2 * b + 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : 0 < (1 / (1 + γ)) ^ 2 := by positivity
  simp only [rateExponent]
  exact mul_lt_mul_of_pos_right h1 h2

/-- As `α → 0⁺` the 3D exponent tends to `0`. -/
theorem tendsto_rateExponent_nhdsGT_zero (γ : ℝ) :
    Tendsto (fun α => rateExponent α γ) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun α => rateExponent α γ) 0 := by
    unfold rateExponent
    exact ((continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      (by norm_num)).mul continuousAt_const
  have hv : rateExponent 0 γ = 0 := by simp [rateExponent]
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [hv] at h

/-- As `α → ∞` the 3D exponent tends to `(1+γ)^{-2}`. -/
theorem tendsto_rateExponent_atTop (γ : ℝ) :
    Tendsto (fun α => rateExponent α γ) atTop (𝓝 ((1 / (1 + γ)) ^ 2)) := by
  have h3 : Tendsto (fun α : ℝ => 3 / (2 * α + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 3 (tendsto_id.const_mul_atTop two_pos))
  have h1 : Tendsto (fun α : ℝ => (1 - 3 / (2 * α + 3)) * (1 / (1 + γ)) ^ 2) atTop
      (𝓝 ((1 / (1 + γ)) ^ 2)) := by
    have h0 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have := (h0.sub h3).mul_const ((1 / (1 + γ)) ^ 2)
    simpa only [sub_zero, one_mul] using this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  simp only [rateExponent]
  congr 1
  field_simp
  ring

/-- The ratio of the Mandache-type exponent `α/2` to the 2D exponent: `22α`. -/
theorem half_div_theta2D (α : ℝ) : α / 2 / theta2D = 22 * α := by
  norm_num [theta2D]; ring

/-- The ratio of the Mandache-type exponent `α/2` to the 3D exponent:
`(2α+3)(1+γ)²/4`. -/
theorem half_div_rateExponent {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    α / 2 / rateExponent α γ = (2 * α + 3) * (1 + γ) ^ 2 / 4 := by
  have h1 : (1 + γ) ≠ 0 := by positivity
  have h2 : 2 * α + 3 ≠ 0 := by positivity
  unfold rateExponent
  field_simp
  norm_num

/-- `θ_2D ≤ α/2` exactly when `α ≥ 1/22`. -/
theorem theta2D_le_half_iff (α : ℝ) : theta2D ≤ α / 2 ↔ 1 / 22 ≤ α := by
  unfold theta2D; constructor <;> intro h <;> linarith

/-- `θ_3D ≤ α/2` exactly when `(2α+3)(1+γ)² ≥ 4`. -/
theorem rateExponent_le_half_iff {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    rateExponent α γ ≤ α / 2 ↔ 4 ≤ (2 * α + 3) * (1 + γ) ^ 2 := by
  have h1 : 0 < (1 + γ) ^ 2 := by positivity
  have h2 : 0 < 2 * α + 3 := by positivity
  have he : rateExponent α γ = 2 * α / ((2 * α + 3) * (1 + γ) ^ 2) := by
    unfold rateExponent; field_simp
  rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end Exponents

/-! ### Section 5: the 2D class and the 2D bounds -/

section TwoD

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-- **The 2D `H^α` class:** the #854 class (`Lip_c(D_ρ)`, Lipschitz constant `≤ L`, `|η| ≤ M`,
passive) with the `H^α` bound `S_H` on `η`. -/
structure InSobolevClass2D (ρ : ℝ) (L M : ℝ≥0) (α S_H : ℝ) (η : ℂ → ℂ) : Prop where
  isLipc : IsLipc ρ η
  lipschitz : LipschitzWith L η
  bound : ∀ z, ‖η z‖ ≤ M
  passive : ∀ z, 0 ≤ (η z).im
  sobolev : HasSobolevBound α S_H η

/-- Plane-wave far fields of `η₁, η₂` within `δ` on `S¹ × S¹`. -/
def FarFieldClose2D {k : ℝ} (hk : 0 < k) (ρ : ℝ) (η₁ η₂ : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
    ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
        (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
        (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
      δ

/-- Plane-wave far fields within `δ` for incidence in the open arc `{|θ - p| < ε}` and
observation in the open arc `{|θ' - p'| < ε'}`. -/
def ArcFarFieldClose2D {k : ℝ} (hk : 0 < k) (ρ : ℝ) (p p' : R2) (ε ε' : ℝ) (η₁ η₂ : ℂ → ℂ)
    (δ : ℝ) : Prop :=
  ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
    ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤ δ

variable {ρ : ℝ} {L M : ℝ≥0} {α S_H : ℝ} {η η₁ η₂ : ℂ → ℂ}

theorem InSobolevClass2D.integrable (h : InSobolevClass2D ρ L M α S_H η) : Integrable η :=
  h.isLipc.continuous.integrable_of_hasCompactSupport h.isLipc.hasCompactSupport

theorem InSobolevClass2D.memLp (h : InSobolevClass2D ρ L M α S_H η) : MemLp η 2 :=
  h.isLipc.continuous.memLp_of_hasCompactSupport h.isLipc.hasCompactSupport

/-- The difference of two members of the 2D class has `H^α` bound `2 S_H`. -/
theorem InSobolevClass2D.hasSobolevBound_sub (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) : HasSobolevBound α (2 * S_H) (η₁ - η₂) :=
  HasSobolevBound.of_ae_sub h₁.integrable h₁.memLp h₂.integrable h₂.memLp
    Filter.EventuallyEq.rfl h₁.sobolev h₂.sobolev

variable {k : ℝ} (hk : 0 < k)

include hk in
/-- **2D full aperture, squared norm.** The #854 rate over `InSobolevClass2D`:
`∫ |η₁ - η₂|² ≤ explicitStabilityConst2D · (log 1/δ)^{-2 θ_2D}`, `2 θ_2D = 1/22`. -/
theorem integral_norm_sq_sub_le_full2D (hρ : 0 < ρ) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ ≤ explicitNoiseLevel2D hk hρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      explicitStabilityConst2D hk hρ L M * (Real.log δ⁻¹) ^ (-(2 * theta2D)) := by
  rw [two_mul_theta2D]
  exact integral_norm_sq_sub_le_log_rate_explicit_const hk hρ L M η₁ η₂ h₁.isLipc h₂.isLipc
    h₁.lipschitz h₂.lipschitz h₁.bound h₂.bound h₁.passive h₂.passive δ hδ hδ₀ hdata

include hk in
/-- **2D full aperture, `L²` norm:**
`‖η₁ - η₂‖_{L²} ≤ √(explicitStabilityConst2D) · (log 1/δ)^{-θ_2D}`, `θ_2D = 1/44`. -/
theorem sqrt_integral_norm_sq_sub_le_full2D (hρ : 0 < ρ) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ ≤ explicitNoiseLevel2D hk hρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    √(∫ z, ‖η₁ z - η₂ z‖ ^ 2) ≤
      √(explicitStabilityConst2D hk hρ L M) * (Real.log δ⁻¹) ^ (-theta2D) :=
  sqrt_le_of_le_mul_rpow (explicitStabilityConst2D_nonneg hk hρ L M)
    (log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (explicitNoiseLevel2D_lt_one hk hρ M))).le
    (integral_norm_sq_sub_le_full2D hk hρ h₁ h₂ hδ hδ₀ hdata)

include hk in
/-- **2D full aperture, `Ḣ^s` seminorm (`α`-scaling exponent).** For `0 ≤ s ≤ α`,
`∫ ‖ζ‖^{2s} |𝓕(η₁ - η₂)|² ≤ (explicitStabilityConst2D + (2 S_H)²) (log 1/δ)^{-2θ_2D(1 - s/α)}`. -/
theorem integral_weighted_fourier_sub_le_full2D (hρ : 0 < ρ) {s : ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) (hsα : s ≤ α) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ ≤ explicitNoiseLevel2D hk hρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    ∫ ζ : ℂ, ‖ζ‖ ^ (2 * s) * ‖𝓕 (η₁ - η₂) ζ‖ ^ 2 ≤
      (explicitStabilityConst2D hk hρ L M + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent theta2D α s)) := by
  have hℓ := log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (explicitNoiseLevel2D_lt_one hk hρ M))
  have hS := h₁.hasSobolevBound_sub h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (h₁.integrable.sub h₂.integrable) (h₁.memLp.sub h₂.memLp) hs hsα ht)
    (integral_norm_sq_sub_le_full2D hk hρ h₁ h₂ hδ hδ₀ hdata)
  rwa [show 2 * theta2D * (1 - s / α) = 2 * sobolevScaleExponent theta2D α s by
    unfold sobolevScaleExponent; ring] at key

/-- The arc stability constant is nonnegative. -/
theorem arcStabilityConst2D_nonneg' (hρ : 0 < ρ) (L M : ℝ≥0) (ε ε' : ℝ) :
    0 ≤ arcStabilityConst2D hk hρ L M ε ε' :=
  mul_nonneg (explicitStabilityConst2D_nonneg hk hρ L M)
    (Real.rpow_nonneg (by have := arcExp2D_pos ε ε'; positivity) _)

/-- The arc noise level is positive. -/
theorem arcNoiseLevel2D_pos' (hρ : 0 < ρ) (M : ℝ≥0) (ε ε' : ℝ) :
    0 < arcNoiseLevel2D hk hρ M ε ε' := by
  have hA0 : 0 < arcConst2D k hρ M ^ (1 - arcExp2D ε ε') :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_arcConst2D hk hρ M)) _
  unfold arcNoiseLevel2D
  exact lt_min (Real.rpow_pos_of_pos (div_pos (explicitNoiseLevel2D_pos hk hρ M) hA0) _)
    (Real.rpow_pos_of_pos (inv_pos.2 hA0) _)

/-- The arc noise level is below `1`. -/
theorem arcNoiseLevel2D_lt_one' (hρ : 0 < ρ) (M : ℝ≥0) (ε ε' : ℝ) :
    arcNoiseLevel2D hk hρ M ε ε' < 1 := by
  have hκ0 := arcExp2D_pos ε ε'
  have hκ1 := arcExp2D_le_one ε ε'
  have hA1 : 1 ≤ arcConst2D k hρ M ^ (1 - arcExp2D ε ε') :=
    Real.one_le_rpow (one_le_arcConst2D hk hρ M) (by linarith)
  have hN0 := explicitNoiseLevel2D_pos hk hρ M
  have hN1 := explicitNoiseLevel2D_lt_one hk hρ M
  refine (min_le_left _ _).trans_lt (Real.rpow_lt_one (div_nonneg hN0.le (by linarith)) ?_
    (inv_pos.2 hκ0))
  rw [div_lt_one (by linarith)]
  linarith

include hk in
/-- **2D open arcs, squared norm.** The #861 rate over `InSobolevClass2D`:
`∫ |η₁ - η₂|² ≤ arcStabilityConst2D · (log 1/δ)^{-2 θ_2D}`. -/
theorem integral_norm_sq_sub_le_arcs2D (hρ : 0 < ρ) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδ₀ : δ ≤ arcNoiseLevel2D hk hρ M ε ε') (hdata : ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      arcStabilityConst2D hk hρ L M ε ε' * (Real.log δ⁻¹) ^ (-(2 * theta2D)) := by
  rw [two_mul_theta2D]
  exact integral_norm_sq_sub_le_log_of_arcs hk hρ L M h₁.isLipc h₂.isLipc h₁.lipschitz
    h₂.lipschitz h₁.bound h₂.bound h₁.passive h₂.passive hp hp' hε hε' hδ hδ₀ hdata

include hk in
/-- **2D open arcs, `Ḣ^s` seminorm (`α`-scaling exponent).** For `0 ≤ s ≤ α`,
`∫ ‖ζ‖^{2s} |𝓕(η₁ - η₂)|² ≤ (arcStabilityConst2D + (2 S_H)²) (log 1/δ)^{-2θ_2D(1 - s/α)}`. -/
theorem integral_weighted_fourier_sub_le_arcs2D (hρ : 0 < ρ) {s : ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) (hsα : s ≤ α) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδ₀ : δ ≤ arcNoiseLevel2D hk hρ M ε ε') (hdata : ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ) :
    ∫ ζ : ℂ, ‖ζ‖ ^ (2 * s) * ‖𝓕 (η₁ - η₂) ζ‖ ^ 2 ≤
      (arcStabilityConst2D hk hρ L M ε ε' + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent theta2D α s)) := by
  have hℓ := log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (arcNoiseLevel2D_lt_one' hk hρ M ε ε'))
  have hS := h₁.hasSobolevBound_sub h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (h₁.integrable.sub h₂.integrable) (h₁.memLp.sub h₂.memLp) hs hsα ht)
    (integral_norm_sq_sub_le_arcs2D hk hρ h₁ h₂ hp hp' hε hε' hδ hδ₀ hdata)
  rwa [show 2 * theta2D * (1 - s / α) = 2 * sobolevScaleExponent theta2D α s by
    unfold sobolevScaleExponent; ring] at key

include hk in
/-- **2D full aperture, logarithmic-type bound** (`L²` norm, `θ_2D = 1/44`). -/
theorem sobolevLogStabilityBound_full2D (hρ : 0 < ρ) (L M : ℝ≥0) (α S_H : ℝ) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass2D ρ L M α S_H η₁ ∧ InSobolevClass2D ρ L M α S_H η₂ ∧
        FarFieldClose2D hk ρ η₁ η₂ δ)
      (fun η₁ η₂ : ℂ → ℂ => √(∫ z, ‖η₁ z - η₂ z‖ ^ 2))
      (√(explicitStabilityConst2D hk hρ L M)) theta2D (explicitNoiseLevel2D hk hρ M) :=
  ⟨theta2D_pos, explicitNoiseLevel2D_pos hk hρ M, explicitNoiseLevel2D_lt_one hk hρ M,
    fun _ hδ hδ₀ _ _ h => sqrt_integral_norm_sq_sub_le_full2D hk hρ h.1 h.2.1 hδ hδ₀ h.2.2⟩

include hk in
/-- **2D open arcs, logarithmic-type bound** (`L²` norm, `θ_2D = 1/44`), with the noise level
`min (arcNoiseLevel2D) (1/2)`. -/
theorem sobolevLogStabilityBound_arcs2D (hρ : 0 < ρ) (L M : ℝ≥0) (α S_H : ℝ) {p p' : R2}
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass2D ρ L M α S_H η₁ ∧ InSobolevClass2D ρ L M α S_H η₂ ∧
        ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ)
      (fun η₁ η₂ : ℂ → ℂ => √(∫ z, ‖η₁ z - η₂ z‖ ^ 2))
      (√(arcStabilityConst2D hk hρ L M ε ε')) theta2D
      (min (arcNoiseLevel2D hk hρ M ε ε') (1 / 2)) := by
  refine ⟨theta2D_pos, lt_min (arcNoiseLevel2D_pos' hk hρ M ε ε') (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun δ hδ hδ₀ η₁ η₂ h => ?_⟩
  have hδ1 : δ ≤ arcNoiseLevel2D hk hρ M ε ε' := hδ₀.trans (min_le_left _ _)
  exact sqrt_le_of_le_mul_rpow (arcStabilityConst2D_nonneg' hk hρ L M ε ε')
    (log_inv_pos_of_lt_one hδ (hδ1.trans_lt (arcNoiseLevel2D_lt_one' hk hρ M ε ε'))).le
    (integral_norm_sq_sub_le_arcs2D hk hρ h.1 h.2.1 hp hp' hε hε' hδ hδ1 h.2.2)

end TwoD

/-! ### Section 6: the 3D class and the 3D bounds -/

section ThreeD

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D

variable {X : Set R3}

/-- **The 3D `H^α` class:** passive, `‖η‖_∞ ≤ M`, and the `H^α` bound `S_H` on `1_X η`. -/
structure InSobolevClass3D (X : Set R3) (M α S_H : ℝ) (η : LInfR3 X) : Prop where
  passive : IsPassive η
  bound : ‖η‖ ≤ M
  sobolev : HasSobolevBound α S_H (contrastExt X η)

/-- Plane-wave far fields within `δ` on `S² × S²`. -/
def FarFieldClose3D (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X) (δ : ℝ) : Prop :=
  ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
    ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ

/-- Far fields within `δ` for observation in the cap `B(p₁, ε₁) ∩ S²` and incidence in the cap
`B(p₂, ε₂) ∩ S²`. -/
def CapFarFieldClose3D (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) (η₁ η₂ : LInfR3 X)
    (δ : ℝ) : Prop :=
  ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
    ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ

/-- `1_X (η₁ - η₂) = 1_X η₁ - 1_X η₂` almost everywhere. -/
theorem contrastExt_sub_ae (hX : MeasurableSet X) (η₁ η₂ : LInfR3 X) :
    contrastExt X (η₁ - η₂) =ᵐ[volume] contrastExt X η₁ - contrastExt X η₂ := by
  have h := Lp.coeFn_sub η₁ η₂
  rw [Filter.EventuallyEq, ae_restrict_iff' hX] at h
  filter_upwards [h] with x hx
  simp only [contrastExt, Pi.sub_apply]
  by_cases hxX : x ∈ X
  · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX,
      Pi.sub_apply]
  · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX,
      Set.indicator_of_notMem hxX, sub_zero]

/-- The difference of two members of the 3D class has `H^α` bound `2 S_H` on `1_X (η₁ - η₂)`. -/
theorem InSobolevClass3D.hasSobolevBound_sub (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M α S_H : ℝ} {η₁ η₂ : LInfR3 X}
    (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂) :
    HasSobolevBound α (2 * S_H) (contrastExt X (η₁ - η₂)) :=
  HasSobolevBound.of_ae_sub (integrable_contrastExt hX hR hXsub η₁)
    (memLp_two_contrastExt hX hR hXsub η₁) (integrable_contrastExt hX hR hXsub η₂)
    (memLp_two_contrastExt hX hR hXsub η₂) (contrastExt_sub_ae hX η₁ η₂) h₁.sobolev h₂.sobolev

/-- The R6a rate constant is nonnegative. -/
theorem rateConst_nonneg' {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L)
    {M S_H : ℝ} (hM : 0 ≤ M) (hSH : 0 ≤ S_H) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ rateConst k R L M S_H α γ := by
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hL : 0 < L := by linarith
  have hu : 0 ≤ R + 2 * ((L - 2 * R) / 8) := by linarith
  have h0 : 0 ≤ 6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi) := by positivity
  have h1 : 0 ≤ 1 + 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
      (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi)) := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 3) hu) h0
    nlinarith
  unfold rateConst
  exact mul_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1) hSH)
    (Real.rpow_pos_of_pos (half_pos hb) _).le

/-- The 3D full-aperture noise level: `min (δ_R6a / 2) (min ((k²/4π)²) (1/2))`. -/
def fullNoiseLevel3D (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M α γ : ℝ) : ℝ :=
  min (explicitNoiseThreshold k hR hRL M α γ / 2) (min ((k ^ 2 / (4 * Real.pi)) ^ 2) (1 / 2))

/-- The 3D full-aperture constant `rateConst(2 S_H) · (1/2)^{-θ_3D}`. -/
def fullConst3D (k R L M S_H α γ : ℝ) : ℝ :=
  rateConst k R L M (2 * S_H) α γ * (1 / 2) ^ (-rateExponent α γ)

/-- The Hölder exponent `κ = κ(ε₁) κ(ε₂)` of the cap-to-sphere step. -/
def capsExp3D (ε₁ ε₂ : ℝ) : ℝ := capExponent ε₁ * capExponent ε₂

/-- The 3D cap noise level:
`min (δ_caps / 2) (min ((min (A⁻¹) ((k²/4π)²))^{2/κ}) (1/2))`, `A = capConst^{1-κ}`. -/
def capsNoiseLevel3D (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L)
    (M α γ ε₁ ε₂ : ℝ) : ℝ :=
  min (capNoiseThreshold k hR hRL M α γ ε₁ ε₂ / 2)
    (min ((min (capConst k hR M ^ (1 - capsExp3D ε₁ ε₂))⁻¹ ((k ^ 2 / (4 * Real.pi)) ^ 2)) ^
      (capsExp3D ε₁ ε₂ / 2)⁻¹) (1 / 2))

/-- The 3D cap constant `rateConst(2 S_H) · (κ/4)^{-θ_3D}`. -/
def capsConst3D (k R L M S_H α γ ε₁ ε₂ : ℝ) : ℝ :=
  rateConst k R L M (2 * S_H) α γ * (capsExp3D ε₁ ε₂ / 4) ^ (-rateExponent α γ)

theorem fullNoiseLevel3D_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) (M α γ : ℝ) : 0 < fullNoiseLevel3D k hR hRL M α γ :=
  lt_min (half_pos (explicitNoiseThreshold_pos hk hR hRL M α γ))
    (lt_min (by positivity) (by norm_num))

theorem capsNoiseLevel3D_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) {M : ℝ} (hM : 0 < M) (α γ ε₁ ε₂ : ℝ) :
    0 < capsNoiseLevel3D k hR hRL M α γ ε₁ ε₂ := by
  have hA0 : 0 < capConst k hR M ^ (1 - capsExp3D ε₁ ε₂) :=
    Real.rpow_pos_of_pos (capConst_pos hk hR hM) _
  exact lt_min (half_pos (capNoiseThreshold_pos hk hR hRL hM α γ ε₁ ε₂))
    (lt_min (Real.rpow_pos_of_pos (lt_min (inv_pos.2 hA0) (by positivity)) _) (by norm_num))

/-- `log (k²/(4πδ)) ≥ (1/2) log (1/δ)` once `δ ≤ (k²/4π)²`. -/
theorem half_log_inv_le_log_dataLevel {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hδa : δ ≤ (k ^ 2 / (4 * Real.pi)) ^ 2) :
    1 / 2 * Real.log δ⁻¹ ≤ Real.log (k ^ 2 / (4 * Real.pi * δ)) := by
  rw [← div_div]
  exact half_log_inv_le_log_div (by positivity) hδ hδa

/-- **3D full aperture, `L²` norm, `log (1/δ)` form.** For the 3D class with `H^α` bound `S_H`
(each contrast), `γ > 0`, far fields within `0 < δ ≤ fullNoiseLevel3D` on `S² × S²`:
`‖1_X (η₁ - η₂)‖_{L²} ≤ fullConst3D · (log 1/δ)^{-θ_3D}`, `θ_3D = rateExponent α γ`. -/
theorem norm_sub_le_log_full3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {η₁ η₂ : LInfR3 X}
    (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂) {δ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ fullNoiseLevel3D k hR hRL M α γ)
    (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h₁.bound
  have hsob := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have hthr := explicitNoiseThreshold_pos hk hR hRL M α γ
  have hδt : δ < explicitNoiseThreshold k hR hRL M α γ := by
    have := hδ₀.trans (min_le_left _ _); linarith
  have hδa : δ ≤ (k ^ 2 / (4 * Real.pi)) ^ 2 :=
    hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ < 1 := by
    have := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hℓ := log_inv_pos_of_lt_one hδ hδ1
  have hmain := norm_sub_le_rate_of_noisy_farField_explicitThreshold hk hX hR hXsub hRL hM hα
    (by positivity : (0 : ℝ) ≤ 2 * S_H) hγ η₁ η₂ h₁.passive h₂.passive h₁.bound h₂.bound
    hsob.1 hsob.2 δ hδ hδt hdata
  have hr := rpow_neg_le_of_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hℓ
    (rateExponent_pos' hα hγ).le (half_log_inv_le_log_dataLevel hk hδ hδa)
  have hC := rateConst_nonneg' hk hR hRL hM (by positivity : (0 : ℝ) ≤ 2 * S_H) α hγ
  calc _ ≤ rateConst k R L M (2 * S_H) α γ *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := hmain
    _ ≤ rateConst k R L M (2 * S_H) α γ *
        ((1 / 2) ^ (-rateExponent α γ) * (Real.log δ⁻¹) ^ (-rateExponent α γ)) :=
      mul_le_mul_of_nonneg_left hr hC
    _ = _ := by rw [fullConst3D]; ring

/-- **3D limited aperture (caps), `L²` norm, `log (1/δ)` form.** As `norm_sub_le_log_full3D`,
with far fields within `δ` only on the caps and `0 < δ ≤ capsNoiseLevel3D`:
`‖1_X (η₁ - η₂)‖_{L²} ≤ capsConst3D · (log 1/δ)^{-θ_3D}`. -/
theorem norm_sub_le_log_caps3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hM : 0 < M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    {η₁ η₂ : LInfR3 X} (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδ₀ : δ ≤ capsNoiseLevel3D k hR hRL M α γ ε₁ ε₂)
    (hcap : CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      capsConst3D k R L M S_H α γ ε₁ ε₂ * (Real.log δ⁻¹) ^ (-rateExponent α γ) := by
  set κ := capsExp3D ε₁ ε₂ with hκdef
  have hκ0 : 0 < κ := mul_pos (capExponent_pos ε₁) (capExponent_pos ε₂)
  set A := capConst k hR M ^ (1 - κ) with hAdef
  have hA0 : 0 < A := Real.rpow_pos_of_pos (capConst_pos hk hR hM) _
  have ha0 : 0 < k ^ 2 / (4 * Real.pi) := by positivity
  have hm0 : 0 < min A⁻¹ ((k ^ 2 / (4 * Real.pi)) ^ 2) := lt_min (inv_pos.2 hA0) (by positivity)
  have hsob := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have hthr := capNoiseThreshold_pos hk hR hRL hM α γ ε₁ ε₂
  have hδt : δ < capNoiseThreshold k hR hRL M α γ ε₁ ε₂ := by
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
  have hrate : capRate k hR M ε₁ ε₂ δ = δ ^ κ * A := capRate_eq hk hR hM ε₁ ε₂ hδ.le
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
      Real.log (k ^ 2 / (4 * Real.pi * capRate k hR M ε₁ ε₂ δ)) := by
    rw [hrate, ← div_div]
    linarith
  have hmain := norm_sub_le_rate_of_caps hk hX hR hXsub hRL hM hα
    (by positivity : (0 : ℝ) ≤ 2 * S_H) hγ η₁ η₂ h₁.passive h₂.passive h₁.bound h₂.bound
    hsob.1 hsob.2 hq₁ hq₂ hε₁ hε₂ hδ hδt hcap
  have hr := rpow_neg_le_of_mul_le (by positivity : (0 : ℝ) < κ / 4) hℓ
    (rateExponent_pos' hα hγ).le hlog
  have hCn := rateConst_nonneg' hk hR hRL hM.le (by positivity : (0 : ℝ) ≤ 2 * S_H) α hγ
  calc _ ≤ rateConst k R L M (2 * S_H) α γ *
        Real.log (k ^ 2 / (4 * Real.pi * capRate k hR M ε₁ ε₂ δ)) ^ (-rateExponent α γ) :=
      hmain
    _ ≤ rateConst k R L M (2 * S_H) α γ *
        ((κ / 4) ^ (-rateExponent α γ) * (Real.log δ⁻¹) ^ (-rateExponent α γ)) :=
      mul_le_mul_of_nonneg_left hr hCn
    _ = _ := by rw [capsConst3D, ← hκdef]; ring

/-- **3D full aperture, `Ḣ^s` seminorm (`α`-scaling exponent).** For `0 ≤ s ≤ α`,
`∫ ‖ζ‖^{2s} |𝓕(1_X (η₁ - η₂))|² ≤ (fullConst3D² + (2 S_H)²) (log 1/δ)^{-2θ_3D(1 - s/α)}`. -/
theorem integral_weighted_fourier_sub_le_full3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ s : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) (hs : 0 ≤ s) (hsα : s ≤ α)
    {η₁ η₂ : LInfR3 X} (h₁ : InSobolevClass3D X M α S_H η₁) (h₂ : InSobolevClass3D X M α S_H η₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ fullNoiseLevel3D k hR hRL M α γ)
    (hdata : FarFieldClose3D k hX hR hXsub η₁ η₂ δ) :
    ∫ ζ : R3, ‖ζ‖ ^ (2 * s) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤
      (fullConst3D k R L M S_H α γ ^ 2 + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent (rateExponent α γ) α s)) := by
  have hδ1 : δ < 1 := by
    have := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hℓ := log_inv_pos_of_lt_one hδ hδ1
  have hmem := memLp_two_contrastExt hX hR hXsub (η₁ - η₂)
  have hN := norm_sub_le_log_full3D hk hX hR hXsub hRL hα hSH hγ h₁ h₂ hδ hδ₀ hdata
  have hE := sq_le_of_le_mul_rpow (norm_nonneg _) hℓ.le hN
  rw [norm_toLp_sq_eq_integral hmem] at hE
  have hS := InSobolevClass3D.hasSobolevBound_sub hX hR hXsub h₁ h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (integrable_contrastExt hX hR hXsub (η₁ - η₂)) hmem hs hsα ht) hE
  rwa [show 2 * rateExponent α γ * (1 - s / α) =
    2 * sobolevScaleExponent (rateExponent α γ) α s by
      unfold sobolevScaleExponent; ring] at key

/-- **3D full aperture, logarithmic-type bound** (`L²` norm, `θ_3D = rateExponent α γ`). -/
theorem sobolevLogStabilityBound_full3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ)
      (fun η₁ η₂ : LInfR3 X =>
        ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖)
      (fullConst3D k R L M S_H α γ) (rateExponent α γ) (fullNoiseLevel3D k hR hRL M α γ) :=
  ⟨rateExponent_pos' hα hγ, fullNoiseLevel3D_pos hk hR hRL M α γ,
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),
    fun _ hδ hδ₀ _ _ h => norm_sub_le_log_full3D hk hX hR hXsub hRL hα hSH hγ h.1 h.2.1 hδ hδ₀
      h.2.2⟩

/-- **3D limited aperture (caps), logarithmic-type bound** (`L²` norm,
`θ_3D = rateExponent α γ`). -/
theorem sobolevLogStabilityBound_caps3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hM : 0 < M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
        CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ)
      (fun η₁ η₂ : LInfR3 X =>
        ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖)
      (capsConst3D k R L M S_H α γ ε₁ ε₂) (rateExponent α γ)
      (capsNoiseLevel3D k hR hRL M α γ ε₁ ε₂) :=
  ⟨rateExponent_pos' hα hγ, capsNoiseLevel3D_pos hk hR hRL hM α γ ε₁ ε₂,
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),
    fun _ hδ hδ₀ _ _ h => norm_sub_le_log_caps3D hk hX hR hXsub hRL hM hα hSH hγ h.1 h.2.1 hq₁
      hq₂ hε₁ hε₂ hδ hδ₀ h.2.2⟩

end ThreeD

end MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
