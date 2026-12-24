/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Mandache Exponential Ill-Posedness & Minimax Optimality of Logarithmic Stability (`d ≥ 3`)

This module proves the **information-theoretic lower bound counterpart** to the closed-form
Alessandrini logarithmic upper bounds in `FaddeevCGOInversionND`, `BoxGreensAlessandriniDtN`,
and `ScatteringAmplitudeToCGOND`: for exterior far-field and boundary-probe diffraction
tomography in **every dimension `d ≥ 3`**, logarithmic stability is **unimprovable by ANY
reconstruction algorithm (linear or nonlinear)**!

## Main Results

1. **Information-Theoretic Le Cam & Mandache Minimax Lower-Bound Engine (`Section 1`):**
   - `leCam_two_point_minimax_lower_bound`: for any forward operator `Φ`, any pair `η₀, η₁`
     with `‖Φ η₁ - Φ η₀‖ ≤ δ`, and ANY reconstruction map `ℛ : F → E`,
     `max ‖ℛ (Φ η₀) - η₀‖ ‖ℛ (Φ η₀) - η₁‖ ≥ (1 / 2) * ‖η₁ - η₀‖`.
   - `mandache_exponential_to_log_minimax_lower_bound`: turns any `M^{-α}` parameter separation
     paired with `C₂ exp(-c₂ M)` data decay into an unconditional minimax lower bound
     `≥ (c₁ c₂^α / 2) (log(C₂ / δ))^{-α}` against EVERY reconstruction algorithm `ℛ`.
   - `mandache_gaussian_to_log_minimax_lower_bound`: Gaussian `C₂ exp(-c₂ M²)` variant yielding
     `≥ (c₁ c₂^{α/2} / 2) (log(C₂ / δ))^{-α/2}`.
   - `superPolynomial_rules_out_every_holder_rate`: proves that super-polynomial data decay
     `O(M^{-m})` (`∀ m : ℕ`) paired with `Ω(M^{-α})` separation makes **EVERY** polynomial Hölder
     stability rate `O(δ^γ)` (`∀ γ > 0`) strictly impossible for EVERY reconstruction map `ℛ`.
2. **Exact `d`-Dim Evanescent Helmholtz Boundary Waves & Exponential Attenuation (`Section 2`):**
   - `evanescentHelmholtzWaveND`: exact classical solution `(Δ + k²) u_ω = 0` everywhere on `ℝᵈ`
     (`d ≥ 2`), normalized to `‖u_ω‖ = 1` on the exterior box sensor face `x₀ = L/2` and
     decaying exponentially `‖u_ω(x)‖ ≤ exp(-g √(ω² - k²))` on the interior scatterer ball `B_R`
     at gap `g = L / 2 - R > 0`.
   - `norm_evanescent_scattering_probe_le`: exact `O(exp(-2 g √(ω² - k²)))` interior scattering
     probe decay on `B_R`.
3. **Constructive `C_c^∞(B_R)` Modulated Bump & `H^α(ℝᵈ)` Modulated Gaussian Families
   (`Section 3`):**
   - `modulatedBumpContrastND` (`C_c^∞(B_R)`): uniform `H^α(ℝᵈ)` Sobolev bound independent of
     frequency `M ≥ 0`, exact `Ω(M^{-α})` `L²(ℝᵈ)` norm lower bound, super-polynomial
     `O(M^{-m})` (`∀ m`) decay on ALL physical `S^{d-1} × S^{d-1}` Born far-field angles
     (`no_holder_stability_for_compact_farField_ND`), AND literal exponential `O(exp(-g M))`
     decay on exterior evanescent Helmholtz boundary probes
     (`evanescent_boundary_probe_mandache_lower_bound_ND`: `Ω((log(C₂ / δ))^{-α})`!).
   - `modulatedGaussianND` (`H^α(ℝᵈ)`): exact closed-form Fourier transform via
     `fourier_gaussian_innerProductSpace'`, exact `2^{-d/4} (1 + M²)^{-α/2}` `L²(ℝᵈ)` norm,
     uniform `H^α(ℝᵈ)` bound, and literal Gaussian `k² exp(-(π/4) M²)` decay on ALL physical
     `S^{d-1} × S^{d-1}` Born far-field angles
     (`gaussian_farField_mandache_log_minimax_lower_bound_ND`:
     `Ω((log(k² / δ))^{-α/2})`!).
4. **Alessandrini–Mandache Minimax Optimality Capstone (`Section 4`):**
   - `alessandrini_mandache_minimax_optimality_capstone_ND`: simultaneously certifies BOTH the
     achievable closed-form CGO Alessandrini logarithmic upper bound
     `O((log(1/δ))^{-(2α/(2α+d))})` AND the algorithm-independent Mandache minimax lower bounds
     (`Ω((log(C₂ / δ))^{-α})` on `C_c^∞(B_R)` evanescent boundary probes, `Ω((log(k² / δ))^{-α/2})`
     on `H^α(ℝᵈ)` Gaussian far-field packets, and total impossibility of ANY Hölder rate `O(δ^γ)`
     on `C_c^∞(B_R)` physical far-field data)!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

/-! ### Section 1: Information-theoretic Le Cam two-point & Mandache minimax lower-bound engine -/

section LeCamMinimaxEngine

/-- **Le Cam Two-Point Minimax Lower Bound:**
For ANY normed parameter space `E`, ANY observation space `F`, ANY forward map `Φ : E → F`,
ANY pair `η₀, η₁ : E`, and ANY reconstruction algorithm `ℛ : F → E` (linear or arbitrarily
nonlinear), the worst-case reconstruction error on `{η₀, η₁}` from exact data `Φ η₀` is at
least `(1 / 2) * ‖η₁ - η₀‖`! -/
theorem leCam_two_point_minimax_lower_bound {E F : Type*} [SeminormedAddCommGroup E]
    (Φ : E → F) (η₀ η₁ : E) (ℛ : F → E) :
    (1 / 2 : ℝ) * ‖η₁ - η₀‖ ≤ max ‖ℛ (Φ η₀) - η₀‖ ‖ℛ (Φ η₀) - η₁‖ := by
  have htri : ‖η₁ - η₀‖ ≤ ‖ℛ (Φ η₀) - η₀‖ + ‖ℛ (Φ η₀) - η₁‖ := by
    have heq : η₁ - η₀ = (ℛ (Φ η₀) - η₀) - (ℛ (Φ η₀) - η₁) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hm0 : ‖ℛ (Φ η₀) - η₀‖ ≤ max ‖ℛ (Φ η₀) - η₀‖ ‖ℛ (Φ η₀) - η₁‖ := le_max_left _ _
  have hm1 : ‖ℛ (Φ η₀) - η₁‖ ≤ max ‖ℛ (Φ η₀) - η₀‖ ‖ℛ (Φ η₀) - η₁‖ := le_max_right _ _
  linarith

/-- **Mandache Exponential-Decay → Logarithmic Minimax Lower Bound:**
If a family `η : ℝ → E` satisfies `c₁ M^{-α} ≤ ‖η M - η_base‖` and
`‖Φ (η M) - Φ η_base‖ ≤ C₂ exp(-c₂ M)` for all `M ≥ M₀`, then for every noise level
`0 < δ ≤ C₂ exp(-c₂ max M₀ 1)`, choosing `M_δ = c₂⁻¹ log(C₂ / δ)` gives
`‖Φ (η M_δ) - Φ η_base‖ ≤ δ` AND forces **EVERY** reconstruction map `ℛ : F → E` to incur
worst-case error at least `(c₁ c₂^α / 2) (log(C₂ / δ))^{-α}`! -/
theorem mandache_exponential_to_log_minimax_lower_bound {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (Φ : E → F) (η_base : E) (η : ℝ → E) {M₀ α c₁ C₂ c₂ : ℝ}
    (_hα : 0 < α) (_hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    (hsep : ∀ M : ℝ, M₀ ≤ M → c₁ * M ^ (-α) ≤ ‖η M - η_base‖)
    (hdec : ∀ M : ℝ, M₀ ≤ M → ‖Φ (η M) - Φ η_base‖ ≤ C₂ * Real.exp (-c₂ * M))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ C₂ * Real.exp (-c₂ * max M₀ 1)) :
    let M_δ := (1 / c₂) * Real.log (C₂ / δ)
    M₀ ≤ M_δ ∧
    ‖Φ (η M_δ) - Φ η_base‖ ≤ δ ∧
    ∀ ℛ : F → E,
      (c₁ * c₂ ^ α / 2) * (Real.log (C₂ / δ)) ^ (-α) ≤
        max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M_δ‖ := by
  dsimp only
  set M_δ := (1 / c₂) * Real.log (C₂ / δ)
  have hlog_ge : c₂ * max M₀ 1 ≤ Real.log (C₂ / δ) := by
    have h1 : Real.exp (c₂ * max M₀ 1) ≤ C₂ / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos (c₂ * max M₀ 1)).le
      have hexp : Real.exp (-c₂ * max M₀ 1) * Real.exp (c₂ * max M₀ 1) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith [show C₂ * Real.exp (-c₂ * max M₀ 1) * Real.exp (c₂ * max M₀ 1) = C₂ by
        rw [mul_assoc, hexp, mul_one]]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hM_ge_max : max M₀ 1 ≤ M_δ := by
    dsimp only [M_δ]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₂, mul_comm]
    exact hlog_ge
  have hM_ge : M₀ ≤ M_δ := le_trans (le_max_left _ _) hM_ge_max
  have hlog_pos : 0 < Real.log (C₂ / δ) := by
    have hpos : 0 < c₂ * max M₀ 1 := mul_pos hc₂ (lt_of_lt_of_le one_pos (le_max_right _ _))
    exact lt_of_lt_of_le hpos hlog_ge
  have hdata : ‖Φ (η M_δ) - Φ η_base‖ ≤ δ := by
    calc ‖Φ (η M_δ) - Φ η_base‖
        ≤ C₂ * Real.exp (-c₂ * M_δ) := hdec M_δ hM_ge
      _ = C₂ * Real.exp (-Real.log (C₂ / δ)) := by
          congr 2; dsimp only [M_δ]; field_simp [hc₂.ne']
      _ = C₂ * (C₂ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC₂ hδ0)]
      _ = δ := by field_simp [hC₂.ne', hδ0.ne']
  refine ⟨hM_ge, hdata, fun ℛ => ?_⟩
  have hpow : M_δ ^ (-α) = c₂ ^ α * (Real.log (C₂ / δ)) ^ (-α) := by
    dsimp only [M_δ]
    rw [one_div, Real.mul_rpow (inv_nonneg.mpr hc₂.le) hlog_pos.le,
      Real.inv_rpow hc₂.le, Real.rpow_neg hc₂.le, inv_inv]
  have hlecam := leCam_two_point_minimax_lower_bound Φ η_base (η M_δ) ℛ
  calc (c₁ * c₂ ^ α / 2) * (Real.log (C₂ / δ)) ^ (-α)
      = (1 / 2 : ℝ) * (c₁ * M_δ ^ (-α)) := by rw [hpow]; ring
    _ ≤ (1 / 2 : ℝ) * ‖η M_δ - η_base‖ :=
        mul_le_mul_of_nonneg_left (hsep M_δ hM_ge) (by norm_num)
    _ ≤ max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M_δ‖ := hlecam

/-- **Mandache Gaussian-Decay → Logarithmic Minimax Lower Bound:**
If `c₁ M^{-α} ≤ ‖η M - η_base‖` and `‖Φ (η M) - Φ η_base‖ ≤ C₂ exp(-c₂ M²)` for all `M ≥ M₀`,
then choosing `M_δ = √(c₂⁻¹ log(C₂ / δ))` gives `‖Φ (η M_δ) - Φ η_base‖ ≤ δ` AND forces
**EVERY** reconstruction map `ℛ : F → E` to incur worst-case error at least
`(c₁ c₂^{α/2} / 2) (log(C₂ / δ))^{-α/2}`! -/
theorem mandache_gaussian_to_log_minimax_lower_bound {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (Φ : E → F) (η_base : E) (η : ℝ → E) {M₀ α c₁ C₂ c₂ : ℝ}
    (_hα : 0 < α) (_hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    (hsep : ∀ M : ℝ, M₀ ≤ M → c₁ * M ^ (-α) ≤ ‖η M - η_base‖)
    (hdec : ∀ M : ℝ, M₀ ≤ M → ‖Φ (η M) - Φ η_base‖ ≤ C₂ * Real.exp (-c₂ * M ^ 2))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ C₂ * Real.exp (-c₂ * (max M₀ 1) ^ 2)) :
    let M_δ := Real.sqrt ((1 / c₂) * Real.log (C₂ / δ))
    M₀ ≤ M_δ ∧
    ‖Φ (η M_δ) - Φ η_base‖ ≤ δ ∧
    ∀ ℛ : F → E,
      (c₁ * c₂ ^ (α / 2) / 2) * (Real.log (C₂ / δ)) ^ (-(α / 2)) ≤
        max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M_δ‖ := by
  dsimp only
  set M_δ := Real.sqrt ((1 / c₂) * Real.log (C₂ / δ))
  have hmax_pos : 0 < max M₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlog_ge : c₂ * (max M₀ 1) ^ 2 ≤ Real.log (C₂ / δ) := by
    have h1 : Real.exp (c₂ * (max M₀ 1) ^ 2) ≤ C₂ / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos (c₂ * (max M₀ 1) ^ 2)).le
      have hexp : Real.exp (-c₂ * (max M₀ 1) ^ 2) * Real.exp (c₂ * (max M₀ 1) ^ 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith [show C₂ * Real.exp (-c₂ * (max M₀ 1) ^ 2) * Real.exp (c₂ * (max M₀ 1) ^ 2) = C₂ by
        rw [mul_assoc, hexp, mul_one]]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log (C₂ / δ) :=
    lt_of_lt_of_le (mul_pos hc₂ (sq_pos_of_pos hmax_pos)) hlog_ge
  have hM_sq : M_δ ^ 2 = (1 / c₂) * Real.log (C₂ / δ) :=
    Real.sq_sqrt (mul_nonneg (one_div_nonneg.mpr hc₂.le) hlog_pos.le)
  have hM_ge_max : max M₀ 1 ≤ M_δ := by
    have hsq : (max M₀ 1) ^ 2 ≤ M_δ ^ 2 := by
      rw [hM_sq, one_div, inv_mul_eq_div, le_div_iff₀ hc₂, mul_comm]
      exact hlog_ge
    nlinarith [Real.sqrt_nonneg ((1 / c₂) * Real.log (C₂ / δ)), hmax_pos]
  have hM_ge : M₀ ≤ M_δ := le_trans (le_max_left _ _) hM_ge_max
  have hdata : ‖Φ (η M_δ) - Φ η_base‖ ≤ δ := by
    calc ‖Φ (η M_δ) - Φ η_base‖
        ≤ C₂ * Real.exp (-c₂ * M_δ ^ 2) := hdec M_δ hM_ge
      _ = C₂ * Real.exp (-Real.log (C₂ / δ)) := by
          congr 2; rw [hM_sq]; field_simp [hc₂.ne']
      _ = C₂ * (C₂ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC₂ hδ0)]
      _ = δ := by field_simp [hC₂.ne', hδ0.ne']
  refine ⟨hM_ge, hdata, fun ℛ => ?_⟩
  have hpow : M_δ ^ (-α) = c₂ ^ (α / 2) * (Real.log (C₂ / δ)) ^ (-(α / 2)) := by
    dsimp only [M_δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (one_div_nonneg.mpr hc₂.le) hlog_pos.le)]
    have hexp : (1 / 2 : ℝ) * (-α) = -(α / 2) := by ring
    rw [hexp, one_div, Real.mul_rpow (inv_nonneg.mpr hc₂.le) hlog_pos.le,
      Real.inv_rpow hc₂.le, Real.rpow_neg hc₂.le, inv_inv]
  have hlecam := leCam_two_point_minimax_lower_bound Φ η_base (η M_δ) ℛ
  calc (c₁ * c₂ ^ (α / 2) / 2) * (Real.log (C₂ / δ)) ^ (-(α / 2))
      = (1 / 2 : ℝ) * (c₁ * M_δ ^ (-α)) := by rw [hpow]; ring
    _ ≤ (1 / 2 : ℝ) * ‖η M_δ - η_base‖ :=
        mul_le_mul_of_nonneg_left (hsep M_δ hM_ge) (by norm_num)
    _ ≤ max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M_δ‖ := hlecam

/-- **Super-Polynomial Decay Rules Out EVERY Polynomial Hölder Stability Rate (`∀ γ > 0`):**
If `c₁ M^{-α} ≤ ‖η M - η_base‖` and for EVERY order `m : ℕ` there exists `C_m > 0` with
`‖Φ (η M) - Φ η_base‖ ≤ C_m M^{-m}`, then NO reconstruction algorithm `ℛ : F → E`, NO constant
`C ≥ 0`, and NO Hölder exponent `γ > 0` can satisfy
`∀ M ≥ M₀, max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M‖ ≤ C * ‖Φ (η M) - Φ η_base‖ ^ γ`! -/
theorem superPolynomial_rules_out_every_holder_rate {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (Φ : E → F) (η_base : E) (η : ℝ → E) {M₀ α c₁ : ℝ}
    (_hα : 0 < α) (hc₁ : 0 < c₁)
    (hsep : ∀ M : ℝ, M₀ ≤ M → c₁ * M ^ (-α) ≤ ‖η M - η_base‖)
    (hsuper : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ M : ℝ, M₀ ≤ M → ‖Φ (η M) - Φ η_base‖ ≤ C_m * M ^ (-(m : ℝ)))
    (ℛ : F → E) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ (∀ M : ℝ, M₀ ≤ M →
      max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M‖ ≤
        C * ‖Φ (η M) - Φ η_base‖ ^ γ) := by
  intro hholder
  let m : ℕ := Nat.ceil (α / γ) + 1
  have hm_gt : α < (m : ℝ) * γ := by
    have h1 : α / γ ≤ (Nat.ceil (α / γ) : ℝ) := Nat.le_ceil _
    have h2 : α / γ < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact (div_lt_iff₀ hγ).mp h2
  obtain ⟨C_m, hCm_pos, hCm⟩ := hsuper m
  have hexp_pos : 0 < (m : ℝ) * γ - α := sub_pos.mpr hm_gt
  let K : ℝ := 2 * C * C_m ^ γ / c₁
  have hK_nn : 0 ≤ K := by positivity
  let M : ℝ := max (max M₀ 2) ((K + 1) ^ (((m : ℝ) * γ - α)⁻¹))
  have hM_ge : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_pow_gt : K < M ^ ((m : ℝ) * γ - α) := by
    have hbase : (K + 1) ^ (((m : ℝ) * γ - α)⁻¹) ≤ M := le_max_right _ _
    have hpow := Real.rpow_le_rpow (by positivity) hbase hexp_pos.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ K + 1), inv_mul_cancel₀ hexp_pos.ne',
      Real.rpow_one] at hpow
    linarith
  have hlo : (1 / 2 : ℝ) * (c₁ * M ^ (-α)) ≤
      max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M‖ :=
    (mul_le_mul_of_nonneg_left (hsep M hM_ge) (by norm_num)).trans
      (leCam_two_point_minimax_lower_bound Φ η_base (η M) ℛ)
  have hhi : max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M‖ ≤
      C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by
    have h1 := hholder M hM_ge
    have h2 : ‖Φ (η M) - Φ η_base‖ ^ γ ≤ (C_m * M ^ (-(m : ℝ))) ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) (hCm M hM_ge) hγ.le
    have h3 : (C_m * M ^ (-(m : ℝ))) ^ γ = C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by
      rw [Real.mul_rpow hCm_pos.le (Real.rpow_nonneg hM_pos.le _),
        ← Real.rpow_mul hM_pos.le]
      congr 2; ring
    calc max ‖ℛ (Φ η_base) - η_base‖ ‖ℛ (Φ η_base) - η M‖
        ≤ C * ‖Φ (η M) - Φ η_base‖ ^ γ := h1
      _ ≤ C * (C_m * M ^ (-(m : ℝ))) ^ γ := mul_le_mul_of_nonneg_left h2 hC
      _ = C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by rw [h3]; ring
  have hcomb : (1 / 2 : ℝ) * c₁ * M ^ (-α) ≤ C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hM_pos ((m : ℝ) * γ)).le
  have hlhs_eq : (1 / 2 : ℝ) * c₁ * M ^ (-α) * M ^ ((m : ℝ) * γ) =
      (1 / 2 : ℝ) * c₁ * M ^ ((m : ℝ) * γ - α) := by
    rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; ring
  have hrhs_eq : C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) * M ^ ((m : ℝ) * γ) = C * C_m ^ γ := by
    rw [mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hlhs_eq, hrhs_eq] at hmul
  have hM_le_K : M ^ ((m : ℝ) * γ - α) ≤ K := by
    dsimp only [K]
    rw [le_div_iff₀ hc₁]
    linarith
  linarith

end LeCamMinimaxEngine

/-! ### Section 2: Exact `d`-dim evanescent Helmholtz boundary waves & exponential attenuation -/

section EvanescentHelmholtzWaves

/-- Complex wavevector `ζ_ev(b, k, ω) = ⟨ω b₁, -√(ω² - k²) b₀⟩` generating a classical evanescent
Helmholtz wave `(Δ + k²) u = 0` propagating along `b₁` and decaying along `b₀`. -/
def evanescentVecND {d : ℕ} (hd : 2 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (k ω : ℝ) : ComplexVec d :=
  ⟨ω • b ⟨1, by omega⟩, (-Real.sqrt (ω ^ 2 - k ^ 2)) • b ⟨0, by omega⟩⟩

theorem cdotND_evanescentVecND_self {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {k ω : ℝ} (hω : |k| ≤ |ω|) :
    cdotND (evanescentVecND hd b k ω) (evanescentVecND hd b k ω) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  unfold evanescentVecND
  have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h01 : ⟪b ⟨1, by omega⟩, b ⟨0, by omega⟩⟫ = 0 := b.orthonormal.2 hne
  have hksq : k ^ 2 ≤ ω ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg k) hω
    simpa only [← sq, sq_abs] using h
  have hre : ‖ω • b ⟨1, by omega⟩‖ ^ 2 = ω ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 _, mul_one, sq_abs]
  have him : ‖(-Real.sqrt (ω ^ 2 - k ^ 2)) • b ⟨0, by omega⟩‖ ^ 2 = ω ^ 2 - k ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 _, mul_one, abs_neg, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hksq)]
  rw [hre, him, real_inner_smul_left, real_inner_smul_right, h01]
  push_cast
  ring

/-- **Exact `d`-Dimensional Evanescent Helmholtz Boundary Wave on `Q_L(b)` (`d ≥ 2`):**
$$u_\omega(x) = \exp\!\bigl(-\sqrt{\omega^2 - k^2}\,(L/2 - \langle b_0, x\rangle)
  + i\,\omega\,\langle b_1, x\rangle\bigr).$$ -/
def evanescentHelmholtzWaveND {d : ℕ} (hd : 2 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (k ω L : ℝ) (x : Rd d) : ℂ :=
  ((Real.exp (-(L / 2) * Real.sqrt (ω ^ 2 - k ^ 2)) : ℝ) : ℂ) *
    cgoPlaneWaveND (evanescentVecND hd b k ω) x

/-- **Classical `d`-Dim Helmholtz PDE for Every Evanescent Wave (`|k| ≤ |ω|`):**
`(Δ + k²) u_ω(x) = 0` classically at EVERY point `x ∈ ℝᵈ`! -/
theorem helmholtz_evanescentWaveND {d : ℕ} (hd : 2 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {k ω : ℝ} (hω : |k| ≤ |ω|) (L : ℝ) (x : Rd d) :
    laplacian (evanescentHelmholtzWaveND hd b k ω L) x +
      (k : ℂ) ^ 2 * evanescentHelmholtzWaveND hd b k ω L x = 0 := by
  let c : ℂ := ((Real.exp (-(L / 2) * Real.sqrt (ω ^ 2 - k ^ 2)) : ℝ) : ℂ)
  let ζ : ComplexVec d := evanescentVecND hd b k ω
  let Φ : Rd d →L[ℝ] ℂ := Complex.I • evalRCLMND ζ
  have hfun : evanescentHelmholtzWaveND hd b k ω L = fun y => c * Complex.exp (Φ y) := by
    ext y; simp [evanescentHelmholtzWaveND, cgoPlaneWaveND, c, ζ, Φ]
  have hf1 : ∀ y : Rd d, HasFDerivAt (fun z : Rd d => c * Complex.exp (Φ z))
      ((c * Complex.exp (Φ y)) • Φ) y := fun y => by
    have h1 : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (Φ y))).restrictScalars ℝ)
        (Φ y) := (Complex.hasDerivAt_exp (Φ y)).hasFDerivAt.restrictScalars ℝ
    have hcomp := h1.comp y Φ.hasFDerivAt
    have heq :
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Complex.exp (Φ y))).restrictScalars ℝ).comp Φ = Complex.exp (Φ y) • Φ := by
      ext v; simp [mul_comm]
    rw [heq] at hcomp
    have hsm : HasFDerivAt (fun z : Rd d => c * Complex.exp (Φ z))
        (c • (Complex.exp (Φ y) • Φ)) y := hcomp.const_smul c
    rwa [smul_smul] at hsm
  have hfderiv : fderiv ℝ (fun z : Rd d => c * Complex.exp (Φ z)) =
      fun y : Rd d => (c * Complex.exp (Φ y)) • Φ :=
    funext fun y => (hf1 y).fderiv
  have hf2 : HasFDerivAt (fderiv ℝ (fun z : Rd d => c * Complex.exp (Φ z)))
      (((c * Complex.exp (Φ x)) • Φ).smulRight Φ) x := by
    rw [hfderiv]
    exact (hf1 x).smul_const Φ
  rw [hfun, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2.fderiv,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin d, (Φ (b j)) ^ 2 = -(k : ℂ) ^ 2 := by
    have hterm : ∀ j : Fin d, (Φ (b j)) ^ 2 = -(evalRND ζ (b j)) ^ 2 := fun j => by
      simp [Φ, mul_pow, Complex.I_sq]
    simp_rw [hterm, Finset.sum_neg_distrib, sum_sq_evalRND_orthonormalBasis ζ b]
    rw [cdotND_evanescentVecND_self hd b hω]
  have hlap : ∑ j : Fin d, c * Complex.exp (Φ x) * Φ (b j) * Φ (b j) =
      c * Complex.exp (Φ x) * ∑ j : Fin d, (Φ (b j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlap, hsum]
  ring

/-- Exact modulus of `evanescentHelmholtzWaveND`:
`‖u_ω(x)‖ = exp(-√(ω² - k²) * (L/2 - ⟨b₀, x⟩))`. -/
theorem norm_evanescentHelmholtzWaveND {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (k ω L : ℝ) (x : Rd d) :
    ‖evanescentHelmholtzWaveND hd b k ω L x‖ =
      Real.exp (-Real.sqrt (ω ^ 2 - k ^ 2) * (L / 2 - ⟪b ⟨0, by omega⟩, x⟫)) := by
  unfold evanescentHelmholtzWaveND cgoPlaneWaveND
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp, ← Real.exp_add]
  congr 1
  have hre : (Complex.I * evalRND (evanescentVecND hd b k ω) x).re =
      Real.sqrt (ω ^ 2 - k ^ 2) * ⟪b ⟨0, by omega⟩, x⟫ := by
    unfold evalRND evanescentVecND
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub,
      real_inner_smul_left]
    ring
  rw [hre]
  ring

/-- Unit sensor-face normalization: on the exterior measurement face `⟨b₀, x⟩ = L / 2`,
`‖u_ω(x)‖ = 1`. -/
theorem norm_evanescentHelmholtzWaveND_face {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (k ω L : ℝ) {x : Rd d}
    (hx : ⟪b ⟨0, by omega⟩, x⟫ = L / 2) :
    ‖evanescentHelmholtzWaveND hd b k ω L x‖ = 1 := by
  rw [norm_evanescentHelmholtzWaveND, hx, sub_self, mul_zero, Real.exp_zero]

/-- **Exact Exponential Interior Attenuation on `B_R` (`gap g = L / 2 - R > 0`):** -/
theorem norm_evanescentHelmholtzWaveND_le_interior {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (k ω : ℝ) {R L : ℝ} {x : Rd d}
    (hx : x ∈ Metric.closedBall (0 : Rd d) R) :
    ‖evanescentHelmholtzWaveND hd b k ω L x‖ ≤
      Real.exp (-(L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) := by
  rw [norm_evanescentHelmholtzWaveND]
  apply Real.exp_le_exp.mpr
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord : ⟪b ⟨0, by omega⟩, x⟫ ≤ R := by
    calc ⟪b ⟨0, by omega⟩, x⟫ ≤ |⟪b ⟨0, by omega⟩, x⟫| := le_abs_self _
      _ ≤ ‖b ⟨0, by omega⟩‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [b.orthonormal.1 _, one_mul]
      _ ≤ R := hxR
  have hκ : 0 ≤ Real.sqrt (ω ^ 2 - k ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- Exterior evanescent Helmholtz boundary-probe scattering functional on `B_R`:
`Λ_ev(η; ω) = ∫_{B_R} u_ω(x) (k² η(x)) u_ω(x) dx`. -/
def evanescentBoundaryProbeND {d : ℕ} (hd : 2 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (k ω L : ℝ) {X : Set (Rd d)} (η : LInfRd d X) : ℂ :=
  ∫ x in X, evanescentHelmholtzWaveND hd b k ω L x *
    (((k ^ 2 : ℝ) : ℂ) * (η : Rd d → ℂ) x) * evanescentHelmholtzWaveND hd b k ω L x

/-- **Exponential Decay of Exterior Evanescent Boundary Scattering Probes on `X ⊆ B_R`:** -/
theorem norm_evanescentBoundaryProbeND_le {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (k ω : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    ‖evanescentBoundaryProbeND hd b k ω L η‖ ≤
      k ^ 2 * (unitBallVol d * R ^ d) * ‖η‖ *
        Real.exp (-2 * (L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) := by
  unfold evanescentBoundaryProbeND
  have hvol_le : volume X ≤ ENNReal.ofReal (unitBallVol d * R ^ d) := by
    calc volume X ≤ volume (Metric.closedBall (0 : Rd d) R) := measure_mono hXsub
      _ = ENNReal.ofReal (unitBallVol d * R ^ d) := volume_closedBall_Rd d 0 hR.le
  have hvol_fin : volume X < ∞ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
  have hvol_real : (volume X).toReal ≤ unitBallVol d * R ^ d := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos d).le (pow_nonneg hR.le d))] at h1
  let B : ℝ := k ^ 2 * ‖η‖ * Real.exp (-2 * (L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2))
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ᵐ x ∂((volume : Measure (Rd d)).restrict X),
      ‖evanescentHelmholtzWaveND hd b k ω L x *
        (((k ^ 2 : ℝ) : ℂ) * (η : Rd d → ℂ) x) * evanescentHelmholtzWaveND hd b k ω L x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hX, ae_norm_lInfRd_le_self η] with x hxX hηx
    have hu := norm_evanescentHelmholtzWaveND_le_interior hd b k ω (L := L) (hXsub hxX)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg k)]
    have hexp_sq : Real.exp (-(L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) *
        Real.exp (-(L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) =
        Real.exp (-2 * (L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖evanescentHelmholtzWaveND hd b k ω L x‖ * (k ^ 2 * ‖(η : Rd d → ℂ) x‖) *
            ‖evanescentHelmholtzWaveND hd b k ω L x‖
        ≤ Real.exp (-(L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) * (k ^ 2 * ‖η‖) *
            Real.exp (-(L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) :=
          mul_le_mul (mul_le_mul hu (mul_le_mul_of_nonneg_left hηx (sq_nonneg k))
            (by positivity) (Real.exp_pos _).le) hu (norm_nonneg _) (by positivity)
      _ = B := by dsimp only [B]; rw [mul_comm _ (k ^ 2 * ‖η‖), mul_assoc, hexp_sq]
  have hbd := norm_setIntegral_le_of_norm_le_const_ae hvol_fin hpt
  rw [Measure.real] at hbd
  calc ‖∫ x in X, evanescentHelmholtzWaveND hd b k ω L x *
          (((k ^ 2 : ℝ) : ℂ) * (η : Rd d → ℂ) x) * evanescentHelmholtzWaveND hd b k ω L x‖
      ≤ (volume X).toReal * B := by linarith
    _ ≤ (unitBallVol d * R ^ d) * B := mul_le_mul_of_nonneg_right hvol_real hB_nn
    _ = k ^ 2 * (unitBallVol d * R ^ d) * ‖η‖ *
          Real.exp (-2 * (L / 2 - R) * Real.sqrt (ω ^ 2 - k ^ 2)) := by dsimp only [B]; ring

end EvanescentHelmholtzWaves

/-! ### Section 3: Modulated smooth bumps (`C_c^∞(B_R)`) & modulated Gaussians (`H^α(ℝᵈ)`) -/

section ModulatedContrastFamilies

/-- Elementary power-sum convexity inequality: for all `a, b, p ≥ 0`,
`(a + b)^p ≤ 2^p * (a^p + b^p)`. -/
private theorem add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hm_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two hm_nn
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg zero_le_two p)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

/-- Physical Born far-field amplitude evaluated on any `f : ℝᵈ → ℂ` at unit directions
`ω, θ ∈ S^{d-1}`: `A_Born(k, f; ω, θ) = k² 𝓕 f ((k / (2π)) • (ω - θ))`. -/
def bornFarFieldND {d : ℕ} (k : ℝ) (f : Rd d → ℂ) (ω θ : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * 𝓕 f ((k / (2 * Real.pi)) • (ω - θ))

theorem bornFarFieldND_zero {d : ℕ} (k : ℝ) (ω θ : Rd d) :
    bornFarFieldND k (0 : Rd d → ℂ) ω θ = 0 := by
  unfold bornFarFieldND
  have h0 : 𝓕 (0 : Rd d → ℂ) ((k / (2 * Real.pi)) • (ω - θ)) = 0 := by
    rw [Real.fourier_eq']
    simp
  rw [h0, mul_zero]

/-- Smooth radial `C_c^∞(B_R)` bump function with `bump = 1` on `B_{R/2}` and `supp ⊆ B_R`. -/
def radialBumpND (d : ℕ) {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Rd d) :=
  { rIn := R / 2
    rOut := R
    rIn_pos := half_pos hR
    rIn_lt_rOut := half_lt_self hR }

/-- Smooth `C_c^∞(B_R)` modulated contrast family (`d ≥ 1`, `R > 0`, `α > 0`, `M : ℝ`):
`η_M(x) = (1 + M²)^{-α/2} exp(2π i M ⟨e₀, x⟩) bump_R(x)`. -/
def modulatedBumpFunND {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (α M : ℝ) (x : Rd d) : ℂ :=
  (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ),
      x⟫ : ℂ))) *
    ((radialBumpND d hR x : ℝ) : ℂ)

private theorem radialBumpSchwartzND {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ ψ : 𝓢(Rd d, ℂ), ∀ x : Rd d, (ψ : Rd d → ℂ) x = ((radialBumpND d hR x : ℝ) : ℂ) := by
  let fC : Rd d → ℂ := fun x => ((radialBumpND d hR x : ℝ) : ℂ)
  have hfC_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) fC :=
    Complex.ofRealCLM.contDiff.comp (radialBumpND d hR).contDiff
  have hfC_supp : HasCompactSupport fC :=
    (radialBumpND d hR).hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  exact ⟨hfC_supp.toSchwartzMap hfC_cd, fun _ => rfl⟩

/-- Exact Fourier shift identity for `modulatedBumpFunND`:
`𝓕 (modulatedBumpFunND ... M) ζ = (1 + M²)^{-α/2} * 𝓕 (bump_R) (ζ - M • e₀)`. -/
theorem fourier_modulatedBumpFunND {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (α M : ℝ)
    (ζ : Rd d) :
    𝓕 (modulatedBumpFunND hd hR α M) ζ =
      (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        𝓕 (fun x : Rd d => ((radialBumpND d hR x : ℝ) : ℂ))
          (ζ - M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [smul_eq_mul]
  unfold modulatedBumpFunND
  rw [real_inner_comm x (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)),
    inner_sub_right, real_inner_smul_right]
  have hmul_exp :
      Complex.exp ((↑(-2 * Real.pi * ⟪x, ζ⟫) : ℂ) * Complex.I) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((M : ℂ) * (⟪x, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫ : ℂ))) =
        Complex.exp ((↑(-2 * Real.pi *
            (⟪x, ζ⟫ - M * ⟪x, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫)) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp ((↑(-2 * Real.pi * ⟪x, ζ⟫) : ℂ) * Complex.I) *
          ((((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((M : ℂ) * (⟪x, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫ : ℂ))) *
            ((radialBumpND d hR x : ℝ) : ℂ))
      = (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
          ((Complex.exp ((↑(-2 * Real.pi * ⟪x, ζ⟫) : ℂ) * Complex.I) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((M : ℂ) * (⟪x, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫ : ℂ)))) *
            ((radialBumpND d hR x : ℝ) : ℂ)) := by ring
    _ = (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
          (Complex.exp ((↑(-2 * Real.pi *
              (⟪x, ζ⟫ - M * ⟪x, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫)) : ℂ) * Complex.I) *
            ((radialBumpND d hR x : ℝ) : ℂ)) := by rw [hmul_exp]

/-- `L^∞(B_R)` contrast associated to `modulatedBumpFunND hd hR α M`. -/
def modulatedBumpLInfND {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (α M : ℝ) :
    LInfRd d (Metric.closedBall (0 : Rd d) R) :=
  have hmem : MemLp (modulatedBumpFunND hd hR α M) ∞
      ((volume : Measure (Rd d)).restrict (Metric.closedBall (0 : Rd d) R)) := by
    have hcont : Continuous (modulatedBumpFunND hd hR α M) := by
      unfold modulatedBumpFunND
      have hc1 : Continuous (fun x : Rd d =>
          Complex.exp (2 * Real.pi * Complex.I *
            ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ)))) := by
        fun_prop
      exact (continuous_const.mul hc1).mul
        (Complex.continuous_ofReal.comp (radialBumpND d hR).continuous)
    refine memLp_top_of_bound hcont.aestronglyMeasurable ((1 + M ^ 2) ^ (-(α / 2)))
      (Eventually.of_forall fun x => ?_)
    unfold modulatedBumpFunND
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
        ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I *
          ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero]
    rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _),
      Real.norm_of_nonneg (radialBumpND d hR).nonneg]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (radialBumpND d hR).le_one
  hmem.toLp (modulatedBumpFunND hd hR α M)

theorem norm_modulatedBumpLInfND_le_one {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {α : ℝ} (hα : 0 ≤ α) (M : ℝ) :
    ‖modulatedBumpLInfND hd hR α M‖ ≤ 1 := by
  have hcont : Continuous (modulatedBumpFunND hd hR α M) := by
    unfold modulatedBumpFunND
    have hc1 : Continuous (fun x : Rd d =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ)))) := by
      fun_prop
    exact (continuous_const.mul hc1).mul
      (Complex.continuous_ofReal.comp (radialBumpND d hR).continuous)
  have h1 : ‖modulatedBumpLInfND hd hR α M‖ ≤ (1 + M ^ 2) ^ (-(α / 2)) := by
    unfold modulatedBumpLInfND
    rw [Lp.norm_toLp, eLpNorm_exponent_top hcont.aestronglyMeasurable]
    have hae : ∀ᵐ x ∂((volume : Measure (Rd d)).restrict (Metric.closedBall (0 : Rd d) R)),
        ‖modulatedBumpFunND hd hR α M x‖ ≤ (1 + M ^ 2) ^ (-(α / 2)) := by
      refine Eventually.of_forall fun x => ?_
      unfold modulatedBumpFunND
      have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
          ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * (Real.pi : ℂ) * Complex.I *
            ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ))).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre, Real.exp_zero]
      rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _),
        Real.norm_of_nonneg (radialBumpND d hR).nonneg]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (radialBumpND d hR).le_one
    have hle := eLpNormEssSup_le_of_ae_bound hae
    calc (eLpNormEssSup (modulatedBumpFunND hd hR α M)
            ((volume : Measure (Rd d)).restrict (Metric.closedBall (0 : Rd d) R))).toReal
        ≤ (ENNReal.ofReal ((1 + M ^ 2) ^ (-(α / 2)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (1 + M ^ 2) ^ (-(α / 2)) :=
          ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)
  have h2 : (1 + M ^ 2) ^ (-(α / 2)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + M ^ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg M]) (by positivity))
  exact h1.trans h2

theorem contrastExtND_modulatedBumpLInfND_ae {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (α M : ℝ) :
    contrastExtND (Metric.closedBall (0 : Rd d) R) (modulatedBumpLInfND hd hR α M) =ᵐ[volume]
      modulatedBumpFunND hd hR α M := by
  have hX : MeasurableSet (Metric.closedBall (0 : Rd d) R) := isClosed_closedBall.measurableSet
  have hcoe : (modulatedBumpLInfND hd hR α M : Rd d → ℂ) =ᵐ[
      (volume : Measure (Rd d)).restrict (Metric.closedBall (0 : Rd d) R)]
      modulatedBumpFunND hd hR α M := by
    unfold modulatedBumpLInfND
    exact MemLp.coeFn_toLp _
  have hvol := (ae_restrict_iff' hX).mp hcoe
  filter_upwards [hvol] with x hx
  by_cases hxX : x ∈ Metric.closedBall (0 : Rd d) R
  · rw [contrastExtND, Set.indicator_of_mem hxX, hx hxX]
  · rw [contrastExtND, Set.indicator_of_notMem hxX]
    have hnot_ball : x ∉ Metric.ball (0 : Rd d) (radialBumpND d hR).rOut := fun hb =>
      hxX (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support (radialBumpND d hR) := by
      rwa [(radialBumpND d hR).support_eq]
    have hb0 : radialBumpND d hR x = 0 := Function.notMem_support.mp hnot_supp
    simp [modulatedBumpFunND, hb0]

/-- `L²(ℝᵈ)` element for `modulatedBumpLInfND hd hR α M`. -/
def modulatedBumpL2ND {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (α M : ℝ) :
    Lp ℂ 2 (volume : Measure (Rd d)) :=
  (memLp_two_contrastExtND isClosed_closedBall.measurableSet hR Subset.rfl
    (modulatedBumpLInfND hd hR α M)).toLp
    (contrastExtND (Metric.closedBall (0 : Rd d) R) (modulatedBumpLInfND hd hR α M))

/-- **Exact `Ω(M^{-α})` `L²(ℝᵈ)` Separation Lower Bound for `modulatedBumpL2ND` (`M ≥ 1`):** -/
theorem norm_modulatedBumpL2ND_ge {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {α M : ℝ} (hα : 0 < α) (hM : 1 ≤ M) :
    (2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)) * M ^ (-α) ≤
      ‖modulatedBumpL2ND hd hR α M‖ := by
  let u : Lp ℂ 2 (volume : Measure (Rd d)) := modulatedBumpL2ND hd hR α M
  let a : ℝ := (1 + M ^ 2) ^ (-(α / 2))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hvol_pos : 0 < unitBallVol d * (R / 2) ^ d :=
    mul_pos (unitBallVol_pos d) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (unitBallVol d * (R / 2) ^ d) := Real.sqrt_pos.mpr hvol_pos
  have hu_ge_a : a * Real.sqrt (unitBallVol d * (R / 2) ^ d) ≤ ‖u‖ := by
    have hu_sq : (a * Real.sqrt (unitBallVol d * (R / 2) ^ d)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      let B_half := Metric.closedBall (0 : Rd d) (R / 2)
      have hB_half : MeasurableSet B_half := isClosed_closedBall.measurableSet
      have hvol_half : volume B_half = ENNReal.ofReal (unitBallVol d * (R / 2) ^ d) :=
        volume_closedBall_Rd d 0 (half_pos hR).le
      have hpt : ∀ᵐ x : Rd d ∂volume,
          B_half.indicator (fun _ : Rd d => a ^ 2) x ≤ ‖(u : Rd d → ℂ) x‖ ^ 2 := by
        filter_upwards [(memLp_two_contrastExtND isClosed_closedBall.measurableSet hR Subset.rfl
            (modulatedBumpLInfND hd hR α M)).coeFn_toLp,
          contrastExtND_modulatedBumpLInfND_ae hd hR α M] with x hx1 hx2
        change B_half.indicator (fun _ : Rd d => a ^ 2) x ≤
          ‖((modulatedBumpL2ND hd hR α M : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ) x‖ ^ 2
        have hu_x : ((modulatedBumpL2ND hd hR α M : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ)
            x = modulatedBumpFunND hd hR α M x := by
          rw [← hx2]; exact hx1
        rw [hu_x]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have hb1 : radialBumpND d hR x = 1 := (radialBumpND d hR).one_of_mem_closedBall hx
          unfold modulatedBumpFunND
          have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
              ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ)))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre : (2 * (Real.pi : ℂ) * Complex.I *
                ((M : ℂ) * (⟪EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ))).re = 0 := by
              simp [Complex.mul_re, Complex.I_re, Complex.I_im]
            rw [hre, Real.exp_zero]
          rw [hb1, norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg zero_le_one, mul_one]
        · rw [Set.indicator_of_notMem hx]; positivity
      have hB_int : Integrable (B_half.indicator (fun _ : Rd d => a ^ 2)) volume := by
        have hfin : volume B_half < ⊤ := by rw [hvol_half]; exact ENNReal.ofReal_lt_top
        exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hB_half
      have hu_int : Integrable (fun x : Rd d => ‖(u : Rd d → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc (a * Real.sqrt (unitBallVol d * (R / 2) ^ d)) ^ 2
          = (volume B_half).toReal * a ^ 2 := by
            rw [hvol_half, ENNReal.toReal_ofReal hvol_pos.le, mul_pow,
              Real.sq_sqrt hvol_pos.le, mul_comm]
        _ = ∫ x : Rd d, B_half.indicator (fun _ : Rd d => a ^ 2) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul, Measure.real]
        _ ≤ ∫ x : Rd d, ‖(u : Rd d → ℂ) x‖ ^ 2 := integral_mono_ae hB_int hu_int hpt
    nlinarith [norm_nonneg u, mul_pos ha_pos hsqrt_pos]
  have ha_ge : 2 ^ (-(α / 2)) * M ^ (-α) ≤ a := by
    dsimp only [a]
    have hM_pos : 0 < M := by linarith
    have hle : 1 + M ^ 2 ≤ 2 * M ^ 2 := by nlinarith
    have h1 : (2 * M ^ 2) ^ (-(α / 2)) ≤ (1 + M ^ 2) ^ (-(α / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hle (by positivity))
    have h2 : (2 * M ^ 2) ^ (-(α / 2)) = 2 ^ (-(α / 2)) * M ^ (-α) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg M), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM_pos.le]
      congr 2; push_cast; ring
    linarith
  calc (2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)) * M ^ (-α)
      = (2 ^ (-(α / 2)) * M ^ (-α)) * Real.sqrt (unitBallVol d * (R / 2) ^ d) := by ring
    _ ≤ a * Real.sqrt (unitBallVol d * (R / 2) ^ d) :=
        mul_le_mul_of_nonneg_right ha_ge hsqrt_pos.le
    _ ≤ ‖u‖ := hu_ge_a

/-- **Uniform `H^α(ℝᵈ)` Sobolev Bound for `modulatedBumpLInfND` Independent of Frequency `M`:** -/
theorem exists_uniform_sobolev_bound_modulatedBumpND {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {α : ℝ} (hα : 0 < α) :
    ∃ S_H : ℝ, 0 ≤ S_H ∧ ∀ M : ℝ,
      Integrable (fun ζ : Rd d =>
        ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2) volume ∧
      ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2 ≤ S_H ^ 2 := by
  obtain ⟨ψ, hψ⟩ := radialBumpSchwartzND (d := d) hR
  let fhat : 𝓢(Rd d, ℂ) := 𝓕 ψ
  have hfhat_int0 : Integrable (fun u : Rd d => ‖fhat u‖ ^ 2) volume := by
    have h0 : Integrable (fun u : Rd d => ‖fhat u‖) volume := by
      simpa using fhat.integrable_pow_mul volume 0
    refine (h0.const_mul (SchwartzMap.seminorm ℝ 0 0 fhat)).mono'
      (fhat.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    have h0' : ‖fhat u‖ ≤ SchwartzMap.seminorm ℝ 0 0 fhat := by
      simpa using SchwartzMap.norm_pow_mul_le_seminorm ℝ fhat 0 u
    exact mul_le_mul_of_nonneg_right h0'
      (norm_nonneg _)
  have hfhat_intα : Integrable (fun u : Rd d => ‖u‖ ^ (2 * α) * ‖fhat u‖ ^ 2) volume := by
    let m : ℕ := Nat.ceil (2 * α)
    let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 fhat
    have hdom : Integrable (fun u : Rd d => C₀ * (‖fhat u‖ + ‖u‖ ^ m * ‖fhat u‖)) volume := by
      have h0 : Integrable (fun u : Rd d => ‖fhat u‖) volume := by
        simpa using fhat.integrable_pow_mul volume 0
      exact (h0.add (fhat.integrable_pow_mul volume m)).const_mul C₀
    refine hdom.mono' (((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
        (fhat.continuous.norm.pow 2)).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    have hfu : ‖fhat u‖ ≤ C₀ := by simpa [C₀] using SchwartzMap.norm_pow_mul_le_seminorm ℝ fhat 0 u
    have hpow : ‖u‖ ^ (2 * α) ≤ 1 + ‖u‖ ^ m := by
      by_cases h1 : ‖u‖ ≤ 1
      · linarith [Real.rpow_le_one (norm_nonneg u) h1 (by positivity : 0 ≤ 2 * α),
          pow_nonneg (norm_nonneg u) m]
      · push Not at h1
        have hrm := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil (2 * α))
        rw [Real.rpow_natCast] at hrm
        linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖u‖ ^ (2 * α) * ‖fhat u‖ ^ 2 = ‖fhat u‖ * (‖u‖ ^ (2 * α) * ‖fhat u‖) := by ring
      _ ≤ C₀ * ((1 + ‖u‖ ^ m) * ‖fhat u‖) :=
          mul_le_mul hfu (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity)
            (apply_nonneg _ _)
      _ = C₀ * (‖fhat u‖ + ‖u‖ ^ m * ‖fhat u‖) := by ring
  let I_val : ℝ := 2 ^ (2 * α) * ((∫ u : Rd d, ‖u‖ ^ (2 * α) * ‖fhat u‖ ^ 2) +
    ∫ u : Rd d, ‖fhat u‖ ^ 2)
  have hI_nn : 0 ≤ I_val := by
    dsimp only [I_val]
    exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => sq_nonneg _))
  refine ⟨Real.sqrt I_val, Real.sqrt_nonneg _, fun M => ?_⟩
  let ξ₀ : Rd d := M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hξ₀_norm : ‖ξ₀‖ = |M| := by
    dsimp only [ξ₀]
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hF_eq : ∀ ζ : Rd d,
      𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R) (modulatedBumpLInfND hd hR α M)) ζ =
        (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) * fhat (ζ - ξ₀) := fun ζ => by
    have h1 : 𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R) (modulatedBumpLInfND hd hR α M)) ζ =
        𝓕 (modulatedBumpFunND hd hR α M) ζ := by
      rw [Real.fourier_eq', Real.fourier_eq']
      refine integral_congr_ae ?_
      filter_upwards [contrastExtND_modulatedBumpLInfND_ae hd hR α M] with x hx
      rw [hx]
    rw [h1, fourier_modulatedBumpFunND hd hR α M ζ]
    congr 1
    change 𝓕 (fun x : Rd d => ((radialBumpND d hR x : ℝ) : ℂ)) (ζ - ξ₀) = 𝓕 (ψ : Rd d → ℂ) (ζ - ξ₀)
    have hfun : (fun x : Rd d => ((radialBumpND d hR x : ℝ) : ℂ)) = (ψ : Rd d → ℂ) :=
      funext fun x => (hψ x).symm
    rw [hfun]
  have hnorm_sq : ∀ ζ : Rd d,
      ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R) (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2 =
        (1 + M ^ 2) ^ (-α) * ‖fhat (ζ - ξ₀)‖ ^ 2 := fun ζ => by
    rw [hF_eq ζ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _), mul_pow,
      ← Real.rpow_natCast ((1 + M ^ 2) ^ (-(α / 2))) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + M ^ 2)]
    congr 2; push_cast; ring
  have hdom_shift : Integrable (fun ζ : Rd d =>
      2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2 + ‖fhat (ζ - ξ₀)‖ ^ 2)) volume :=
    ((hfhat_intα.comp_sub_right ξ₀).add (hfhat_int0.comp_sub_right ξ₀)).const_mul (2 ^ (2 * α))
  have hpt_le : ∀ ζ : Rd d,
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2 ≤
        2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2 + ‖fhat (ζ - ξ₀)‖ ^ 2) := by
    intro ζ
    rw [hnorm_sq ζ]
    have htri : ‖ζ‖ ≤ ‖ζ - ξ₀‖ + |M| := by
      rw [← hξ₀_norm]
      have heq : ζ = (ζ - ξ₀) + ξ₀ := by abel
      calc ‖ζ‖ = ‖(ζ - ξ₀) + ξ₀‖ := by rw [← heq]
        _ ≤ ‖ζ - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
    have hpow_le : ‖ζ‖ ^ (2 * α) ≤ 2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) + |M| ^ (2 * α)) :=
      (Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)).trans
        (add_rpow_le_two_rpow_mul_add (norm_nonneg _) (abs_nonneg M) (by positivity))
    have hc1 : (1 + M ^ 2) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg M]) hα.le)
    have hc2 : |M| ^ (2 * α) * (1 + M ^ 2) ^ (-α) ≤ 1 := by
      have hsq : |M| ^ (2 * α) = (M ^ 2) ^ α := by
        have h1 : (M ^ 2) ^ α = (|M| ^ (2 : ℕ)) ^ α := by rw [sq_abs]
        rw [h1, ← Real.rpow_natCast |M| 2, ← Real.rpow_mul (abs_nonneg M), Nat.cast_ofNat]
      rw [hsq, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_rpow (sq_nonneg M) (by linarith) hα.le
    calc ‖ζ‖ ^ (2 * α) * ((1 + M ^ 2) ^ (-α) * ‖fhat (ζ - ξ₀)‖ ^ 2)
        ≤ (2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) + |M| ^ (2 * α))) *
            ((1 + M ^ 2) ^ (-α) * ‖fhat (ζ - ξ₀)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = 2 ^ (2 * α) * (((1 + M ^ 2) ^ (-α)) * (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2) +
            (|M| ^ (2 * α) * (1 + M ^ 2) ^ (-α)) * ‖fhat (ζ - ξ₀)‖ ^ 2) := by ring
      _ ≤ 2 ^ (2 * α) * (1 * (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2) +
            1 * ‖fhat (ζ - ξ₀)‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg zero_le_two _)
          exact add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
            (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))
      _ = 2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2 + ‖fhat (ζ - ξ₀)‖ ^ 2) := by ring
  have hint_M : Integrable (fun ζ : Rd d =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
        (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (fun ζ : Rd d =>
        ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2) volume := by
      have hfn : (fun ζ : Rd d =>
            ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
              (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2) =
          fun ζ => ‖ζ‖ ^ (2 * α) * ((1 + M ^ 2) ^ (-α) * ‖fhat (ζ - ξ₀)‖ ^ 2) := by
        ext ζ; rw [hnorm_sq ζ]
      rw [hfn]
      exact ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
        (continuous_const.mul
          ((fhat.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)))
        |>.aestronglyMeasurable
    refine hdom_shift.mono' hmeas (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt_le ζ
  refine ⟨hint_M, ?_⟩
  rw [Real.sq_sqrt hI_nn]
  calc ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2
      ≤ ∫ ζ : Rd d, 2 ^ (2 * α) *
          (‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2 + ‖fhat (ζ - ξ₀)‖ ^ 2) :=
        integral_mono hint_M hdom_shift hpt_le
    _ = 2 ^ (2 * α) * ((∫ ζ : Rd d, ‖ζ - ξ₀‖ ^ (2 * α) * ‖fhat (ζ - ξ₀)‖ ^ 2) +
          ∫ ζ : Rd d, ‖fhat (ζ - ξ₀)‖ ^ 2) := by
        rw [integral_const_mul, integral_add (hfhat_intα.comp_sub_right ξ₀)
          (hfhat_int0.comp_sub_right ξ₀)]
    _ = I_val := by
        dsimp only [I_val]
        rw [integral_sub_right_eq_self (fun u : Rd d => ‖u‖ ^ (2 * α) * ‖fhat u‖ ^ 2) ξ₀,
          integral_sub_right_eq_self (fun u : Rd d => ‖fhat u‖ ^ 2) ξ₀]

/-- **SUPER-POLYNOMIAL FAR-FIELD DECAY & TOTAL IMPOSSIBILITY OF ANY HÖLDER RATE ON `C_c^∞(B_R)`:**
For EVERY dimension `d ≥ 1`, EVERY wavenumber `k : ℝ`, EVERY scatterer radius `R > 0`, and EVERY
Sobolev order `α > 0`, there is a uniform `H^α(ℝᵈ)` bound `S_H ≥ 0` on the smooth compactly
supported contrast family `η_M ∈ C_c^∞(B_R)` such that:
1. For EVERY order `m : ℕ`, the supremum over ALL physical unit directions `ω, θ ∈ S^{d-1}` of
   the physical Born far-field amplitude decays faster than `O(M^{-m})`, AND
2. **NO reconstruction algorithm whatsoever** (`ℛ : ((S^{d-1} × S^{d-1}) → ℂ) → L²(ℝᵈ)`) can
   achieve **ANY** polynomial Hölder rate `O(δ^γ)` (`∀ γ > 0`) on `C_c^∞(B_R)`! -/
theorem no_holder_stability_for_compact_farField_ND {d : ℕ} (hd : 1 ≤ d) (k : ℝ)
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) R
    ∃ S_H : ℝ, 0 ≤ S_H ∧
      (∀ M : ℝ,
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2) volume ∧
        ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND hd hR α M)) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      (∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
        ∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
          ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k (contrastExtND X (modulatedBumpLInfND hd hR α M)) ω θ‖ ≤
              C_m * M ^ (-(m : ℝ))) ∧
      (∀ (ℛ : (Rd d → Rd d → ℂ) → Lp ℂ 2 (volume : Measure (Rd d))) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
          ∀ δ : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
              ‖bornFarFieldND k (contrastExtND X (modulatedBumpLInfND hd hR α M)) ω θ‖ ≤ δ) →
            max ‖ℛ (bornFarFieldND k 0) - 0‖
                ‖ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M‖ ≤ C * δ ^ γ)) := by
  dsimp only
  obtain ⟨S_H, hSH_nn, hsob⟩ := exists_uniform_sobolev_bound_modulatedBumpND hd hR hα
  obtain ⟨ψ, hψ⟩ := radialBumpSchwartzND (d := d) hR
  let fhat : 𝓢(Rd d, ℂ) := 𝓕 ψ
  let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
  have hsuper : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖bornFarFieldND k (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ω θ‖ ≤ C_m * M ^ (-(m : ℝ)) := by
    intro m
    let Sm : ℝ := SchwartzMap.seminorm ℝ m 0 fhat
    have hSm_nn : 0 ≤ Sm := apply_nonneg _ _
    let C_m : ℝ := k ^ 2 * (Sm + 1) * 2 ^ m + 1
    refine ⟨C_m, by positivity, fun M hM ω θ hω hθ => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : 0 < M := by linarith
    have hMk : 2 * |k| / Real.pi ≤ M := by
      linarith [le_trans (le_max_left _ _) hM]
    let ζ : Rd d := (k / (2 * Real.pi)) • (ω - θ)
    let ξ₀ : Rd d := M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hζ_le : ‖ζ‖ ≤ |k| / Real.pi := by
      dsimp only [ζ]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hdiff : ‖ω - θ‖ ≤ 2 := by
        calc ‖ω - θ‖ ≤ ‖ω‖ + ‖θ‖ := norm_sub_le ω θ
          _ = 2 := by rw [hω, hθ]; norm_num
      calc |k| / (2 * Real.pi) * ‖ω - θ‖ ≤ |k| / (2 * Real.pi) * 2 :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = |k| / Real.pi := by field_simp [Real.pi_pos.ne']
    have hξ₀_norm : ‖ξ₀‖ = M := by
      dsimp only [ξ₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
    have hdist_ge : M / 2 ≤ ‖ζ - ξ₀‖ := by
      have hrev : ‖ξ₀‖ - ‖ζ‖ ≤ ‖ζ - ξ₀‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le ξ₀ ζ
      have h2k : 2 * (|k| / Real.pi) = 2 * |k| / Real.pi := by ring
      linarith
    have hF_eq : 𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
        (modulatedBumpLInfND hd hR α M)) ζ =
        (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) * fhat (ζ - ξ₀) := by
      have h1 : 𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
          (modulatedBumpLInfND hd hR α M)) ζ = 𝓕 (modulatedBumpFunND hd hR α M) ζ := by
        rw [Real.fourier_eq', Real.fourier_eq']
        refine integral_congr_ae ?_
        filter_upwards [contrastExtND_modulatedBumpLInfND_ae hd hR α M] with x hx
        rw [hx]
      rw [h1, fourier_modulatedBumpFunND hd hR α M ζ]
      congr 1
      change 𝓕 (fun x : Rd d => ((radialBumpND d hR x : ℝ) : ℂ)) (ζ - ξ₀) =
        𝓕 (ψ : Rd d → ℂ) (ζ - ξ₀)
      have hfun : (fun x : Rd d => ((radialBumpND d hR x : ℝ) : ℂ)) = (ψ : Rd d → ℂ) :=
        funext fun x => (hψ x).symm
      rw [hfun]
    have hsch : ‖fhat (ζ - ξ₀)‖ ≤ Sm * 2 ^ m * M ^ (-(m : ℝ)) := by
      have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ fhat m (ζ - ξ₀)
      have hpow_pos : 0 < (M / 2) ^ m := by positivity
      have h2 : (M / 2) ^ m * ‖fhat (ζ - ξ₀)‖ ≤ Sm := by
        calc (M / 2) ^ m * ‖fhat (ζ - ξ₀)‖
            ≤ ‖ζ - ξ₀‖ ^ m * ‖fhat (ζ - ξ₀)‖ :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hdist_ge m) (norm_nonneg _)
          _ ≤ Sm := h1
      have hdiv : ‖fhat (ζ - ξ₀)‖ ≤ Sm / (M / 2) ^ m := (le_div_iff₀' hpow_pos).mpr h2
      calc ‖fhat (ζ - ξ₀)‖ ≤ Sm / (M / 2) ^ m := hdiv
        _ = Sm * 2 ^ m * (M ^ m)⁻¹ := by
            rw [div_pow]; field_simp [hM_pos.ne']
        _ = Sm * 2 ^ m * M ^ (-(m : ℝ)) := by
            rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast]
    have hc1 : (1 + M ^ 2) ^ (-(α / 2)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg M]) (by positivity))
    unfold bornFarFieldND
    change ‖((k ^ 2 : ℝ) : ℂ) * 𝓕 (contrastExtND (Metric.closedBall (0 : Rd d) R)
      (modulatedBumpLInfND hd hR α M)) ζ‖ ≤ C_m * M ^ (-(m : ℝ))
    rw [hF_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg k),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _)]
    calc k ^ 2 * ((1 + M ^ 2) ^ (-(α / 2)) * ‖fhat (ζ - ξ₀)‖)
        ≤ k ^ 2 * (1 * (Sm * 2 ^ m * M ^ (-(m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc1 hsch (norm_nonneg _) zero_le_one) (sq_nonneg k)
      _ = (k ^ 2 * Sm * 2 ^ m) * M ^ (-(m : ℝ)) := by ring
      _ ≤ C_m * M ^ (-(m : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hM_pos.le _)
          dsimp only [C_m]
          nlinarith [sq_nonneg k, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
  refine ⟨S_H, hSH_nn, hsob, hsuper, fun ℛ {C γ} hC hγ hhold => ?_⟩
  let m : ℕ := Nat.ceil (α / γ) + 1
  have hm_gt : α < (m : ℝ) * γ := by
    have h2 : α / γ < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (α / γ)]
    exact (div_lt_iff₀ hγ).mp h2
  obtain ⟨C_m, hCm_pos, hCm⟩ := hsuper m
  have hexp_pos : 0 < (m : ℝ) * γ - α := sub_pos.mpr hm_gt
  let c₁ : ℝ := 2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.sqrt_pos.mpr (mul_pos (unitBallVol_pos d) (by positivity)))
  let K : ℝ := 2 * C * C_m ^ γ / c₁
  let M : ℝ := max (max M₀ 2) ((K + 1) ^ (((m : ℝ) * γ - α)⁻¹))
  have hM_ge : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM_ge
  have hM_pos : 0 < M := by linarith
  have hK_nn : 0 ≤ K := by positivity
  have hM_pow_gt : K < M ^ ((m : ℝ) * γ - α) := by
    have hbase : (K + 1) ^ (((m : ℝ) * γ - α)⁻¹) ≤ M := le_max_right _ _
    have hpow := Real.rpow_le_rpow (by positivity) hbase hexp_pos.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ K + 1), inv_mul_cancel₀ hexp_pos.ne',
      Real.rpow_one] at hpow
    linarith
  have hhi := hhold M hM_ge (C_m * M ^ (-(m : ℝ))) (hCm M hM_ge)
  have hlo : (1 / 2 : ℝ) * (c₁ * M ^ (-α)) ≤
      max ‖ℛ (bornFarFieldND k 0) - 0‖ ‖ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M‖ := by
    have htri : ‖modulatedBumpL2ND hd hR α M‖ ≤
        ‖ℛ (bornFarFieldND k 0) - 0‖ + ‖ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M‖ := by
      have heq : modulatedBumpL2ND hd hR α M =
          (ℛ (bornFarFieldND k 0) - 0) -
            (ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M) := by
        abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have h1 := norm_modulatedBumpL2ND_ge hd hR hα hM1
    linarith [le_max_left ‖ℛ (bornFarFieldND k 0) - 0‖
        ‖ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M‖,
      le_max_right ‖ℛ (bornFarFieldND k 0) - 0‖
        ‖ℛ (bornFarFieldND k 0) - modulatedBumpL2ND hd hR α M‖]
  have hpow3 : (C_m * M ^ (-(m : ℝ))) ^ γ = C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by
    rw [Real.mul_rpow hCm_pos.le (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le]
    congr 2; ring
  rw [hpow3] at hhi
  have hcomb : (1 / 2 : ℝ) * c₁ * M ^ (-α) ≤ C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hM_pos ((m : ℝ) * γ)).le
  have hlhs_eq : (1 / 2 : ℝ) * c₁ * M ^ (-α) * M ^ ((m : ℝ) * γ) =
      (1 / 2 : ℝ) * c₁ * M ^ ((m : ℝ) * γ - α) := by
    rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; ring
  have hrhs_eq : C * C_m ^ γ * M ^ (-((m : ℝ) * γ)) * M ^ ((m : ℝ) * γ) = C * C_m ^ γ := by
    rw [mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hlhs_eq, hrhs_eq] at hmul
  have hM_le_K : M ^ ((m : ℝ) * γ - α) ≤ K := by
    dsimp only [K]; rw [le_div_iff₀ hc₁_pos]; linarith
  linarith

/-- **EXACT MANDACHE `Ω((log(C₂ / δ))^{-α})` MINIMAX LOWER BOUND FOR EXTERIOR EVANESCENT
BOUNDARY PROBES ON `C_c^∞(B_R)` (`∀ d ≥ 2`, hence `∀ d ≥ 3`!):** -/
theorem evanescent_boundary_probe_mandache_lower_bound_ND {d : ℕ} (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {k R L α : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hRL : 2 * R < L) (hα : 0 < α) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) R
    let g : ℝ := L / 2 - R
    let C₂ : ℝ := k ^ 2 * (unitBallVol d * R ^ d)
    let c₁ : ℝ := 2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)
    let M₀ : ℝ := max (2 * |k|) 1
    ∃ S_H : ℝ, 0 ≤ S_H ∧
      (∀ M : ℝ,
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ζ‖ ^ 2) volume ∧
        ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ C₂ * Real.exp (-g * M₀) →
        let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ)
        M₀ ≤ M_δ ∧
        ‖evanescentBoundaryProbeND hd b k M_δ L
          (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M_δ)‖ ≤ δ ∧
        ∀ ℛ : ℂ → Lp ℂ 2 (volume : Measure (Rd d)),
          (c₁ * g ^ α / 2) * (Real.log (C₂ / δ)) ^ (-α) ≤
            max ‖ℛ 0 - 0‖ ‖ℛ 0 - modulatedBumpL2ND (by omega : 1 ≤ d) hR α M_δ‖ := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  obtain ⟨S_H, hSH_nn, hsob⟩ := exists_uniform_sobolev_bound_modulatedBumpND hd1 hR hα
  let g : ℝ := L / 2 - R
  have hg_pos : 0 < g := by dsimp only [g]; linarith
  let C₂ : ℝ := k ^ 2 * (unitBallVol d * R ^ d)
  have hC₂_pos : 0 < C₂ :=
    mul_pos (sq_pos_of_ne_zero hk) (mul_pos (unitBallVol_pos d) (pow_pos hR d))
  let c₁ : ℝ := 2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)
  have hc₁_pos : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.sqrt_pos.mpr (mul_pos (unitBallVol_pos d) (by positivity)))
  let M₀ : ℝ := max (2 * |k|) 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  refine ⟨S_H, hSH_nn, hsob, fun {δ} hδ0 hδ_le => ?_⟩
  let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ)
  have hlog_ge : g * M₀ ≤ Real.log (C₂ / δ) := by
    have h1 : Real.exp (g * M₀) ≤ C₂ / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos (g * M₀)).le
      have hexp : Real.exp (-g * M₀) * Real.exp (g * M₀) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith [show C₂ * Real.exp (-g * M₀) * Real.exp (g * M₀) = C₂ by
        rw [mul_assoc, hexp, mul_one]]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hM_ge : M₀ ≤ M_δ := by
    dsimp only [M_δ]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hg_pos, mul_comm]
    exact hlog_ge
  have hM1 : 1 ≤ M_δ := le_trans hM₀_ge1 hM_ge
  have hM2k : 2 * |k| ≤ M_δ := le_trans (le_max_left _ _) hM_ge
  have hlog_pos : 0 < Real.log (C₂ / δ) :=
    lt_of_lt_of_le (mul_pos hg_pos (by linarith)) hlog_ge
  have hκ_ge : M_δ / 2 ≤ Real.sqrt (M_δ ^ 2 - k ^ 2) := by
    have hsq : (M_δ / 2) ^ 2 ≤ M_δ ^ 2 - k ^ 2 := by
      have hk_le : k ^ 2 ≤ (M_δ / 2) ^ 2 := by
        have h1 : |k| ≤ M_δ / 2 := by linarith
        have h2 := mul_self_le_mul_self (abs_nonneg k) h1
        simpa only [← sq, sq_abs] using h2
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith : 0 ≤ M_δ / 2)] at h1
  have hprobe :
      ‖evanescentBoundaryProbeND hd b k M_δ L (modulatedBumpLInfND hd1 hR α M_δ)‖ ≤ δ := by
    have h1 := norm_evanescentBoundaryProbeND_le hd b k M_δ (L := L)
      isClosed_closedBall.measurableSet hR Subset.rfl (modulatedBumpLInfND hd1 hR α M_δ)
    have hη_le : ‖modulatedBumpLInfND hd1 hR α M_δ‖ ≤ 1 :=
      norm_modulatedBumpLInfND_le_one hd1 hR hα.le M_δ
    have hexp_le : Real.exp (-2 * g * Real.sqrt (M_δ ^ 2 - k ^ 2)) ≤ Real.exp (-g * M_δ) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc ‖evanescentBoundaryProbeND hd b k M_δ L (modulatedBumpLInfND hd1 hR α M_δ)‖
        ≤ C₂ * ‖modulatedBumpLInfND hd1 hR α M_δ‖ *
            Real.exp (-2 * g * Real.sqrt (M_δ ^ 2 - k ^ 2)) := h1
      _ ≤ C₂ * 1 * Real.exp (-g * M_δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hη_le hC₂_pos.le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = C₂ * Real.exp (-Real.log (C₂ / δ)) := by
          rw [mul_one]; congr 2; dsimp only [M_δ]; field_simp [hg_pos.ne']
      _ = C₂ * (C₂ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC₂_pos hδ0)]
      _ = δ := by field_simp [hC₂_pos.ne', hδ0.ne']
  refine ⟨hM_ge, hprobe, fun ℛ => ?_⟩
  have hpow : M_δ ^ (-α) = g ^ α * (Real.log (C₂ / δ)) ^ (-α) := by
    dsimp only [M_δ]
    rw [one_div, Real.mul_rpow (inv_nonneg.mpr hg_pos.le) hlog_pos.le,
      Real.inv_rpow hg_pos.le, Real.rpow_neg hg_pos.le, inv_inv]
  have htri : ‖modulatedBumpL2ND hd1 hR α M_δ‖ ≤
      ‖ℛ 0 - 0‖ + ‖ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ‖ := by
    have heq : modulatedBumpL2ND hd1 hR α M_δ =
        (ℛ 0 - 0) - (ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ) := by abel
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  have hsep := norm_modulatedBumpL2ND_ge hd1 hR hα hM1
  have hmax0 : ‖ℛ 0 - 0‖ ≤ max ‖ℛ 0 - 0‖ ‖ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ‖ := le_max_left _ _
  have hmax1 : ‖ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ‖ ≤
      max ‖ℛ 0 - 0‖ ‖ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ‖ := le_max_right _ _
  calc (c₁ * g ^ α / 2) * (Real.log (C₂ / δ)) ^ (-α)
      = (1 / 2 : ℝ) * (c₁ * M_δ ^ (-α)) := by rw [hpow]; ring
    _ ≤ (1 / 2 : ℝ) * ‖modulatedBumpL2ND hd1 hR α M_δ‖ :=
        mul_le_mul_of_nonneg_left hsep (by norm_num)
    _ ≤ max ‖ℛ 0 - 0‖ ‖ℛ 0 - modulatedBumpL2ND hd1 hR α M_δ‖ := by linarith

/-- **Exact `d`-Dim Modulated Gaussian `H^α(ℝᵈ)` Family (`d ≥ 1`):**
`g_M(x) = (1 + M²)^{-α/2} exp(-π ‖x‖² + 2π i M ⟨e₀, x⟩)`. -/
def modulatedGaussianFunND {d : ℕ} (hd : 1 ≤ d) (α M : ℝ) (x : Rd d) : ℂ :=
  (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (⟪M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ))

/-- Exact closed-form `d`-dimensional Fourier transform of `modulatedGaussianFunND`:
`𝓕 g_M ζ = (1 + M²)^{-α/2} exp(-π ‖M e₀ - ζ‖²)`! -/
theorem fourier_modulatedGaussianFunND {d : ℕ} (hd : 1 ≤ d) (α M : ℝ) (ζ : Rd d) :
    𝓕 (modulatedGaussianFunND hd α M) ζ =
      (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) *
          (‖M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) - ζ‖ : ℂ) ^ 2) := by
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have h1 := fourier_gaussian_innerProductSpace' (V := Rd d) (b := (Real.pi : ℂ)) hb
    (M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) ζ
  have hpi_div : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (Module.finrank ℝ (Rd d) / 2 : ℂ) = 1 := by
    rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'), Complex.one_cpow]
  rw [hpi_div, one_mul] at h1
  have hexp_simp : -(Real.pi : ℂ) ^ 2 *
      (‖M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) - ζ‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
      -(Real.pi : ℂ) * (‖M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) - ζ‖ : ℂ) ^ 2 := by
    have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hne]
  rw [hexp_simp] at h1
  have hfun : modulatedGaussianFunND hd α M =
      (((1 + M ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) •
        (fun x : Rd d => Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            (⟪M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), x⟫ : ℂ))) := by
    ext x; rfl
  rw [hfun, Real.fourier_eq', ← h1, Real.fourier_eq']
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

private theorem integrable_rexp_neg_mul_sq_norm_ND {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Rd d => Real.exp (-b * ‖x‖ ^ 2)) (volume : Measure (Rd d)) := by
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d)
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : Rd d)).norm
  refine h1.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simp [sq]

private theorem integrable_rpow_mul_rexp_neg_mul_sq_norm_ND {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : Rd d => ‖x‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2))
      (volume : Measure (Rd d)) := by
  let m : ℕ := Nat.ceil α
  have hm_ge : α ≤ (m : ℝ) := Nat.le_ceil α
  let C : ℝ := 1 + (Nat.factorial m : ℝ) / Real.pi ^ m
  have hC_pos : 0 < C := by positivity
  have hdom : Integrable (fun x : Rd d => C * Real.exp (-Real.pi * ‖x‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_sq_norm_ND Real.pi_pos).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun x : Rd d => ‖x‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2)) volume :=
    ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : ‖x‖ ^ (2 * α) ≤ 1 + (‖x‖ ^ 2) ^ m := by
    have hsq_eq : ‖x‖ ^ (2 * α) = (‖x‖ ^ 2) ^ α := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]
    rw [hsq_eq]
    by_cases h1 : ‖x‖ ^ 2 ≤ 1
    · linarith [Real.rpow_le_one (sq_nonneg ‖x‖) h1 hα.le, pow_nonneg (sq_nonneg ‖x‖) m]
    · push Not at h1
      have hrm := Real.rpow_le_rpow_of_exponent_le h1.le hm_ge
      rw [Real.rpow_natCast] at hrm
      linarith
  have hexp_ge : (Real.pi * ‖x‖ ^ 2) ^ m / (Nat.factorial m : ℝ) ≤
      Real.exp (Real.pi * ‖x‖ ^ 2) :=
    Real.pow_div_factorial_le_exp (Real.pi * ‖x‖ ^ 2) (by positivity) m
  have hterm : (‖x‖ ^ 2) ^ m * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
      (Nat.factorial m : ℝ) / Real.pi ^ m := by
    have h1 : (Real.pi * ‖x‖ ^ 2) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (Real.pi * ‖x‖ ^ 2) := by
      have h' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_ge
      linarith
    rw [mul_pow] at h1
    have h2 : (‖x‖ ^ 2) ^ m ≤ ((Nat.factorial m : ℝ) / Real.pi ^ m) *
        Real.exp (Real.pi * ‖x‖ ^ 2) := by
      have hpi_m : 0 < Real.pi ^ m := pow_pos Real.pi_pos m
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi_m, mul_comm]
      exact h1
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-Real.pi * ‖x‖ ^ 2)).le
    have hcancel : Real.exp (Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (‖x‖ ^ 2) ^ m * Real.exp (-Real.pi * ‖x‖ ^ 2)
        ≤ (Nat.factorial m : ℝ) / Real.pi ^ m *
            (Real.exp (Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) := by linarith
      _ = (Nat.factorial m : ℝ) / Real.pi ^ m := by rw [hcancel, mul_one]
  have hsplit : Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) =
      Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le1 : Real.exp (-Real.pi * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])
  calc ‖x‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2)
      ≤ (1 + (‖x‖ ^ 2) ^ m) * (Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (Real.exp (-Real.pi * ‖x‖ ^ 2) + (‖x‖ ^ 2) ^ m * Real.exp (-Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) := by ring
    _ ≤ C * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        dsimp only [C]; linarith

theorem memLp_two_modulatedGaussianFunND {d : ℕ} (hd : 1 ≤ d) (α M : ℝ) :
    MemLp (modulatedGaussianFunND hd α M) 2 (volume : Measure (Rd d)) := by
  have hcont : Continuous (modulatedGaussianFunND hd α M) := by
    unfold modulatedGaussianFunND
    fun_prop
  have hint_sq : Integrable (fun x : Rd d => ‖modulatedGaussianFunND hd α M x‖ ^ 2) volume := by
    have hfun : (fun x : Rd d => ‖modulatedGaussianFunND hd α M x‖ ^ 2) =
        fun x : Rd d => (1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) := by
      ext x
      unfold modulatedGaussianFunND
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _),
        Complex.norm_exp, mul_pow, ← Real.rpow_natCast ((1 + M ^ 2) ^ (-(α / 2))) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + M ^ 2)]
      have hre : (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I *
          (⟪M • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), x⟫ : ℂ)).re =
          -Real.pi * ‖x‖ ^ 2 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im, sq]
      rw [hre, ← Real.exp_nat_mul]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hfun]
    exact (integrable_rexp_neg_mul_sq_norm_ND (by positivity : 0 < 2 * Real.pi)).const_mul _
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq

/-- `L²(ℝᵈ)` element for the modulated Gaussian family `modulatedGaussianFunND hd α M`. -/
def modulatedGaussianL2ND {d : ℕ} (hd : 1 ≤ d) (α M : ℝ) :
    Lp ℂ 2 (volume : Measure (Rd d)) :=
  (memLp_two_modulatedGaussianFunND hd α M).toLp (modulatedGaussianFunND hd α M)

/-- Exact closed-form `L²(ℝᵈ)` norm of `modulatedGaussianL2ND`:
`‖g_M‖_{L²} = 2^{-d/4} * (1 + M²)^{-α/2}`! -/
theorem norm_modulatedGaussianL2ND {d : ℕ} (hd : 1 ≤ d) (α M : ℝ) :
    ‖modulatedGaussianL2ND hd α M‖ = 2 ^ (-(d : ℝ) / 4) * (1 + M ^ 2) ^ (-(α / 2)) := by
  have hsq : ‖modulatedGaussianL2ND hd α M‖ ^ 2 = 2 ^ (-(d : ℝ) / 2) * (1 + M ^ 2) ^ (-α) := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hcongr : ∫ x : Rd d, ‖(modulatedGaussianL2ND hd α M : Rd d → ℂ) x‖ ^ 2 =
        ∫ x : Rd d, (1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_modulatedGaussianFunND hd α M).coeFn_toLp] with x hx
      unfold modulatedGaussianL2ND
      rw [hx]
      unfold modulatedGaussianFunND
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _),
        Complex.norm_exp, mul_pow, ← Real.rpow_natCast ((1 + M ^ 2) ^ (-(α / 2))) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + M ^ 2)]
      have hre : (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I *
          (⟪M • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), x⟫ : ℂ)).re =
          -Real.pi * ‖x‖ ^ 2 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im, sq]
      rw [hre, ← Real.exp_nat_mul]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hcongr, integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Rd d) (by positivity : 0 < 2 * Real.pi)]
    have hfin : Module.finrank ℝ (Rd d) = d := by
      rw [finrank_euclideanSpace_fin]
    have hdiv : Real.pi / (2 * Real.pi) = 2⁻¹ := by field_simp [Real.pi_pos.ne']
    rw [hfin, hdiv, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    have hneg : -((d : ℝ) / 2) = -(d : ℝ) / 2 := by ring
    rw [hneg, mul_comm]
  have hrhs_sq : (2 ^ (-(d : ℝ) / 4) * (1 + M ^ 2) ^ (-(α / 2))) ^ 2 =
      2 ^ (-(d : ℝ) / 2) * (1 + M ^ 2) ^ (-α) := by
    rw [mul_pow, ← Real.rpow_natCast (2 ^ (-(d : ℝ) / 4)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((1 + M ^ 2) ^ (-(α / 2))) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + M ^ 2)]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hrhs_nn : 0 ≤ 2 ^ (-(d : ℝ) / 4) * (1 + M ^ 2) ^ (-(α / 2)) := by positivity
  nlinarith [norm_nonneg (modulatedGaussianL2ND hd α M), hrhs_nn]

/-- **EXACT MANDACHE `Ω((log(k² / δ))^{-α/2})` MINIMAX LOWER BOUND FOR PHYSICAL `S^{d-1} × S^{d-1}`
BORN FAR-FIELD DATA ON `H^α(ℝᵈ)` MODULATED GAUSSIANS (`∀ d ≥ 1`, hence `∀ d ≥ 3`!):** -/
theorem gaussian_farField_mandache_log_minimax_lower_bound_ND {d : ℕ} (hd : 1 ≤ d)
    {k α : ℝ} (hk : k ≠ 0) (hα : 0 < α) :
    let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
    let c₁ : ℝ := 2 ^ (-(d : ℝ) / 4 - α / 2)
    ∃ S_H : ℝ, 0 ≤ S_H ∧
      (∀ M : ℝ,
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2)
          volume ∧
        ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ k ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) →
        let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k ^ 2 / δ))
        M₀ ≤ M_δ ∧
        (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖bornFarFieldND k (modulatedGaussianFunND hd α M_δ) ω θ‖ ≤ δ) ∧
        ∀ ℛ : (Rd d → Rd d → ℂ) → Lp ℂ 2 (volume : Measure (Rd d)),
          (c₁ * (Real.pi / 4) ^ (α / 2) / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2)) ≤
            max ‖ℛ (bornFarFieldND k 0) - 0‖
                ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ‖ := by
  dsimp only
  have hint0 : Integrable (fun u : Rd d => Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_ND (by positivity : 0 < 2 * Real.pi)
  have hintα : Integrable (fun u : Rd d => ‖u‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2))
      volume := integrable_rpow_mul_rexp_neg_mul_sq_norm_ND hα
  let I_val : ℝ := 2 ^ (2 * α) *
    ((∫ u : Rd d, ‖u‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2)) +
      ∫ u : Rd d, Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2))
  have hI_nn : 0 ≤ I_val := by
    dsimp only [I_val]
    exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hsob : ∀ M : ℝ,
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2)
        volume ∧
      ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2 ≤
        (Real.sqrt I_val) ^ 2 := by
    intro M
    let ξ₀ : Rd d := M • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hξ₀_norm : ‖ξ₀‖ = |M| := by
      dsimp only [ξ₀]
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
    have hnorm_sq : ∀ ζ : Rd d,
        ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2 =
          (1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2) := fun ζ => by
      rw [fourier_modulatedGaussianFunND hd α M ζ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) _),
        Complex.norm_exp, mul_pow, ← Real.rpow_natCast ((1 + M ^ 2) ^ (-(α / 2))) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + M ^ 2), ← Real.exp_nat_mul]
      have hre : (-(Real.pi : ℂ) * (‖ξ₀ - ζ‖ : ℂ) ^ 2).re = -Real.pi * ‖ζ - ξ₀‖ ^ 2 := by
        rw [norm_sub_rev]
        simp [Complex.mul_re, sq]
      rw [hre]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hdom_shift : Integrable (fun ζ : Rd d => 2 ^ (2 * α) *
        (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2) +
          Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2))) volume :=
      ((hintα.comp_sub_right ξ₀).add (hint0.comp_sub_right ξ₀)).const_mul (2 ^ (2 * α))
    have hpt_le : ∀ ζ : Rd d,
        ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2 ≤
          2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2) +
            Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := fun ζ => by
      rw [hnorm_sq ζ]
      have htri : ‖ζ‖ ≤ ‖ζ - ξ₀‖ + |M| := by
        rw [← hξ₀_norm]
        have heq : ζ = (ζ - ξ₀) + ξ₀ := by abel
        calc ‖ζ‖ = ‖(ζ - ξ₀) + ξ₀‖ := by rw [← heq]
          _ ≤ ‖ζ - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
      have hpow_le : ‖ζ‖ ^ (2 * α) ≤ 2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) + |M| ^ (2 * α)) :=
        (Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)).trans
          (add_rpow_le_two_rpow_mul_add (norm_nonneg _) (abs_nonneg M) (by positivity))
      have hc1 : (1 + M ^ 2) ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg M]) hα.le)
      have hc2 : |M| ^ (2 * α) * (1 + M ^ 2) ^ (-α) ≤ 1 := by
        have hsq : |M| ^ (2 * α) = (M ^ 2) ^ α := by
          have h1 : (M ^ 2) ^ α = (|M| ^ (2 : ℕ)) ^ α := by rw [sq_abs]
          rw [h1, ← Real.rpow_natCast |M| 2, ← Real.rpow_mul (abs_nonneg M), Nat.cast_ofNat]
        rw [hsq, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.rpow_le_rpow (sq_nonneg M) (by linarith) hα.le
      calc ‖ζ‖ ^ (2 * α) * ((1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2))
          ≤ (2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) + |M| ^ (2 * α))) *
              ((1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 2 ^ (2 * α) * (((1 + M ^ 2) ^ (-α)) *
              (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) +
              (|M| ^ (2 * α) * (1 + M ^ 2) ^ (-α)) *
                Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := by ring
        _ ≤ 2 ^ (2 * α) * (1 * (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) +
              1 * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg zero_le_two _)
            exact add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
              (mul_le_mul_of_nonneg_right hc2 (Real.exp_pos _).le)
        _ = 2 ^ (2 * α) * (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2) +
              Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := by ring
    have hint_M : Integrable (fun ζ : Rd d =>
        ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2) volume := by
      have hmeas : AEStronglyMeasurable (fun ζ : Rd d =>
          ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2) volume := by
        have hfn : (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2) =
            fun ζ => ‖ζ‖ ^ (2 * α) *
              ((1 + M ^ 2) ^ (-α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := by
          ext ζ; rw [hnorm_sq ζ]
        rw [hfn]
        fun_prop
      refine hdom_shift.mono' hmeas (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt_le ζ
    refine ⟨hint_M, ?_⟩
    rw [Real.sq_sqrt hI_nn]
    calc ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (modulatedGaussianFunND hd α M) ζ‖ ^ 2
        ≤ ∫ ζ : Rd d, 2 ^ (2 * α) *
            (‖ζ - ξ₀‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2) +
              Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) :=
          integral_mono hint_M hdom_shift hpt_le
      _ = 2 ^ (2 * α) * ((∫ ζ : Rd d, ‖ζ - ξ₀‖ ^ (2 * α) *
              Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) +
            ∫ ζ : Rd d, Real.exp (-(2 * Real.pi) * ‖ζ - ξ₀‖ ^ 2)) := by
          rw [integral_const_mul, integral_add (hintα.comp_sub_right ξ₀) (hint0.comp_sub_right ξ₀)]
      _ = I_val := by
          dsimp only [I_val]
          rw [integral_sub_right_eq_self
              (fun u : Rd d => ‖u‖ ^ (2 * α) * Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2)) ξ₀,
            integral_sub_right_eq_self (fun u : Rd d => Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2)) ξ₀]
  let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
  let c₁ : ℝ := 2 ^ (-(d : ℝ) / 4 - α / 2)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  have hc₂_pos : 0 < Real.pi / 4 := by positivity
  have hC₂_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  refine ⟨Real.sqrt I_val, Real.sqrt_nonneg _, hsob, fun {δ} hδ0 hδ_le => ?_⟩
  let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k ^ 2 / δ))
  have hlog_ge : (Real.pi / 4) * M₀ ^ 2 ≤ Real.log (k ^ 2 / δ) := by
    have h1 : Real.exp ((Real.pi / 4) * M₀ ^ 2) ≤ k ^ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos ((Real.pi / 4) * M₀ ^ 2)).le
      have hexp : Real.exp (-(Real.pi / 4) * M₀ ^ 2) * Real.exp ((Real.pi / 4) * M₀ ^ 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith [show k ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) *
          Real.exp ((Real.pi / 4) * M₀ ^ 2) = k ^ 2 by rw [mul_assoc, hexp, mul_one]]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log (k ^ 2 / δ) :=
    lt_of_lt_of_le (mul_pos hc₂_pos (by nlinarith)) hlog_ge
  have hM_sq : M_δ ^ 2 = (4 / Real.pi) * Real.log (k ^ 2 / δ) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog_pos.le)
  have hM_ge : M₀ ≤ M_δ := by
    have hsq : M₀ ^ 2 ≤ M_δ ^ 2 := by
      rw [hM_sq]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : Real.pi * M₀ ^ 2 ≤ 4 * Real.log (k ^ 2 / δ) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
      linarith
    nlinarith [Real.sqrt_nonneg ((4 / Real.pi) * Real.log (k ^ 2 / δ)), hM₀_ge1]
  have hM1 : 1 ≤ M_δ := le_trans hM₀_ge1 hM_ge
  have hM_pos : 0 < M_δ := by linarith
  have hMk : 2 * |k| / Real.pi ≤ M_δ := by linarith [le_trans (le_max_left _ _) hM_ge]
  have hfar : ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarFieldND k (modulatedGaussianFunND hd α M_δ) ω θ‖ ≤ δ := by
    intro ω θ hω hθ
    let ζ : Rd d := (k / (2 * Real.pi)) • (ω - θ)
    let ξ₀ : Rd d := M_δ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hζ_le : ‖ζ‖ ≤ |k| / Real.pi := by
      dsimp only [ζ]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hdiff : ‖ω - θ‖ ≤ 2 := by
        calc ‖ω - θ‖ ≤ ‖ω‖ + ‖θ‖ := norm_sub_le ω θ
          _ = 2 := by rw [hω, hθ]; norm_num
      calc |k| / (2 * Real.pi) * ‖ω - θ‖ ≤ |k| / (2 * Real.pi) * 2 :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = |k| / Real.pi := by field_simp [Real.pi_pos.ne']
    have hξ₀_norm : ‖ξ₀‖ = M_δ := by
      dsimp only [ξ₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
    have hdist_ge : M_δ / 2 ≤ ‖ξ₀ - ζ‖ := by
      have hrev : ‖ξ₀‖ - ‖ζ‖ ≤ ‖ξ₀ - ζ‖ := norm_sub_norm_le ξ₀ ζ
      have h2k : 2 * (|k| / Real.pi) = 2 * |k| / Real.pi := by ring
      linarith
    have hc1 : (1 + M_δ ^ 2) ^ (-(α / 2)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith) (by positivity))
    unfold bornFarFieldND
    change ‖((k ^ 2 : ℝ) : ℂ) * 𝓕 (modulatedGaussianFunND hd α M_δ) ζ‖ ≤ δ
    rw [fourier_modulatedGaussianFunND hd α M_δ ζ, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M_δ ^ 2) _),
      Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (‖ξ₀ - ζ‖ : ℂ) ^ 2).re = -Real.pi * ‖ξ₀ - ζ‖ ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]
    have hexp_le : Real.exp (-Real.pi * ‖ξ₀ - ζ‖ ^ 2) ≤ Real.exp (-(Real.pi / 4) * M_δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq_ge : (M_δ / 2) ^ 2 ≤ ‖ξ₀ - ζ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdist_ge 2
      nlinarith [Real.pi_pos]
    calc k ^ 2 * ((1 + M_δ ^ 2) ^ (-(α / 2)) * Real.exp (-Real.pi * ‖ξ₀ - ζ‖ ^ 2))
        ≤ k ^ 2 * (1 * Real.exp (-(Real.pi / 4) * M_δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc1 hexp_le (Real.exp_pos _).le zero_le_one)
            (sq_nonneg k)
      _ = k ^ 2 * Real.exp (-Real.log (k ^ 2 / δ)) := by
          rw [one_mul]; congr 2; rw [hM_sq]; field_simp [Real.pi_pos.ne']
      _ = k ^ 2 * (k ^ 2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC₂_pos hδ0)]
      _ = δ := by field_simp [hC₂_pos.ne', hδ0.ne']
  refine ⟨hM_ge, hfar, fun ℛ => ?_⟩
  have hsep : c₁ * M_δ ^ (-α) ≤ ‖modulatedGaussianL2ND hd α M_δ‖ := by
    rw [norm_modulatedGaussianL2ND]
    have hle : 1 + M_δ ^ 2 ≤ 2 * M_δ ^ 2 := by nlinarith
    have h1 : (2 * M_δ ^ 2) ^ (-(α / 2)) ≤ (1 + M_δ ^ 2) ^ (-(α / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hle (by positivity))
    have h2 : (2 * M_δ ^ 2) ^ (-(α / 2)) = 2 ^ (-(α / 2)) * M_δ ^ (-α) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg M_δ), ← Real.rpow_natCast M_δ 2,
        ← Real.rpow_mul hM_pos.le]
      congr 2; push_cast; ring
    have hc1_eq : c₁ = 2 ^ (-(d : ℝ) / 4) * 2 ^ (-(α / 2)) := by
      dsimp only [c₁]
      rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
    calc c₁ * M_δ ^ (-α) = 2 ^ (-(d : ℝ) / 4) * (2 ^ (-(α / 2)) * M_δ ^ (-α)) := by
          rw [hc1_eq]; ring
      _ ≤ 2 ^ (-(d : ℝ) / 4) * (1 + M_δ ^ 2) ^ (-(α / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
  have hpow : M_δ ^ (-α) = (Real.pi / 4) ^ (α / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2)) := by
    dsimp only [M_δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (by positivity) hlog_pos.le)]
    have hexp : (1 / 2 : ℝ) * (-α) = -(α / 2) := by ring
    have h4pi : (4 / Real.pi) = (Real.pi / 4)⁻¹ := by field_simp [Real.pi_pos.ne']
    rw [hexp, h4pi, Real.mul_rpow (inv_nonneg.mpr hc₂_pos.le) hlog_pos.le,
      Real.inv_rpow hc₂_pos.le, Real.rpow_neg hc₂_pos.le, inv_inv]
  have htri : ‖modulatedGaussianL2ND hd α M_δ‖ ≤
      ‖ℛ (bornFarFieldND k 0) - 0‖ +
        ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ‖ := by
    have heq : modulatedGaussianL2ND hd α M_δ =
        (ℛ (bornFarFieldND k 0) - 0) -
          (ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ) := by abel
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  have hm0 := le_max_left ‖ℛ (bornFarFieldND k 0) - 0‖
    ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ‖
  have hm1 := le_max_right ‖ℛ (bornFarFieldND k 0) - 0‖
    ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ‖
  calc (c₁ * (Real.pi / 4) ^ (α / 2) / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2))
      = (1 / 2 : ℝ) * (c₁ * M_δ ^ (-α)) := by rw [hpow]; ring
    _ ≤ (1 / 2 : ℝ) * ‖modulatedGaussianL2ND hd α M_δ‖ :=
        mul_le_mul_of_nonneg_left hsep (by norm_num)
    _ ≤ max ‖ℛ (bornFarFieldND k 0) - 0‖
          ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND hd α M_δ‖ := by linarith

end ModulatedContrastFamilies

/-! ### Section 4: Alessandrini–Mandache Minimax Optimality Capstone (`∀ d ≥ 3`) -/

section MinimaxOptimalityCapstone

/-- **ALESSANDRINI–MANDACHE MINIMAX OPTIMALITY CAPSTONE (`∀ d ≥ 3`):**
For EVERY spatial dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY scatterer radius
`R > 0`, EVERY exterior box size `L > 2 R` (gap `g = L / 2 - R > 0`), EVERY Sobolev regularity
`α > 0`, and EVERY contrast bound `M ≥ 0` (**zero Born smallness!**), proves simultaneously:
1. **Achievability (Upper Bound — Closed-Form CGO):** Our closed-form Faddeev–Hähner CGO
   reconstruction recovers EVERY `η ∈ L^∞(B_R) ∩ H^α(ℝᵈ)` from noisy continued `S^{d-1}` far-field
   data at the Alessandrini logarithmic rate `O((log(1/δ))^{-(2α/(2α+d))})` in `L²(ℝᵈ)`!
2. **Impossibility of Polynomial Hölder Stability on `C_c^∞(B_R)`:** NO reconstruction algorithm
   whatsoever can achieve ANY Hölder rate `O(δ^γ)` (`∀ γ > 0`) on `C_c^∞(B_R)` from physical
   `S^{d-1} × S^{d-1}` Born far-field data!
3. **Mandache `Ω((log(C₂/δ))^{-α})` Minimax Lower Bound (Exterior Evanescent Boundary Probes):**
   NO reconstruction algorithm whatsoever can beat `(c₁ g^α / 2) (log(C₂ / δ))^{-α}` on
   `C_c^∞(B_R)` from exterior evanescent Helmholtz boundary probes at gap `g = L/2 - R > 0`!
4. **Mandache `Ω((log(k²/δ))^{-α/2})` Minimax Lower Bound (Physical `S^{d-1}` Far-Field):**
   NO reconstruction algorithm whatsoever can beat `(c₁ (π/4)^{α/2} / 2) (log(k² / δ))^{-α/2}`
   on `H^α(ℝᵈ)` modulated Gaussian packets from physical `S^{d-1} × S^{d-1}` far-field data! -/
theorem alessandrini_mandache_minimax_optimality_capstone_ND {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {k R L M α c : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α) (hc : 0 < c) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) R
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    -- (1) Achievability: closed-form CGO Alessandrini O((log(1/δ))^{-(2α/(2α+d))}) upper bound
    (∀ {S_H : ℝ}, 0 ≤ S_H → ∀ {η : LInfRd d X}, ‖η‖ ≤ M →
      ∀ {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ alessandriniThreshold L k M c R),
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
      ∀ {A_tilde : Rd d → ℂ}, AEStronglyMeasurable A_tilde volume →
      (∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
        have hs_pos : 0 < alessandriniSchedule c R δ :=
          alessandriniSchedule_pos_of_le (k := k) (by linarith : 0 < L) hM hc hR hδ0 hδle
        ‖A_tilde ((2 * Real.pi) • ζ) -
            scatteringAmpComplexND k η
              (cgoWavefieldTruncL2ND hd (alessandriniTruncOrder δ) hX hR Subset.rfl
                ((2 * Real.pi) • ζ) k η hs_pos hRL)
              (sphereComplexMapND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
                (cgoPhiND ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ))
                (cgoTheta k (alessandriniSchedule c R δ)))‖ ≤
          δ * Real.exp (c * R * alessandriniSchedule c R δ)) →
      let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
      let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * A_tilde ((2 * Real.pi) • ζ)
      let η_L2 : Lp ℂ 2 (volume : Measure (Rd d)) :=
        (memLp_two_contrastExtND hX hR Subset.rfl η).toLp (contrastExtND X η)
      ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
          (volume : Measure (Rd d)),
        ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
          (Real.sqrt (unitBallVol d) *
            (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
            (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ))))) ∧
    -- (2) Total impossibility of ANY Hölder rate O(δ^γ) on C_c^∞(B_R) physical far-field data
    (∀ (ℛ : (Rd d → Rd d → ℂ) → Lp ℂ 2 (volume : Measure (Rd d))) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M' : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M' →
        ∀ δ : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k (contrastExtND X
              (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M')) ω θ‖ ≤ δ) →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M'‖ ≤ C * δ ^ γ)) ∧
    -- (3) Exact Mandache Ω((log(C₂/δ))^{-α}) minimax lower bound on C_c^∞(B_R) evanescent probes
    (let g : ℝ := L / 2 - R;
      let C₂ : ℝ := k ^ 2 * (unitBallVol d * R ^ d);
      let c₁ : ℝ := 2 ^ (-(α / 2)) * Real.sqrt (unitBallVol d * (R / 2) ^ d);
      let M₀ : ℝ := max (2 * |k|) 1;
      ∀ {δ : ℝ}, 0 < δ → δ ≤ C₂ * Real.exp (-g * M₀) →
        let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ);
        ‖evanescentBoundaryProbeND (by omega : 2 ≤ d) b k M_δ L
          (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M_δ)‖ ≤ δ ∧
        ∀ ℛ : ℂ → Lp ℂ 2 (volume : Measure (Rd d)),
          (c₁ * g ^ α / 2) * (Real.log (C₂ / δ)) ^ (-α) ≤
            max ‖ℛ 0 - 0‖ ‖ℛ 0 - modulatedBumpL2ND (by omega : 1 ≤ d) hR α M_δ‖) ∧
    -- (4) Exact Mandache Ω((log(k²/δ))^{-α/2}) minimax lower bound on H^α(ℝᵈ) Gaussian far-field
    (let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1;
      let c₁ : ℝ := 2 ^ (-(d : ℝ) / 4 - α / 2);
      ∀ {δ : ℝ}, 0 < δ → δ ≤ k ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) →
        let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k ^ 2 / δ));
        (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖bornFarFieldND k (modulatedGaussianFunND (by omega : 1 ≤ d) α M_δ) ω θ‖ ≤ δ) ∧
        ∀ ℛ : (Rd d → Rd d → ℂ) → Lp ℂ 2 (volume : Measure (Rd d)),
          (c₁ * (Real.pi / 4) ^ (α / 2) / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2)) ≤
            max ‖ℛ (bornFarFieldND k 0) - 0‖
                ‖ℛ (bornFarFieldND k 0) - modulatedGaussianL2ND (by omega : 1 ≤ d) α M_δ‖) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨-, -, -, -, hno_hold⟩ := no_holder_stability_for_compact_farField_ND hd1 k hR hα
  obtain ⟨-, -, -, hev⟩ := evanescent_boundary_probe_mandache_lower_bound_ND hd2 b hk hR hRL hα
  obtain ⟨-, -, -, hgauss⟩ := gaussian_farField_mandache_log_minimax_lower_bound_ND hd1 hk hα
  refine ⟨fun {S_H} hSH {η} hη {δ} hδ0 hδle hsob_int hsob_le {A_tilde} hA_meas hnoise =>
      farField_noisy_continuation_to_alessandrini_L2_ND hd isClosed_closedBall.measurableSet hR
        Subset.rfl hk hM hα hSH hη hRL hc hδ0 hδle hsob_int hsob_le hA_meas hnoise,
    hno_hold,
    fun {δ} hδ0 hδle => (hev hδ0 hδle).2,
    fun {δ} hδ0 hδle => (hgauss hδ0 hδle).2⟩

end MinimaxOptimalityCapstone

end MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
