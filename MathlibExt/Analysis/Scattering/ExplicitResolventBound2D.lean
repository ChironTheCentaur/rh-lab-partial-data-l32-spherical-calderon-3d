/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D
public import MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D
public import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D
public import MathlibExt.Analysis.Scattering.PassiveNonResonance2D
public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D

/-!
# An explicit resolvent bound `Λ(k, R, M)` for passive 2D media

Rung E3 of the explicit 2D resolvent bound (R7 of the AB4 2D noisy plane-wave stability line; the
2D analogue of `ExplicitResolventBound3D`). `PassiveNonResonance2D` shows that `1 - V_k(η)` is
invertible on `L²(X)` for passive bounded `η`, with no bound on the inverse, so the 2D noisy
stability theorems (`NoisyPlaneWaveStabilityAssembly2D`, `NoisyPlaneWaveLogRate2D`) carry a
resolvent bound `Λ` as a hypothesis. Here the three qualitative steps of uniqueness are run
quantitatively on `L²(X)` and give

  `c(k, R, M) ‖u‖₂ ≤ ‖u - V_k(η) u‖₂`  for EVERY `u ∈ L²(X)`,

for every passive `η` with `|η| ≤ M` on `X ⊆ closedBall 0 R`, hence
`‖(1 - V_k(η))⁻¹‖ ≤ Λ(k, R, M) = c(k, R, M)⁻¹`.

## Route (for `‖u‖₂ = 1`, `t = ‖g‖₂ < 1`, `g = u - V_k(η) u`)

1. **Energy (E1, `QuantitativeFarFieldEnergy2D`).** `|A(ω)|⁴ ≤ γ t` on `S¹` (`energyConst2D`),
   so the Fourier data of the source `s = k² η u` are `≤ ε = √(8πk) (γ t)^{1/4}`.
2. **Far → near (R2, `HelmholtzSpectralFactorFarField2D`, `HelmholtzVolumeGradientBound2D`).**
   On `|x| ≥ R + 1/4`, with the spectral cut `K` and strip width `τ = 2 log(1 + 4πK/k)`,
   `|W|, |DW| ≤ ε^{1/2} P^{1/2} G + e^{-πK/8} S̄ G'`, `W = Φ_k * s`, `‖s‖₁ ≤ S̄ = k² M √(π R²)`.
3. **Unique continuation with a source (E2, `ResolventSourceEstimate2D`).**
   `‖V_k(η) u‖ ≤ K_H (4 (R + 1/2) C_c + 2 k² M t)`, `C_c` the shell size of the commutator.
4. **Explicit constants.** `K` is chosen with `4 K_H (R + 1/2) A₂ S̄ e^{-πK/8} ≤ 1/2`
   (`cutK2D`); then `1 ≤ t + ‖V_k(η) u‖` gives `1/2 ≤ C₀ t^{1/8}`, i.e. `t ≥ (2 C₀)^{-8}`.

## Main results

* `lowerConst2D`, `explicitResolventBound2D`: the explicit `c(k, R, M) > 0` and `Λ = c⁻¹`.
* `lowerConst2D_le_norm_sub_of_passive`: `c ‖u‖ ≤ ‖u - V_k(η) u‖` for passive `|η| ≤ M`.
* `norm_lsResolvent2D_le_explicit`: `‖(1 - V_k(η))⁻¹‖ ≤ explicitResolventBound2D k hR M`.
* **`integral_norm_sq_sub_le_log_rate_explicit`**: rung AB4-R6
  (`NoisyPlaneWaveLogRate2D.integral_norm_sq_sub_le_log_rate`) with the resolvent hypotheses
  discharged: `∫ |η₁ - η₂|² ≤ C (log 1/δ)^{-1/22}` for the class of Lipschitz passive contrasts
  with `|ηⱼ| ≤ M`, `Lip ηⱼ ≤ L`, no `Λ` assumed.

## Constants

`Λ` is a closed-form expression in `k`, `R`, `M` and six fixed numbers: the four angular-spectrum
integrals `valueIntegral2D k d`, `gradientIntegral2D k d` (`d = 1/4, 1/8`) and the two cutoff norms
`shellM₁2D`, `shellM₂2D` of the shell bump of rung R3 (on `R + 1/4 ≤ |x| ≤ R + 1/2`). No compactness
or contradiction argument over a family of contrasts is used. The bound is not sharp: it is
doubly exponential in `k R` (through `e^{2kR e^{2L}}`). In the rate theorem the threshold `δ₀`
and the constant `C` of R6 are those of R6 at this `Λ`; the Bukhgeim constants `(T, D, K)` of
rung R5 stay existential.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal Laplacian
open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.HahnerSourceEstimateND
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D
open MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

namespace MathlibExt.Analysis.Scattering.ExplicitResolventBound2D

/-! ### Section 1: the explicit constants -/

section Constants

variable (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ)

/-- Bound for `∫ |k² η u|` when `|η| ≤ M`, `‖u‖₂ ≤ 1`, `X ⊆ closedBall 0 R`: `k² M √(π R²)`. -/
def massBar2D (R : ℝ) : ℝ := k ^ 2 * M * Real.sqrt (Real.pi * R ^ 2)

/-- The energy constant `γ`: `|A|⁴ ≤ γ t` for `t = ‖g‖₂ ≤ 1`, `‖u‖₂ = 1`. -/
def energyConst2D (R : ℝ) : ℝ :=
  (32 * (k * M) / Real.pi) ^ 2 +
    128 * farFieldLip2D k R (massBar2D k M R) ^ 2 * (k * M) / Real.pi

/-- Hähner's constant on the disc `closedBall 0 (R + 1/2)` for the potential `k² (1 + M)`. -/
def hahnerConst2D (R : ℝ) : ℝ := hahnerSourceConst (k ^ 2 * (1 + M)) (R + 1 / 2)

/-- The coefficient of the main (data) term of the shell commutator size. -/
def mainCoef2D : ℝ :=
  4 * shellM₁2D hR * gradientIntegral2D k (1 / 4) + valueIntegral2D k (1 / 4) * shellM₂2D hR

/-- The coefficient of the tail term of the shell commutator size. -/
def tailCoef2D : ℝ :=
  4 * shellM₁2D hR * gradientIntegral2D k (1 / 4 / 2) + valueIntegral2D k (1 / 4 / 2) * shellM₂2D hR

/-- The size of the tail contribution before the factor `e^{-πK/8}`. -/
def tailZ2D : ℝ := hahnerConst2D k M R * (4 * (R + 1 / 2)) * tailCoef2D k hR * massBar2D k M R

/-- The spectral cut `K`: `K ≥ k/π` and `e^{-πK/8} ≤ 1/(2 Z + 1)`. -/
def cutK2D : ℝ := max (k / Real.pi) (8 / Real.pi * Real.log (2 * tailZ2D k hR M + 1))

/-- `L = log(1 + 4πK/k)`. -/
def cutL2D : ℝ := Real.log (1 + 4 * Real.pi * cutK2D k hR M / k)

/-- The a priori factor `P = S̄ e^{2kR e^{τ}}` at `τ = 2L`. -/
def cutP2D : ℝ := massBar2D k M R * Real.exp (2 * k * R * Real.exp (2 * cutL2D k hR M))

/-- The coefficient of `t^{1/8}` from the data term. -/
def mainE₀2D : ℝ :=
  4 * hahnerConst2D k M R * (R + 1 / 2) * mainCoef2D k hR * cutP2D k hR M ^ (1 / 2 : ℝ) *
    (Real.sqrt (8 * Real.pi * k) ^ (1 / 2 : ℝ) * energyConst2D k M R ^ (1 / 8 : ℝ))

/-- `C₀ = 1 + 2 K_H k² M + E₀`. -/
def totalC₀2D : ℝ := 1 + 2 * hahnerConst2D k M R * k ^ 2 * M + mainE₀2D k hR M

/-- **The explicit lower constant** `c(k, R, M) = min(1, (2 C₀)^{-8})`. -/
def lowerConst2D : ℝ := min 1 ((2 * totalC₀2D k hR M)⁻¹ ^ 8)

/-- **The explicit 2D resolvent bound** `Λ(k, R, M) = c(k, R, M)⁻¹`. -/
def explicitResolventBound2D : ℝ := (lowerConst2D k hR M)⁻¹

variable {k M}

theorem massBar2D_nonneg (hk : 0 < k) (hM : 0 ≤ M) (R : ℝ) : 0 ≤ massBar2D k M R := by
  unfold massBar2D; positivity

theorem hahnerConst2D_pos (R : ℝ) : 0 < hahnerConst2D k M R := hahnerSourceConst_pos _ _

theorem farFieldLip2D_nonneg (hk : 0 < k) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) :
    0 ≤ farFieldLip2D k R S := by
  unfold farFieldLip2D; positivity

theorem energyConst2D_nonneg (hk : 0 < k) (hM : 0 ≤ M) (R : ℝ) :
    0 ≤ energyConst2D k M R := by
  have := Real.pi_pos
  unfold energyConst2D; positivity

theorem helmholtzBound2D_nonneg' (k d ξ : ℝ) : 0 ≤ helmholtzBound2D k d ξ := by
  unfold helmholtzBound2D; positivity

theorem valueIntegral2D_nonneg' (d : ℝ) : 0 ≤ valueIntegral2D k d :=
  integral_nonneg fun _ => helmholtzBound2D_nonneg' _ _ _

theorem mainCoef2D_nonneg (hk : 0 < k) : 0 ≤ mainCoef2D k hR := by
  have h1 := shellM₁2D_nonneg hR
  have h2 := shellM₂2D_nonneg hR
  have h3 := gradientIntegral2D_nonneg hk.le (1 / 4 : ℝ)
  have h4 := valueIntegral2D_nonneg' (k := k) (1 / 4 : ℝ)
  unfold mainCoef2D; positivity

theorem tailCoef2D_nonneg (hk : 0 < k) : 0 ≤ tailCoef2D k hR := by
  have h1 := shellM₁2D_nonneg hR
  have h2 := shellM₂2D_nonneg hR
  have h3 := gradientIntegral2D_nonneg hk.le (1 / 4 / 2 : ℝ)
  have h4 := valueIntegral2D_nonneg' (k := k) (1 / 4 / 2 : ℝ)
  unfold tailCoef2D; positivity

theorem tailZ2D_nonneg (hk : 0 < k) (hM : 0 ≤ M) : 0 ≤ tailZ2D k hR M := by
  have := hahnerConst2D_pos (k := k) (M := M) R
  have := tailCoef2D_nonneg hR hk
  have := massBar2D_nonneg hk hM R
  unfold tailZ2D; positivity

theorem cutK2D_ge : k / Real.pi ≤ cutK2D k hR M := le_max_left _ _

theorem cutL2D_pos (hk : 0 < k) : 0 < cutL2D k hR M := by
  unfold cutL2D
  refine Real.log_pos ?_
  have hK : 0 < cutK2D k hR M := lt_of_lt_of_le (by positivity) (cutK2D_ge hR)
  have : 0 < 4 * Real.pi * cutK2D k hR M / k := by positivity
  linarith

theorem cutP2D_nonneg (hk : 0 < k) (hM : 0 ≤ M) : 0 ≤ cutP2D k hR M := by
  have := massBar2D_nonneg hk hM R
  unfold cutP2D; positivity

/-- The tail is at most `1/2`: `4 K_H (R + 1/2) A₂ S̄ e^{-π (1/4) K / 2} ≤ 1/2`. -/
theorem tail_le_half (hk : 0 < k) (hM : 0 ≤ M) :
    tailZ2D k hR M * Real.exp (-(Real.pi * (1 / 4) * cutK2D k hR M / 2)) ≤ 1 / 2 := by
  have hZ := tailZ2D_nonneg hR hk hM
  have hπ := Real.pi_pos
  have hK : 8 / Real.pi * Real.log (2 * tailZ2D k hR M + 1) ≤ cutK2D k hR M := le_max_right _ _
  have hexp : Real.exp (-(Real.pi * (1 / 4) * cutK2D k hR M / 2)) ≤
      (2 * tailZ2D k hR M + 1)⁻¹ := by
    have h1 : Real.log (2 * tailZ2D k hR M + 1) ≤ Real.pi * (1 / 4) * cutK2D k hR M / 2 := by
      have := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ Real.pi / 8)
      have e : Real.pi / 8 * (8 / Real.pi * Real.log (2 * tailZ2D k hR M + 1)) =
          Real.log (2 * tailZ2D k hR M + 1) := by field_simp
      rw [e] at this
      linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * tailZ2D k hR M + 1), ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  calc tailZ2D k hR M * Real.exp (-(Real.pi * (1 / 4) * cutK2D k hR M / 2))
      ≤ tailZ2D k hR M * (2 * tailZ2D k hR M + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp hZ
    _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

theorem totalC₀2D_pos (hk : 0 < k) (hM : 0 ≤ M) : 0 < totalC₀2D k hR M := by
  have := hahnerConst2D_pos (k := k) (M := M) R
  have := mainCoef2D_nonneg hR hk
  have := cutP2D_nonneg hR hk hM
  have := energyConst2D_nonneg hk hM R
  have h : 0 ≤ mainE₀2D k hR M := by unfold mainE₀2D; positivity
  unfold totalC₀2D; positivity

theorem lowerConst2D_pos (hk : 0 < k) (hM : 0 ≤ M) : 0 < lowerConst2D k hR M := by
  have := totalC₀2D_pos hR hk hM
  unfold lowerConst2D; exact lt_min one_pos (by positivity)

theorem lowerConst2D_le_one : lowerConst2D k hR M ≤ 1 := min_le_left _ _

theorem explicitResolventBound2D_pos (hk : 0 < k) (hM : 0 ≤ M) :
    0 < explicitResolventBound2D k hR M :=
  inv_pos.2 (lowerConst2D_pos hR hk hM)

end Constants

/-! ### Section 2: pure real steps -/

section Real

/-- The energy step: from the two alternatives of E1 to `m⁴ ≤ γ t` (`0 ≤ t ≤ 1`). -/
theorem pow_four_le_of_or {m a b t Lip : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 ≤ a)
    (hLip : 0 ≤ Lip) (hLb : Lip ≤ b)
    (h : m ^ 2 ≤ 32 * (a * t) / Real.pi ∨ m ^ 4 ≤ 128 * Lip ^ 2 * (a * t) / Real.pi) :
    m ^ 4 ≤ ((32 * a / Real.pi) ^ 2 + 128 * b ^ 2 * a / Real.pi) * t := by
  have hπ := Real.pi_pos
  have hb2 : 0 ≤ 128 * b ^ 2 * a / Real.pi * t := by positivity
  have ha2 : 0 ≤ (32 * a / Real.pi) ^ 2 * t := by positivity
  rcases h with h | h
  · have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have h1 : m ^ 4 ≤ (32 * (a * t) / Real.pi) ^ 2 := by
      have := pow_le_pow_left₀ hm2 h 2
      calc m ^ 4 = (m ^ 2) ^ 2 := by ring
        _ ≤ _ := this
    have h2 : (32 * (a * t) / Real.pi) ^ 2 = (32 * a / Real.pi) ^ 2 * t ^ 2 := by ring
    have h3 : (32 * a / Real.pi) ^ 2 * t ^ 2 ≤ (32 * a / Real.pi) ^ 2 * t := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    nlinarith
  · have hL2 : Lip ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hLip hLb 2
    have h1 : 128 * Lip ^ 2 * (a * t) / Real.pi ≤ 128 * b ^ 2 * a / Real.pi * t := by
      rw [div_le_iff₀ hπ]
      have : 128 * b ^ 2 * a / Real.pi * t * Real.pi = 128 * b ^ 2 * (a * t) := by
        field_simp
      rw [this]
      have := mul_nonneg ha ht0
      nlinarith
    nlinarith

/-- The final real step: from `1 ≤ t + V`, `V ≤ K_H (4 r C_c + 2 k² M t)`,
`C_c ≤ a t^{1/8} + b` with `4 K_H r b ≤ 1/2`, and `0 ≤ t < 1`, get `(2 C₀)^{-8} ≤ t`. -/
theorem le_of_main_ineq {t V KH r Cc a b kM : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hKH : 0 ≤ KH)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hkM : 0 ≤ kM)
    (h1 : 1 ≤ t + V) (hV : V ≤ KH * (4 * r * Cc + 2 * kM * t))
    (hCc : Cc ≤ a * t ^ (1 / 8 : ℝ) + b) (hb : 4 * KH * r * b ≤ 1 / 2) :
    (2 * (1 + 2 * KH * kM + 4 * KH * r * a))⁻¹ ^ 8 ≤ t := by
  set C₀ := 1 + 2 * KH * kM + 4 * KH * r * a with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  set w := t ^ (1 / 8 : ℝ) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg ht0 _
  have htw : t ≤ w := by
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [hw, ← h0, Real.zero_rpow (by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_ge hpos ht1.le (by norm_num : (1 / 8 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
  have hmain : 1 / 2 ≤ C₀ * w := by
    have e1 : KH * (4 * r * Cc) ≤ KH * (4 * r * (a * w + b)) := by
      gcongr
    have e2 : 4 * KH * r * a * t ≤ 4 * KH * r * a * w := by
      have : 0 ≤ 4 * KH * r * a := by positivity
      exact mul_le_mul_of_nonneg_left htw this
    have e3 : (1 + 2 * KH * kM) * t ≤ (1 + 2 * KH * kM) * w :=
      mul_le_mul_of_nonneg_left htw (by positivity)
    nlinarith
  have hw8 : w ^ 8 = t := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hinv : (2 * C₀)⁻¹ ≤ w := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  calc (2 * C₀)⁻¹ ^ 8 ≤ w ^ 8 := pow_le_pow_left₀ (by positivity) hinv 8
    _ = t := hw8

/-- `V² ≤ K² · 2 (C² π r² + b²)` with `V, K, C, r, b ≥ 0` gives `V ≤ K (4 r C + 2 b)`. -/
theorem le_of_sq_le_two {V K C r b : ℝ} (hV : 0 ≤ V) (hK : 0 ≤ K) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (h : V ^ 2 ≤ K ^ 2 * (2 * (C ^ 2 * (Real.pi * r ^ 2) + b ^ 2))) :
    V ≤ K * (4 * r * C + 2 * b) := by
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have h2 : K ^ 2 * (2 * (C ^ 2 * (Real.pi * r ^ 2) + b ^ 2)) ≤ (K * (4 * r * C + 2 * b)) ^ 2 := by
    have : C ^ 2 * (Real.pi * r ^ 2) ≤ C ^ 2 * (4 * r ^ 2) := by gcongr
    have hcr : 0 ≤ r * C * b := by positivity
    have : 2 * (C ^ 2 * (Real.pi * r ^ 2) + b ^ 2) ≤ (4 * r * C + 2 * b) ^ 2 := by nlinarith
    calc K ^ 2 * (2 * (C ^ 2 * (Real.pi * r ^ 2) + b ^ 2)) ≤ K ^ 2 * (4 * r * C + 2 * b) ^ 2 :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (K * (4 * r * C + 2 * b)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hV (by positivity) two_ne_zero).1 (h.trans h2)

end Real

/-! ### Section 3: the source mass and the far-field data -/

section Data

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

include hXsub in
/-- `‖1‖²_{L²(X)} ≤ π R²`. -/
theorem norm_oneLp_sq_le (hR : 0 ≤ R) : ‖oneLp hXsub‖ ^ 2 ≤ Real.pi * R ^ 2 := by
  have := isFiniteMeasure_volX hXsub
  rw [norm_sq_eq_integral]
  have e : ∫ x, ‖(oneLp hXsub : R2 → ℂ) x‖ ^ 2 ∂volX X = ∫ _x, (1 : ℝ) ∂volX X := by
    refine integral_congr_ae ?_
    filter_upwards [oneLp_ae_eq hXsub] with x hx
    rw [hx]; simp
  rw [e, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
    ← volume_real_closedBall hR]
  exact measureReal_mono hXsub measure_closedBall_lt_top.ne

include hX hXsub in
/-- **Source mass:** `∫ |k² η u| ≤ k² M √(π R²) ‖u‖₂` for `|η| ≤ M`. -/
theorem integral_norm_lsSource2D_le (hR : 0 ≤ R) (η u : Lp ℂ 2 (volX X)) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M) :
    ∫ y, ‖lsSource2D (X := X) k η u y‖ ≤ k ^ 2 * M * Real.sqrt (Real.pi * R ^ 2) * ‖u‖ := by
  have hone : ‖oneLp hXsub‖ ≤ Real.sqrt (Real.pi * R ^ 2) :=
    Real.le_sqrt_of_sq_le (norm_oneLp_sq_le hXsub hR)
  have e : (fun y => ‖lsSource2D (X := X) k η u y‖) =
      X.indicator (fun y => ‖((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y‖) := by
    funext y
    by_cases hy : y ∈ X
    · simp [lsSource2D, Set.indicator_of_mem hy]
    · simp [lsSource2D, Set.indicator_of_notMem hy]
  rw [e, integral_indicator hX]
  have hint := integrable_norm_mul_norm (oneLp hXsub) u
  calc ∫ y in X, ‖((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y‖
      ≤ ∫ y in X, k ^ 2 * M * (‖(oneLp hXsub : R2 → ℂ) y‖ * ‖(u : R2 → ℂ) y‖) := by
        refine integral_mono_ae ?_ (hint.const_mul _) ?_
        · exact ((integrable_lsSource2D hX k η u).norm.integrableOn (s := X)).congr
            (by
              filter_upwards [ae_restrict_mem hX] with y hy
              simp [lsSource2D, Set.indicator_of_mem hy])
        · filter_upwards [hB, oneLp_ae_eq hXsub] with y hy h1
          rw [h1, norm_one, one_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have := mul_le_mul_of_nonneg_right hy (norm_nonneg ((u : R2 → ℂ) y))
          nlinarith [sq_nonneg k]
    _ = k ^ 2 * M * ∫ y in X, ‖(oneLp hXsub : R2 → ℂ) y‖ * ‖(u : R2 → ℂ) y‖ :=
        integral_const_mul _ _
    _ ≤ k ^ 2 * M * (‖oneLp hXsub‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le _ _) (by positivity)
    _ ≤ k ^ 2 * M * (Real.sqrt (Real.pi * R ^ 2) * ‖u‖) := by gcongr
    _ = k ^ 2 * M * Real.sqrt (Real.pi * R ^ 2) * ‖u‖ := by ring

include hk hX hXsub in
/-- **Energy step with constants (`‖u‖ = 1`, `t ≤ 1`):** `|A(ω)|⁴ ≤ γ t` for unit `ω`. -/
theorem norm_lsFarField2D_pow_four_le (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) (hu : ‖u‖ = 1)
    (ht : ‖u - lsOp2D hk hX hXsub η u‖ ≤ 1) {ω : R2} (hω : ‖ω‖ = 1) :
    ‖lsFarField2D k η u ω‖ ^ 4 ≤ energyConst2D k M R * ‖u - lsOp2D hk hX hXsub η u‖ := by
  have h := norm_lsFarField2D_le_of_passive hk hX hXsub hR η u hM hB hp hω
  rw [hu, mul_one] at h
  have hS := integral_norm_lsSource2D_le (k := k) hX hXsub hR.le η u hM hB
  rw [hu, mul_one] at hS
  have hS0 : 0 ≤ ∫ y, ‖lsSource2D (X := X) k η u y‖ := integral_nonneg fun _ => norm_nonneg _
  have hLip : farFieldLip2D k R (∫ y, ‖lsSource2D (X := X) k η u y‖) ≤
      farFieldLip2D k R (massBar2D k M R) := by
    unfold farFieldLip2D massBar2D
    gcongr
  have h' : ‖lsFarField2D k η u ω‖ ^ 2 ≤
        32 * (k * M * ‖u - lsOp2D hk hX hXsub η u‖) / Real.pi ∨
      ‖lsFarField2D k η u ω‖ ^ 4 ≤
        128 * farFieldLip2D k R (∫ y, ‖lsSource2D (X := X) k η u y‖) ^ 2 *
          (k * M * ‖u - lsOp2D hk hX hXsub η u‖) / Real.pi := by
    simpa only [mul_assoc] using h
  have := pow_four_le_of_or (norm_nonneg _) ht (by positivity : 0 ≤ k * M)
    (farFieldLip2D_nonneg hk hR.le hS0) hLip h'
  simpa only [energyConst2D] using this

include hk hX hXsub in
/-- **Far-field data of the source** (`‖u‖ = 1`, `t ≤ 1`):
`|∫ s(y) e^{-ik⟨y, ω⟩} dy| ≤ √(8πk) (γ t)^{1/4}` on `S¹`. -/
theorem norm_data_le (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) (hu : ‖u‖ = 1)
    (ht : ‖u - lsOp2D hk hX hXsub η u‖ ≤ 1) (ω : R2) (hω : ‖ω‖ = 1) :
    ‖∫ y : R2, lsSource2D (X := X) k η u y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤
      Real.sqrt (8 * Real.pi * k) *
        (energyConst2D k M R * ‖u - lsOp2D hk hX hXsub η u‖) ^ (1 / 4 : ℝ) := by
  rw [norm_fourierData_eq hk]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h4 := norm_lsFarField2D_pow_four_le hk hX hXsub hR η u hM hB hp hu ht hω
  have e : ‖lsFarField2D k η u ω‖ = (‖lsFarField2D k η u ω‖ ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)

end Data

/-! ### Section 4: the assembly -/

section Assembly

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

include hk hX hXsub in
/-- **Normalized lower bound (rung E3 core):** for passive `|η| ≤ M` and `‖u‖ = 1`,
`c(k, R, M) ≤ ‖u - V_k(η) u‖`. -/
theorem lowerConst2D_le_of_norm_eq_one (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) (hu : ‖u‖ = 1) :
    lowerConst2D k hR M ≤ ‖u - lsOp2D hk hX hXsub η u‖ := by
  set t := ‖u - lsOp2D hk hX hXsub η u‖ with ht_def
  rcases le_or_gt 1 t with ht1 | ht1
  · exact (lowerConst2D_le_one hR).trans ht1
  have ht0 : 0 ≤ t := norm_nonneg _
  set s := lsSource2D (X := X) k η u with hs_def
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  have hsupp : ∀ y : R2, R < ‖y‖ → s y = 0 := fun y hy => lsSource2D_eq_zero hXsub k η u hy
  set γ := energyConst2D k M R with hγ
  have hγ0 : 0 ≤ γ := energyConst2D_nonneg hk hM R
  set ε := Real.sqrt (8 * Real.pi * k) * (γ * t) ^ (1 / 4 : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε :=
    fun ω hω => norm_data_le hk hX hXsub hR η u hM hB hp hu ht1.le ω hω
  set K := cutK2D k hR M with hKdef
  set L := cutL2D k hR M with hLdef
  have hK : k / Real.pi ≤ K := cutK2D_ge hR
  have hL : 0 < L := cutL2D_pos hR hk
  have hτ : 0 < 2 * L := by positivity
  have hLτ : Real.log (1 + 4 * Real.pi * K / k) ≤ 2 * L := by
    change L ≤ 2 * L; linarith
  have hS := integral_norm_lsSource2D_le (k := k) hX hXsub hR.le η u hM hB
  rw [hu, mul_one] at hS
  set Sb := massBar2D k M R with hSb
  have hS0 : 0 ≤ ∫ y, ‖s y‖ := integral_nonneg fun _ => norm_nonneg _
  have hSb' : ∫ y, ‖s y‖ ≤ Sb := hS
  have he1 : 1 - Real.log (1 + 4 * Real.pi * K / k) / (2 * L) = 1 / 2 := by
    change 1 - L / (2 * L) = 1 / 2; field_simp; ring
  have he2 : Real.log (1 + 4 * Real.pi * K / k) / (2 * L) = 1 / 2 := by
    change L / (2 * L) = 1 / 2; field_simp
  set P := cutP2D k hR M with hPdef
  have hPeq : P = Sb * Real.exp (2 * k * R * Real.exp (2 * L)) := rfl
  have hmono : ((∫ y, ‖s y‖) * Real.exp (2 * k * R * Real.exp (2 * L))) ^ (1 / 2 : ℝ) ≤
      P ^ (1 / 2 : ℝ) := by
    rw [hPeq]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hSb' (Real.exp_pos _).le) (by norm_num)
  set E := Real.exp (-(Real.pi * (1 / 4) * K / 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- the shell bounds from R2
  set CV := ε ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * valueIntegral2D k (1 / 4) +
    E * Sb * valueIntegral2D k (1 / 4 / 2) with hCV
  set CD := ε ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * gradientIntegral2D k (1 / 4) +
    E * Sb * gradientIntegral2D k (1 / 4 / 2) with hCD
  have hv0 := valueIntegral2D_nonneg' (k := k) (1 / 4 : ℝ)
  have hv1 := valueIntegral2D_nonneg' (k := k) (1 / 4 / 2 : ℝ)
  have hg0 := gradientIntegral2D_nonneg hk.le (1 / 4 : ℝ)
  have hg1 := gradientIntegral2D_nonneg hk.le (1 / 4 / 2 : ℝ)
  have hSb0 : 0 ≤ Sb := massBar2D_nonneg hk hM R
  have hP0 : 0 ≤ P := cutP2D_nonneg hR hk hM
  have hCV0 : 0 ≤ CV := by positivity
  have hCD0 : 0 ≤ CD := by positivity
  have hWv : ∀ x : R2, R + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ R + 1 / 2 → ‖scatteredField2D k η u x‖ ≤ CV := by
    intro x hx _
    have h := norm_volumePotential2D_le_of_farField_of_norm hk hR hs1 hsupp hdata
      (by norm_num : (0 : ℝ) < 1 / 4) hx hK hτ hLτ
    rw [he1, he2] at h
    refine h.trans ?_
    have hεr : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε0 _
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hεr) hv0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSb' hE0) hv1)
  have hWD : ∀ x : R2, R + 1 / 4 ≤ ‖x‖ →
      DifferentiableAt ℝ (scatteredField2D k η u) x ∧
        ‖fderiv ℝ (scatteredField2D k η u) x‖ ≤ CD := by
    intro x hx
    have h := norm_fderiv_volumePotential2D_le_of_farField_of_norm hk hR hs1 hsupp hdata
      (by norm_num : (0 : ℝ) < 1 / 4) hx hK hτ hLτ
    rw [he1, he2] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have hεr : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε0 _
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hεr) hg0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSb' hE0) hg1)
  -- E2
  have hE2 := norm_lsOp2D_sq_le_of_shell hk hX hXsub hR η u hM hB hCD0 hCV0
    (fun x hx => (hWD x hx).1) (fun x hx _ => (hWD x hx).2) hWv
  set KH := hahnerConst2D k M R with hKH
  have hKH0 : 0 ≤ KH := (hahnerConst2D_pos R).le
  set Cc := 4 * shellM₁2D hR * CD + CV * shellM₂2D hR with hCc
  have hM₁ := shellM₁2D_nonneg hR
  have hM₂ := shellM₂2D_nonneg hR
  have hCc0 : 0 ≤ Cc := by positivity
  have hV := le_of_sq_le_two (norm_nonneg _) hKH0 hCc0 (by positivity : (0 : ℝ) ≤ R + 1 / 2)
    (by positivity : 0 ≤ k ^ 2 * M * t) (by
      have : (k ^ 2 * M * t) ^ 2 = k ^ 4 * M ^ 2 * t ^ 2 := by ring
      rw [this]; exact hE2)
  -- `ε^{1/2} = (√(8πk))^{1/2} γ^{1/8} t^{1/8}`
  have hεhalf : ε ^ (1 / 2 : ℝ) = Real.sqrt (8 * Real.pi * k) ^ (1 / 2 : ℝ) *
      (γ ^ (1 / 8 : ℝ) * t ^ (1 / 8 : ℝ)) := by
    rw [hε, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow hγ0 ht0]
    norm_num
  set a := mainCoef2D k hR * P ^ (1 / 2 : ℝ) *
    (Real.sqrt (8 * Real.pi * k) ^ (1 / 2 : ℝ) * γ ^ (1 / 8 : ℝ)) with ha
  set b := E * Sb * tailCoef2D k hR with hb
  have hCcab : Cc ≤ a * t ^ (1 / 8 : ℝ) + b := by
    have e : Cc = ε ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * mainCoef2D k hR + b := by
      rw [hCc, hCV, hCD, hb]; unfold mainCoef2D tailCoef2D; ring
    rw [e, hεhalf, ha]
    apply le_of_eq; ring
  have hbhalf : 4 * KH * (R + 1 / 2) * b ≤ 1 / 2 := by
    have h := tail_le_half hR hk hM
    have e : 4 * KH * (R + 1 / 2) * b = tailZ2D k hR M * E := by
      rw [hb, hKH]; unfold tailZ2D; ring
    rw [e]; exact h
  have h1 : 1 ≤ t + ‖lsOp2D hk hX hXsub η u‖ := by
    rw [← hu]
    calc ‖u‖ = ‖(u - lsOp2D hk hX hXsub η u) + lsOp2D hk hX hXsub η u‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have ha0 : 0 ≤ a := by
    have := mainCoef2D_nonneg hR hk
    positivity
  have hfin := le_of_main_ineq ht0 ht1 hKH0 (by positivity : (0 : ℝ) ≤ R + 1 / 2) ha0
    (by positivity : 0 ≤ k ^ 2 * M) h1 (by simpa only [mul_assoc] using hV) hCcab hbhalf
  have hC : 1 + 2 * KH * (k ^ 2 * M) + 4 * KH * (R + 1 / 2) * a = totalC₀2D k hR M := by
    rw [ha, hKH]; unfold totalC₀2D mainE₀2D; ring
  rw [hC] at hfin
  exact (min_le_right _ _).trans hfin

include hk hX hXsub in
/-- **Explicit lower bound (rung E3):** `c(k, R, M) ‖u‖₂ ≤ ‖u - V_k(η) u‖₂` for every
`u ∈ L²(X)`, every passive `η` with `|η| ≤ M` a.e. on `X ⊆ closedBall 0 R`. -/
theorem lowerConst2D_le_norm_sub_of_passive (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    lowerConst2D k hR M * ‖u‖ ≤ ‖u - lsOp2D hk hX hXsub η u‖ := by
  rcases eq_or_ne u 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
  have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
  set c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = ‖u‖⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
  have hu1 : ‖c • u‖ = 1 := by rw [norm_smul, hcn, inv_mul_cancel₀ hn.ne']
  have h := lowerConst2D_le_of_norm_eq_one hk hX hXsub hR η (c • u) hM hB hp hu1
  rw [map_smul, ← smul_sub, norm_smul, hcn] at h
  calc lowerConst2D k hR M * ‖u‖ ≤ (‖u‖⁻¹ * ‖u - lsOp2D hk hX hXsub η u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right h hn.le
    _ = ‖u - lsOp2D hk hX hXsub η u‖ := by field_simp

/-- The norm of the inverse from a lower bound. -/
theorem norm_inverse_le_of_lowerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (hT : IsUnit T) {c : ℝ} (hc : 0 < c) (hlow : ∀ f, c * ‖f‖ ≤ ‖T f‖) :
    ‖Ring.inverse T‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun g => ?_
  have hTg : T (Ring.inverse T g) = g := by
    have h := Ring.mul_inverse_cancel T hT
    exact congrArg (fun S : E →L[ℂ] E => S g) h
  have := hlow (Ring.inverse T g)
  rw [hTg] at this
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact this

include hk hX hXsub in
/-- **Explicit 2D resolvent bound:** `‖(1 - V_k(η))⁻¹‖_{L²(X) → L²(X)} ≤ Λ(k, R, M)` for every
passive `η` with `|η| ≤ M` a.e. on `X ⊆ closedBall 0 R`; `Λ` does not depend on `X`. -/
theorem norm_lsResolvent2D_le_explicit (hR : 0 < R) (η : Lp ℂ 2 (volX X)) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M)
    (hp : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ ≤ explicitResolventBound2D k hR M :=
  norm_inverse_le_of_lowerBound _
    (PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hR.le η hB hp)
    (lowerConst2D_pos hR hk hM) fun u => by
      rw [sub_apply, one_apply_eq_self]
      exact lowerConst2D_le_norm_sub_of_passive hk hX hXsub hR η u hM hB hp

end Assembly

/-! ### Section 5: the 2D noisy log rate without a resolvent hypothesis -/

section Rate

variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **Rung AB4-R6 with the explicit resolvent bound (AB4-R7).** For `k > 0`, `ρ > 0`, `L, M ≥ 0`
there are `C ≥ 0` and `0 < δ₀ < 1` such that for all Lipschitz contrasts `η₁, η₂` with compact
support in `D_ρ`, `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, passive (`Im ηⱼ ≥ 0`), and plane-wave far fields within
`δ ≤ δ₀` on `S¹ × S¹`: `∫ |η₁ - η₂|² ≤ C (log 1/δ)^{-1/22}`. No resolvent bound is assumed: it is
`explicitResolventBound2D k hρ M`. -/
theorem integral_norm_sq_sub_le_log_rate_explicit (hρ : 0 < ρ) (L M : ℝ≥0) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨C, δ₀, hC, hδ₀, hδ₁, hmain⟩ := integral_norm_sq_sub_le_log_rate hk hρ L M
    (explicitResolventBound2D_pos hρ hk M.2).le
  refine ⟨C, δ₀, hC, hδ₀, hδ₁, fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ => ?_⟩
  have hΛ : ∀ η : ℂ → ℂ, IsLipc ρ η → (∀ z, ‖η z‖ ≤ M) → (∀ z, 0 ≤ (η z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η))‖ ≤
        explicitResolventBound2D k hρ M := fun η h hM hp =>
    norm_lsResolvent2D_le_explicit hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ
      (contrastLp ρ η) M.2 (contrastLp_bdd_of_isBddc (isBddc_of_isLipc h) hM)
      (contrastLp_passive_of_isBddc (isBddc_of_isLipc h) hp)
  exact hmain η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ (hΛ η₁ h₁ hM₁ hp₁) (hΛ η₂ h₂ hM₂ hp₂)

end Rate

end MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
