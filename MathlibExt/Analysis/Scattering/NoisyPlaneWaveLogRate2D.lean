/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

/-!
# 2D noisy plane-wave stability: the explicit logarithmic rate (AB4 rung R6)

Rung R5 (`NoisyPlaneWaveStabilityAssembly2D`) bounds `k⁴‖η₁ - η₂‖²_{L²}` by
`8R²((2τ/π)(k² β(τ, δ) + D τ^{-12/11}))² + K/√τ` for every CGO parameter `τ ≥ T`, where the
pairing bound `β = unifPairingBound2D` is the R3 noisy dual Runge modulus applied twice, an
infimum over spectral cuts. This file makes every step explicit in `δ` and derives a
logarithmic rate with an explicit exponent.

* **Explicit modulus** (`dualRungeModulus2D_le_rate`): at the cut `1 + 4πK/k = √ℓ / a`,
  `ℓ = log (1/|ε|)`, `a = 2√(kRe)` (`rateA`), the modulus is at most
  `Cw · max(1, S) · P · e^{-c √ℓ}` once `ℓ ≥ 25a²`, with `c = min(a/2, dk/(8a))` (`rateC`) and
  `P` (`ratePre`) built from the four near-field integrals. Only `log (1 + x) ≤ x` is used.
* **Two stages** (`unifPairingBound2D_le_rate`): the inner modulus is below
  `u = (W₁ + 1) max(1, S_in)(P + 1) e^{-c√ℓ₀}`, `ℓ₀ = log (k²/(√(8πk) δ))`, and the outer one is
  monotone in the noise, so `β ≤ W₁ max(1, S_out) P e^{-c √(log 1/u)}`.
* **CGO growth** (`unifPairingBound2D_cgo_le`): the CGO masses are `e^{bτ}` times constants,
  `b = (3R)²`, `R = ρ + 3`, so `β ≤ B₀ e^{2bτ} e^{-c√(c√ℓ₀ - bτ - Q)}` (`rateB₀`, `rateQ`).
* **Choice of `τ`** (`exists_cgo_parameter`): `τ = γ ℓ₀^{1/4}` with `γ = c√(c/2)/(4b)`
  (`rateGamma`) gives `β ≤ B₀ e^{-2bτ}` once `log (1/δ) ≥ ℓ*` (`rateLogThreshold`).
* **Real arithmetic** (`le_rpow_of_main_ineq`): with `β ≤ B₀ e^{-2bτ}` the R5 inequality becomes
  `k⁴‖η₁ - η₂‖² ≤ C_tot τ^{-2/11}` (`rateCtot`), via `e^{x} ≥ x³/6`.
* **`integral_norm_sq_sub_le_log_rate`** (headline): for the R5 a priori class (passive Lipschitz
  contrasts, `Lip ≤ L`, `|η| ≤ M`, resolvent norms `≤ Λ`) there are `C ≥ 0`, `0 < δ₀ < 1` with

    `‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}`   for all far-field data within `δ ≤ δ₀`.

## Scope

The exponent `θ = 1/22` (for the squared `L²` norm) is explicit, and so are `C` and `δ₀` as
functions of `k, ρ, M, Λ` and the R5 Bukhgeim constants `(T, D, K)`; `T` itself is still an
existential of `BukhgeimUniformConstants2D` (R4 compactness), so `δ₀` is explicit only given `T`.
`θ` is not optimal: the cut uses `log (1 + x) ≤ x`, which costs a square root at each of the two
modulus stages (`ℓ → √ℓ → ℓ^{1/4}`), and the R4 remainder exponent `2/11` is taken as is. The
resolvent bound `Λ` is still an a priori hypothesis (no 2D analogue of
`ExplicitResolventBound3D` yet).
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
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
open MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D

/-! ### An explicit spectral cut for the R3 modulus -/

section Modulus

/-- `y ^ p ≤ max 1 y` for `0 ≤ p ≤ 1`. -/
theorem rpow_le_max_one {y p : ℝ} (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    y ^ p ≤ max 1 y := by
  rcases le_total y 1 with h | h
  · exact (Real.rpow_le_one hy h hp0).trans (le_max_left _ _)
  · calc y ^ p ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hp1
      _ = y := Real.rpow_one y
      _ ≤ max 1 y := le_max_right _ _

/-- `max 1 (S E) ≤ max 1 S · E` for `E ≥ 1`. -/
theorem max_one_mul_le {S E : ℝ} (hE : 1 ≤ E) : max 1 (S * E) ≤ max 1 S * E := by
  have h1 : (1 : ℝ) ≤ max 1 S := le_max_left _ _
  refine max_le (by nlinarith) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

variable {k : ℝ} (hk : 0 < k)

include hk in
/-- **The shell bound at an explicit cut.** With `x = 4πK/k`, `0 ≤ ε ≤ 1`:
`shellBound2D … ≤ ε^{1/(1+x)} max(1,S) e^{2kRe(1+x)} I₁ + e^{-πdK/2} S I₂`
(uses only `log (1 + x) ≤ x`). -/
theorem shellBound2D_le_explicit {R : ℝ} (hR : 0 ≤ R) (d : ℝ) {ε S : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hS : 0 ≤ S) {K : ℝ} (hK : k / Real.pi ≤ K) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁) :
    shellBound2D k R d ε S K (stripWidth2D k K) I₁ I₂ ≤
      ε ^ (1 / (1 + 4 * Real.pi * K / k)) *
          (max 1 S * Real.exp (2 * k * R * (Real.exp 1 * (1 + 4 * Real.pi * K / k)))) * I₁ +
        Real.exp (-(Real.pi * d * K / 2)) * S * I₂ := by
  obtain ⟨hτ, -, hL0⟩ := stripWidth2D_spec hk hK
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set x : ℝ := 4 * Real.pi * K / k with hxdef
  have hx0 : 0 ≤ x := by positivity
  set L : ℝ := Real.log (1 + x) with hLdef
  have hLx : L ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith); linarith
  have hsw : stripWidth2D k K = L + 1 := rfl
  have hq : 1 - L / (L + 1) = 1 / (L + 1) := by field_simp; ring
  have hexp : Real.exp (L + 1) = Real.exp 1 * (1 + x) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]; ring
  unfold shellBound2D
  rw [hsw, hq, hexp]
  have hA : ε ^ (1 / (L + 1)) ≤ ε ^ (1 / (1 + x)) :=
    Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  set E : ℝ := Real.exp (2 * k * R * (Real.exp 1 * (1 + x))) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hB : (S * E) ^ (L / (L + 1)) ≤ max 1 S * E :=
    (rpow_le_max_one (by positivity) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith)).trans (max_one_mul_le hE1)
  have hB0 : 0 ≤ (S * E) ^ (L / (L + 1)) := by positivity
  gcongr ?_ + _
  calc ε ^ (1 / (L + 1)) * (S * E) ^ (L / (L + 1)) * I₁
      ≤ ε ^ (1 / (1 + x)) * (max 1 S * E) * I₁ := by gcongr

/-- The cut scale `a = 2 √(k R e)` (so that `2kRe/a = a/2`). -/
def rateA (k R : ℝ) : ℝ := 2 * √(k * R * Real.exp 1)

/-- The decay constant of the explicit modulus: `c = min (a/2) (dk/(8a))`. -/
def rateC (k R d : ℝ) : ℝ := min (rateA k R / 2) (d * k / (8 * rateA k R))

/-- The prefactor of the explicit modulus:
`(4 M₁ (I_g(d) + I_g(d/2)) + M₂ (I_v(d) + I_v(d/2))) e^{dk/8}`. -/
def ratePre (k d M₁ M₂ : ℝ) : ℝ :=
  (4 * M₁ * (gradientIntegral2D k d + gradientIntegral2D k (d / 2)) +
    M₂ * (valueIntegral2D k d + valueIntegral2D k (d / 2))) * Real.exp (d * k / 8)

include hk in
theorem rateA_pos {R : ℝ} (hR : 0 < R) : 0 < rateA k R := by
  unfold rateA; have := Real.exp_pos 1; positivity

include hk in
theorem rateA_sq {R : ℝ} (hR : 0 < R) : rateA k R ^ 2 = 4 * (k * R * Real.exp 1) := by
  unfold rateA; rw [mul_pow, Real.sq_sqrt (by have := Real.exp_pos 1; positivity)]; ring

include hk in
theorem rateC_pos {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : 0 < rateC k R d := by
  have := rateA_pos hk hR
  unfold rateC; exact lt_min (by positivity) (by positivity)

theorem ratePre_nonneg (k d : ℝ) {M₁ M₂ : ℝ} (hk : 0 ≤ k) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ ratePre k d M₁ M₂ := by
  have := gradientIntegral2D_nonneg hk d
  have := gradientIntegral2D_nonneg hk (d / 2)
  have := valueIntegral2D_nonneg k d
  have := valueIntegral2D_nonneg k (d / 2)
  unfold ratePre; positivity

include hk in
/-- **The shell bound at the cut `1 + 4πK/k = √ℓ / a`**, `ℓ = log (1/|ε|)`: both terms are at most
`F = max(1,S) e^{dk/8} e^{-c√ℓ}`. -/
theorem shellBound2D_le_rate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) {ε S : ℝ} (hε : ε ≠ 0)
    (hS : 0 ≤ S) (hℓ : 25 * rateA k R ^ 2 ≤ Real.log |ε|⁻¹) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁)
    (hI₂ : 0 ≤ I₂) :
    k / Real.pi ≤ k * (√(Real.log |ε|⁻¹) / rateA k R - 1) / (4 * Real.pi) ∧
    shellBound2D k R d |ε| S (k * (√(Real.log |ε|⁻¹) / rateA k R - 1) / (4 * Real.pi))
        (stripWidth2D k (k * (√(Real.log |ε|⁻¹) / rateA k R - 1) / (4 * Real.pi))) I₁ I₂ ≤
      max 1 S * Real.exp (d * k / 8) * Real.exp (-(rateC k R d * √(Real.log |ε|⁻¹))) *
        (I₁ + I₂) := by
  set ℓ : ℝ := Real.log |ε|⁻¹ with hℓdef
  set a : ℝ := rateA k R with hadef
  have ha : 0 < a := rateA_pos hk hR
  have ha2 : a ^ 2 = 4 * (k * R * Real.exp 1) := rateA_sq hk hR
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hsq : 5 * a ≤ √ℓ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq0 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  have hsqsq : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  set s : ℝ := √ℓ / a with hsdef
  have hs5 : 5 ≤ s := by rw [hsdef, le_div_iff₀ ha]; linarith
  set K : ℝ := k * (s - 1) / (4 * Real.pi) with hKdef
  have hK : k / Real.pi ≤ K := by
    rw [hKdef, div_le_div_iff₀ Real.pi_pos (by positivity)]
    have h4 : 4 ≤ s - 1 := by linarith
    have hkp : 0 ≤ k * Real.pi := (mul_pos hk Real.pi_pos).le
    calc k * (4 * Real.pi) = k * Real.pi * 4 := by ring
      _ ≤ k * Real.pi * (s - 1) := mul_le_mul_of_nonneg_left h4 hkp
      _ = k * (s - 1) * Real.pi := by ring
  refine ⟨hK, ?_⟩
  have hx : 1 + 4 * Real.pi * K / k = s := by
    rw [hKdef]; field_simp; ring
  have hεa : 0 < |ε| := abs_pos.2 hε
  have hlogε : Real.log |ε| = -ℓ := by rw [hℓdef, Real.log_inv]; ring
  have hε1 : |ε| ≤ 1 := by
    have : Real.log |ε| < 0 := by rw [hlogε]; linarith
    exact ((Real.log_neg_iff hεa).1 this).le
  have h := shellBound2D_le_explicit hk hR.le d hεa.le hε1 hS hK hI₁ (I₂ := I₂)
  rw [hx] at h
  refine h.trans ?_
  set c : ℝ := rateC k R d with hcdef
  have hc1 : c ≤ a / 2 := min_le_left _ _
  have hc2 : c ≤ d * k / (8 * a) := min_le_right _ _
  -- first term
  have hrp : |ε| ^ (1 / s) = Real.exp (-(a * √ℓ)) := by
    rw [Real.rpow_def_of_pos hεa, hlogε]
    congr 1
    rw [hsdef]; field_simp; nlinarith [hsqsq]
  have hE1 : |ε| ^ (1 / s) * (max 1 S * Real.exp (2 * k * R * (Real.exp 1 * s))) =
      max 1 S * Real.exp (-(a / 2 * √ℓ)) := by
    rw [hrp, mul_left_comm, ← Real.exp_add]
    congr 2
    rw [hsdef]
    have : 2 * k * R * (Real.exp 1 * (√ℓ / a)) = a ^ 2 / 2 * √ℓ / a := by
      rw [ha2]; field_simp; norm_num
    rw [this]; field_simp; ring
  have hM1 : (1 : ℝ) ≤ max 1 S := le_max_left _ _
  have hed : 1 ≤ Real.exp (d * k / 8) := Real.one_le_exp (by positivity)
  have hF1 : max 1 S * Real.exp (-(a / 2 * √ℓ)) ≤
      max 1 S * Real.exp (d * k / 8) * Real.exp (-(c * √ℓ)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  -- second term
  have hE2 : Real.exp (-(Real.pi * d * K / 2)) =
      Real.exp (d * k / 8) * Real.exp (-(d * k / (8 * a) * √ℓ)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hKdef, hsdef]; field_simp; ring
  have hF2 : Real.exp (-(Real.pi * d * K / 2)) * S ≤
      max 1 S * Real.exp (d * k / 8) * Real.exp (-(c * √ℓ)) := by
    rw [hE2]
    have : Real.exp (-(d * k / (8 * a) * √ℓ)) ≤ Real.exp (-(c * √ℓ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hS1 : S ≤ max 1 S := le_max_right _ _
    calc Real.exp (d * k / 8) * Real.exp (-(d * k / (8 * a) * √ℓ)) * S
        ≤ Real.exp (d * k / 8) * Real.exp (-(c * √ℓ)) * max 1 S := by gcongr
      _ = _ := by ring
  rw [hE1]
  nlinarith [mul_le_mul_of_nonneg_right hF1 hI₁, mul_le_mul_of_nonneg_right hF2 hI₂]

include hk in
/-- **The R3 modulus has an explicit `e^{-c√(log 1/|ε|)}` rate.** For `0 < |ε|` with
`log (1/|ε|) ≥ 25 a²`, `a = 2√(kRe)`:
`dualRungeModulus2D k R d M₁ M₂ S Cw ε ≤ Cw max(1,S) P e^{-c √(log 1/|ε|)}`, with
`P = ratePre k d M₁ M₂`, `c = rateC k R d = min (a/2) (dk/(8a))`. The spectral cut is
`1 + 4πK/k = √(log 1/|ε|) / a`. -/
theorem dualRungeModulus2D_le_rate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) {M₁ M₂ S Cw ε : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (hε : ε ≠ 0)
    (hℓ : 25 * rateA k R ^ 2 ≤ Real.log |ε|⁻¹) :
    dualRungeModulus2D k R d M₁ M₂ S Cw ε ≤
      Cw * max 1 S * ratePre k d M₁ M₂ *
        Real.exp (-(rateC k R d * √(Real.log |ε|⁻¹))) := by
  have hg1 := gradientIntegral2D_nonneg hk.le d
  have hg2 := gradientIntegral2D_nonneg hk.le (d / 2)
  have hv1 := valueIntegral2D_nonneg k d
  have hv2 := valueIntegral2D_nonneg k (d / 2)
  obtain ⟨hK, hg⟩ := shellBound2D_le_rate hk hR hd hε hS hℓ hg1 hg2
  obtain ⟨-, hv⟩ := shellBound2D_le_rate hk hR hd hε hS hℓ hv1 hv2 (d := d)
  refine (dualRungeModulus2D_le hk R d hM₁ hM₂ hS hCw ε hK).trans ?_
  unfold dualRungeTerm2D ratePre
  set F : ℝ := max 1 S * Real.exp (d * k / 8) * Real.exp (-(rateC k R d * √(Real.log |ε|⁻¹)))
  calc (4 * M₁ * shellBound2D k R d |ε| S _ (stripWidth2D k _) (gradientIntegral2D k d)
          (gradientIntegral2D k (d / 2)) +
        shellBound2D k R d |ε| S _ (stripWidth2D k _) (valueIntegral2D k d)
          (valueIntegral2D k (d / 2)) * M₂) * Cw
      ≤ (4 * M₁ * (F * (gradientIntegral2D k d + gradientIntegral2D k (d / 2))) +
          F * (valueIntegral2D k d + valueIntegral2D k (d / 2)) * M₂) * Cw := by gcongr
    _ = _ := by ring

end Modulus

/-! ### Real arithmetic of the rate -/

section RealRate
/-- **Final real arithmetic.** If `X ≤ 8R²((2τ/π)(k²β + Dτ^{-12/11}))² + K/√τ` with `τ ≥ 1` and
`0 ≤ β ≤ B₀ e^{-c₃τ}`, then `X ≤ (48 R² k⁴ B₀² / (π² c₃³) + 64 R² D² / π² + K) τ^{-2/11}`. -/
theorem le_rpow_of_main_ineq {X R k β D K τ B₀ c₃ : ℝ} (hτ : 1 ≤ τ) (hK : 0 ≤ K) (hβ0 : 0 ≤ β)
    (hc₃ : 0 < c₃) (hβ : β ≤ B₀ * Real.exp (-(c₃ * τ)))
    (hX : X ≤ 8 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β + D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 +
      K / √τ) :
    X ≤ (48 * R ^ 2 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) + 64 * R ^ 2 * D ^ 2 / Real.pi ^ 2 +
      K) * τ ^ (-(2 / 11 : ℝ)) := by
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hpi := Real.pi_pos
  set r : ℝ := τ ^ (-(2 / 11 : ℝ)) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos hτ0 _
  -- the `D` term
  have hD1 : τ * τ ^ (-(12 / 11 : ℝ)) = τ ^ (-(1 / 11 : ℝ)) := by
    rw [← Real.rpow_one_add' hτ0.le (by norm_num)]; norm_num
  have hD2 : (τ ^ (-(1 / 11 : ℝ))) ^ 2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num [hrdef]
  have hTD : (2 * τ / Real.pi * (D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 = 4 * D ^ 2 / Real.pi ^ 2 * r := by
    rw [← hD2, ← hD1]; field_simp; ring
  -- the `β` term
  have hexp : Real.exp (-(c₃ * τ)) ^ 2 ≤ 6 / (2 * c₃ * τ) ^ 3 := by
    have h := Real.pow_div_factorial_le_exp (2 * c₃ * τ) (by positivity) 3
    have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    have he : Real.exp (-(c₃ * τ)) ^ 2 = (Real.exp (2 * c₃ * τ))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
    rw [he]
    have hp : 0 < (2 * c₃ * τ) ^ 3 := by positivity
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by norm_num)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith
  have hβ2 : β ^ 2 ≤ B₀ ^ 2 * (6 / (2 * c₃ * τ) ^ 3) := by
    have h1 : β ^ 2 ≤ (B₀ * Real.exp (-(c₃ * τ))) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
  have hTβ : (2 * τ / Real.pi * (k ^ 2 * β)) ^ 2 ≤
      3 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) * τ⁻¹ := by
    have : (2 * τ / Real.pi * (k ^ 2 * β)) ^ 2 = 4 * τ ^ 2 / Real.pi ^ 2 * k ^ 4 * β ^ 2 := by
      ring
    rw [this]
    calc 4 * τ ^ 2 / Real.pi ^ 2 * k ^ 4 * β ^ 2
        ≤ 4 * τ ^ 2 / Real.pi ^ 2 * k ^ 4 * (B₀ ^ 2 * (6 / (2 * c₃ * τ) ^ 3)) := by gcongr
      _ = _ := by field_simp; ring
  -- `τ⁻¹ ≤ r`, `1/√τ ≤ r`
  have hinv : τ⁻¹ ≤ r := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
  have hsq : 1 / √τ ≤ r := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hτ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
  have hsplit : 8 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β + D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 ≤
      16 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β)) ^ 2 +
        16 * R ^ 2 * (2 * τ / Real.pi * (D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 := by
    nlinarith [sq_nonneg (2 * τ / Real.pi * (k ^ 2 * β) -
      2 * τ / Real.pi * (D * τ ^ (-(12 / 11 : ℝ)))), sq_nonneg R]
  rw [hTD] at hsplit
  have hA0 : 0 ≤ 3 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) := by positivity
  have h1 : 16 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β)) ^ 2 ≤
      48 * R ^ 2 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) * r := by
    calc 16 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β)) ^ 2
        ≤ 16 * R ^ 2 * (3 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) * τ⁻¹) := by gcongr
      _ ≤ 16 * R ^ 2 * (3 * k ^ 4 * B₀ ^ 2 / (Real.pi ^ 2 * c₃ ^ 3) * r) := by gcongr
      _ = _ := by ring
  have h3 : K / √τ ≤ K * r := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsq hK
  have h2 : 16 * R ^ 2 * (4 * D ^ 2 / Real.pi ^ 2 * r) = 64 * R ^ 2 * D ^ 2 / Real.pi ^ 2 * r := by
    ring
  nlinarith


/-- The logarithmic threshold: `log (1/δ) ≥ max(2y₀⁴, 2|log c₀|) + 1` gives
`ℓ₀ = log(1/δ) - log c₀ ≥ max(log(1/δ)/2, y₀⁴)`. -/
theorem log_threshold_facts {ℓ c₀ y₀ : ℝ} (hy₀ : 1 ≤ y₀)
    (h : max (2 * y₀ ^ 4) (2 * |Real.log c₀|) + 1 ≤ ℓ) :
    0 < ℓ ∧ ℓ / 2 ≤ ℓ - Real.log c₀ ∧ y₀ ^ 4 ≤ ℓ - Real.log c₀ := by
  have h1 := le_max_left (2 * y₀ ^ 4) (2 * |Real.log c₀|)
  have h2 := le_max_right (2 * y₀ ^ 4) (2 * |Real.log c₀|)
  have hlc := le_abs_self (Real.log c₀)
  have hy4 : 1 ≤ y₀ ^ 4 := one_le_pow₀ hy₀
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The conditions met by `y ≥ y₀ = max(1, T/γ, 25a², 2(bγ + Q)/c, 50a²/c)`. -/
theorem y_threshold_facts {y T γ a b c Q : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hy : max (max (max (max 1 (T / γ)) (25 * a ^ 2)) (2 * (b * γ + Q) / c))
      (50 * a ^ 2 / c) ≤ y) :
    1 ≤ y ∧ T ≤ γ * y ∧ 25 * a ^ 2 ≤ y ^ 4 ∧ c / 2 * y ^ 2 ≤ c * y ^ 2 - b * (γ * y) - Q ∧
      25 * a ^ 2 ≤ c / 2 * y ^ 2 := by
  have hy1 : 1 ≤ y := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
    (le_max_left _ _)))) hy
  have hyT : T / γ ≤ y := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
    (le_max_right _ _)))) hy
  have hya : 25 * a ^ 2 ≤ y := le_trans (le_max_of_le_left (le_max_of_le_left
    (le_max_right _ _))) hy
  have hyQ : 2 * (b * γ + Q) / c ≤ y := le_trans (le_max_of_le_left (le_max_right _ _)) hy
  have hyc : 50 * a ^ 2 / c ≤ y := le_trans (le_max_right _ _) hy
  rw [div_le_iff₀ hγ] at hyT
  rw [div_le_iff₀ hc] at hyQ hyc
  have hy2 : y ≤ y ^ 2 := by nlinarith
  have hy4 : y ^ 2 ≤ y ^ 4 := by nlinarith
  refine ⟨hy1, by linarith, by linarith, ?_, ?_⟩
  · have : b * γ * y + Q ≤ (b * γ + Q) * y := by nlinarith
    have : 2 * ((b * γ + Q) * y) ≤ c * y * y := by nlinarith
    nlinarith
  · have : c * y ≤ c * y ^ 2 := mul_le_mul_of_nonneg_left hy2 hc.le
    nlinarith

end RealRate

/-! ### The two-stage pairing bound -/

section Pairing
variable {k : ℝ} (hk : 0 < k)

/-- The inner source mass `U · 2MΛ|D_ρ|^{1/2}` of `unifPairingBound2D`. -/
def innerMass2D (ρ M Λ : ℝ) : ℝ :=
  unifSourceMass2D hk ρ M Λ *
    (2 * M * (Λ * (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ)))

theorem innerMass2D_nonneg (ρ : ℝ) {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ innerMass2D hk ρ M Λ :=
  mul_nonneg (unifSourceMass2D_nonneg hk ρ hM hΛ) (by positivity)

/-- The modulus prefactor at `R = ρ`, `d = 1/4` with the shell cut-off of `D_ρ`. -/
def pairPre2D {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  ratePre k (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ)

include hk in
theorem pairPre2D_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ pairPre2D (k := k) hρ :=
  ratePre_nonneg k (1 / 4) hk.le (shellM₁2D_nonneg hρ) (shellM₂2D_nonneg hρ)

include hk in
/-- **Two-stage explicit pairing bound.** With `ℓ₀ = log (k²/(√(8πk) δ))` and
`u = (W₁ + 1) max(1, S_in) (P + 1) e^{-c√ℓ₀}` (the inner modulus is `≤ u`), if `ℓ₀ ≥ 25a²` and
`log (1/u) ≥ 25a²` then
`unifPairingBound2D … W₁ W₂ δ ≤ W₁ max(1, U·2MW₂) P e^{-c √(log 1/u)}`. -/
theorem unifPairingBound2D_le_rate {ρ : ℝ} (hρ : 0 < ρ) {M Λ W₁ W₂ δ : ℝ} (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (hδ : 0 < δ)
    (hℓ₀ : 25 * rateA k ρ ^ 2 ≤ Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹)
    (hℓ₁ : 25 * rateA k ρ ^ 2 ≤ Real.log ((W₁ + 1) * max 1 (innerMass2D hk ρ M Λ) *
      (pairPre2D (k := k) hρ + 1) * Real.exp (-(rateC k ρ (1 / 4) *
        √(Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹))))⁻¹) :
    unifPairingBound2D hk ρ hρ M Λ W₁ W₂ δ ≤
      W₁ * max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * W₂)) * pairPre2D (k := k) hρ *
        Real.exp (-(rateC k ρ (1 / 4) * √(Real.log ((W₁ + 1) * max 1 (innerMass2D hk ρ M Λ) *
          (pairPre2D (k := k) hρ + 1) * Real.exp (-(rateC k ρ (1 / 4) *
            √(Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹))))⁻¹))) := by
  have hM₁ := shellM₁2D_nonneg hρ
  have hM₂ := shellM₂2D_nonneg hρ
  have hP := pairPre2D_nonneg hk hρ
  have hin0 := innerMass2D_nonneg hk ρ hM hΛ
  have hU0 := unifSourceMass2D_nonneg hk ρ hM hΛ
  set ε₀ : ℝ := Real.sqrt (8 * Real.pi * k) * δ / k ^ 2 with hε₀def
  have hε₀ : 0 < ε₀ := by
    have : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
    positivity
  set ℓ₀ : ℝ := Real.log ε₀⁻¹ with hℓ₀def
  set u : ℝ := (W₁ + 1) * max 1 (innerMass2D hk ρ M Λ) * (pairPre2D (k := k) hρ + 1) *
    Real.exp (-(rateC k ρ (1 / 4) * √ℓ₀)) with hudef
  have hu : 0 < u := by
    have : (0 : ℝ) < max 1 (innerMass2D hk ρ M Λ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hd : (0 : ℝ) < 1 / 4 := by norm_num
  -- the inner modulus is at most `u`
  have hin := dualRungeModulus2D_le_rate hk hρ hd hM₁ hM₂ hin0 hW₁ hε₀.ne'
    (by rw [abs_of_pos hε₀]; exact hℓ₀)
  rw [abs_of_pos hε₀] at hin
  set inner : ℝ := dualRungeModulus2D k ρ (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ)
    (innerMass2D hk ρ M Λ) W₁ ε₀ with hinner
  have hinner0 : 0 ≤ inner := dualRungeModulus2D_nonneg hk ρ (1 / 4) hM₁ hM₂ hin0 hW₁ ε₀
  have hinu : inner ≤ u := by
    refine hin.trans ?_
    rw [hudef]
    have h1 : (1 : ℝ) ≤ max 1 (innerMass2D hk ρ M Λ) := le_max_left _ _
    have key : W₁ * max 1 (innerMass2D hk ρ M Λ) * pairPre2D (k := k) hρ ≤
        (W₁ + 1) * max 1 (innerMass2D hk ρ M Λ) * (pairPre2D (k := k) hρ + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ max 1 (innerMass2D hk ρ M Λ))
        (by linarith : 0 ≤ W₁ + pairPre2D (k := k) hρ + 1)]
    exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
  -- the outer modulus
  have hout := dualRungeModulus2D_le_rate hk hρ hd hM₁ hM₂
    (mul_nonneg hU0 (by positivity : 0 ≤ 2 * M * W₂)) hW₁ hu.ne'
    (by rw [abs_of_pos hu]; exact hℓ₁)
  rw [abs_of_pos hu] at hout
  have hmono := dualRungeModulus2D_mono' hk ρ (1 / 4) hM₁ hM₂
    (mul_nonneg hU0 (by positivity : 0 ≤ 2 * M * W₂)) le_rfl hW₁ le_rfl
    (show |inner| ≤ |u| by rw [abs_of_nonneg hinner0, abs_of_pos hu]; exact hinu)
  unfold unifPairingBound2D
  exact hmono.trans hout

end Pairing

/-! ### The CGO size enters through `e^{9R²τ}` -/

section Tau
variable {k : ℝ} (hk : 0 < k)

/-- The `δ`- and `τ`-free part of the inner log: `Q = log ((‖1‖·2‖1‖ + 1) max(1, S_in) (P + 1))`,
`‖1‖ = ‖1‖_{L²(D_{ρ+3})}`. -/
def rateQ {ρ : ℝ} (hρ : 0 < ρ) (M Λ : ℝ) : ℝ :=
  Real.log ((‖oneLp (ρ + 1 + 2)‖ * (2 * ‖oneLp (ρ + 1 + 2)‖) + 1) *
    max 1 (innerMass2D hk ρ M Λ) * (pairPre2D (k := k) hρ + 1))

/-- The prefactor `B₀ = ‖1‖·2‖1‖ · max(1, U·2M·2‖1‖) · P` of the pairing bound. -/
def rateB₀ {ρ : ℝ} (hρ : 0 < ρ) (M Λ : ℝ) : ℝ :=
  ‖oneLp (ρ + 1 + 2)‖ * (2 * ‖oneLp (ρ + 1 + 2)‖) *
    max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * (2 * ‖oneLp (ρ + 1 + 2)‖))) *
    pairPre2D (k := k) hρ

theorem rateQ_nonneg {ρ : ℝ} (hρ : 0 < ρ) (M Λ : ℝ) : 0 ≤ rateQ hk hρ M Λ := by
  unfold rateQ
  have h1 : (1 : ℝ) ≤ max 1 (innerMass2D hk ρ M Λ) := le_max_left _ _
  have h2 : (1 : ℝ) ≤ ‖oneLp (ρ + 1 + 2)‖ * (2 * ‖oneLp (ρ + 1 + 2)‖) + 1 := by
    have := norm_nonneg (oneLp (ρ + 1 + 2)); nlinarith
  have h3 : (1 : ℝ) ≤ pairPre2D (k := k) hρ + 1 := by linarith [pairPre2D_nonneg hk hρ]
  exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h2 h1) h3)

theorem rateB₀_nonneg {ρ : ℝ} (hρ : 0 < ρ) (M Λ : ℝ) : 0 ≤ rateB₀ hk hρ M Λ := by
  have := pairPre2D_nonneg hk hρ
  have : (0 : ℝ) ≤ max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * (2 * ‖oneLp (ρ + 1 + 2)‖))) :=
    le_trans zero_le_one (le_max_left _ _)
  unfold rateB₀; positivity

include hk in
/-- **The pairing bound at CGO parameter `τ ≥ 0`.** With `b = (3R)²`, `R = ρ + 3`,
`ℓ₀ = log (k²/(√(8πk)δ))` and `Y = c√ℓ₀ - bτ - Q`: if `ℓ₀ ≥ 25a²` and `Y ≥ 25a²` then
`β(τ, δ) ≤ B₀ e^{2bτ} e^{-c√Y}`. -/
theorem unifPairingBound2D_cgo_le {ρ : ℝ} (hρ : 0 < ρ) {M Λ τ δ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (hℓ₀ : 25 * rateA k ρ ^ 2 ≤ Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹)
    (hY : 25 * rateA k ρ ^ 2 ≤ rateC k ρ (1 / 4) *
      √(Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹) - (3 * (ρ + 1 + 2)) ^ 2 * τ -
        rateQ hk hρ M Λ) :
    unifPairingBound2D hk ρ hρ M Λ (‖oneLp (ρ + 1 + 2)‖ * cgoSize (ρ + 1 + 2) τ)
        (cgoSize (ρ + 1 + 2) τ) δ ≤
      rateB₀ hk hρ M Λ * Real.exp (2 * (3 * (ρ + 1 + 2)) ^ 2 * τ) *
        Real.exp (-(rateC k ρ (1 / 4) * √(rateC k ρ (1 / 4) *
          √(Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹) -
            (3 * (ρ + 1 + 2)) ^ 2 * τ - rateQ hk hρ M Λ))) := by
  set R : ℝ := ρ + 1 + 2 with hRdef
  set b : ℝ := (3 * R) ^ 2 with hbdef
  set n : ℝ := ‖oneLp R‖ with hndef
  have hn : 0 ≤ n := norm_nonneg _
  set w : ℝ := 2 * n with hwdef
  set E : ℝ := Real.exp (b * τ) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hcgo : cgoSize R τ = E * w := by
    unfold cgoSize; rw [abs_of_nonneg hτ, mul_comm τ]
  set c : ℝ := rateC k ρ (1 / 4) with hcdef
  have hc : 0 < c := rateC_pos hk hρ (by norm_num)
  set ℓ₀ : ℝ := Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹ with hℓ₀def
  set P : ℝ := pairPre2D (k := k) hρ with hPdef
  have hP := pairPre2D_nonneg hk hρ
  set m : ℝ := max 1 (innerMass2D hk ρ M Λ) with hmdef
  have hm1 : (1 : ℝ) ≤ m := le_max_left _ _
  set W₁ : ℝ := n * (E * w) with hW₁def
  have hW₁ : 0 ≤ W₁ := by positivity
  set A₁ : ℝ := (W₁ + 1) * m * (P + 1) with hA₁def
  have hA₁ : 0 < A₁ := by positivity
  set Y : ℝ := c * √ℓ₀ - b * τ - rateQ hk hρ M Λ with hYdef
  -- `log (1/u) ≥ Y`
  have hA₁le : A₁ ≤ E * ((n * w + 1) * m * (P + 1)) := by
    rw [hA₁def]
    have : W₁ + 1 ≤ E * (n * w + 1) := by
      rw [hW₁def]; nlinarith [mul_nonneg hn (by positivity : 0 ≤ w)]
    calc (W₁ + 1) * m * (P + 1) ≤ E * (n * w + 1) * m * (P + 1) := by gcongr
      _ = _ := by ring
  have hlogA : Real.log A₁ ≤ b * τ + rateQ hk hρ M Λ := by
    refine (Real.log_le_log hA₁ hA₁le).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), hEdef, Real.log_exp]
    rfl
  have hlogu : Real.log (A₁ * Real.exp (-(c * √ℓ₀)))⁻¹ = c * √ℓ₀ - Real.log A₁ := by
    rw [Real.log_inv, Real.log_mul hA₁.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hYu : Y ≤ Real.log (A₁ * Real.exp (-(c * √ℓ₀)))⁻¹ := by rw [hlogu, hYdef]; linarith
  rw [hcgo]
  have h := unifPairingBound2D_le_rate hk hρ hM hΛ hW₁ (by positivity : 0 ≤ E * w) hδ hℓ₀
    (hY.trans hYu)
  refine h.trans ?_
  have hS : max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * (E * w))) ≤
      max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * w)) * E := by
    rw [show unifSourceMass2D hk ρ M Λ * (2 * M * (E * w)) =
      unifSourceMass2D hk ρ M Λ * (2 * M * w) * E by ring]
    exact max_one_mul_le hE1
  have hexp : Real.exp (-(c * √(Real.log (A₁ * Real.exp (-(c * √ℓ₀)))⁻¹))) ≤
      Real.exp (-(c * √Y)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYu) hc.le))
  have hEE : Real.exp (2 * b * τ) = E * E := by rw [hEdef, ← Real.exp_add]; ring_nf
  rw [hEE]
  unfold rateB₀
  rw [← hRdef, ← hndef, ← hwdef, ← hPdef]
  have hmax0 : 0 ≤ max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * (E * w))) :=
    le_trans zero_le_one (le_max_left _ _)
  calc W₁ * max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * (E * w))) * P *
        Real.exp (-(c * √(Real.log (A₁ * Real.exp (-(c * √ℓ₀)))⁻¹)))
      ≤ W₁ * (max 1 (unifSourceMass2D hk ρ M Λ * (2 * M * w)) * E) * P *
          Real.exp (-(c * √Y)) := by gcongr
    _ = _ := by rw [hW₁def]; ring

end Tau

/-! ### The explicit logarithmic rate -/

section Rate
variable {k ρ : ℝ} (hk : 0 < k)

/-- The CGO parameter scale `γ = c √(c/2) / (4b)`, `b = (3R)²`, `R = ρ + 3`: the choice
`τ = γ ℓ₀^{1/4}` makes the CGO growth `e^{2bτ}` eat only half of the `e^{-c√Y}` decay. -/
def rateGamma (k ρ : ℝ) : ℝ :=
  rateC k ρ (1 / 4) * √(rateC k ρ (1 / 4) / 2) / (4 * (3 * (ρ + 1 + 2)) ^ 2)

include hk in
theorem rateGamma_pos (hρ : 0 < ρ) : 0 < rateGamma k ρ := by
  have hc := rateC_pos hk hρ (by norm_num : (0 : ℝ) < 1 / 4)
  have : 0 < √(rateC k ρ (1 / 4) / 2) := Real.sqrt_pos.2 (by positivity)
  unfold rateGamma; positivity

include hk in
/-- With `τ = γ y` and `Y ≥ (c/2) y²`: `e^{2bτ} e^{-c√Y} ≤ e^{-2bτ}`. -/
theorem exp_growth_decay_le (hρ : 0 < ρ) {y Y : ℝ}
    (hY : rateC k ρ (1 / 4) / 2 * y ^ 2 ≤ Y) :
    Real.exp (2 * (3 * (ρ + 1 + 2)) ^ 2 * (rateGamma k ρ * y)) *
        Real.exp (-(rateC k ρ (1 / 4) * √Y)) ≤
      Real.exp (-(2 * (3 * (ρ + 1 + 2)) ^ 2 * (rateGamma k ρ * y))) := by
  set c : ℝ := rateC k ρ (1 / 4) with hcdef
  have hc : 0 < c := rateC_pos hk hρ (by norm_num)
  set b : ℝ := (3 * (ρ + 1 + 2)) ^ 2 with hbdef
  have hb : 0 < b := by positivity
  have hs : √(c / 2) * y ≤ √Y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hY
  have hγ : 4 * b * rateGamma k ρ = c * √(c / 2) := by
    unfold rateGamma; rw [← hcdef, ← hbdef]; field_simp
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 4 * b * (rateGamma k ρ * y) ≤ c * √Y := by
    rw [← mul_assoc, hγ, mul_assoc]; exact mul_le_mul_of_nonneg_left hs hc.le
  linarith

/-- The threshold `y₀ = max(1, T/γ, 25a², 2(bγ + Q)/c, 50a²/c)` for `y = ℓ₀^{1/4}`. -/
def rateY₀ {ρ : ℝ} (hρ : 0 < ρ) (M Λ T : ℝ) : ℝ :=
  max (max (max (max 1 (T / rateGamma k ρ)) (25 * rateA k ρ ^ 2))
    (2 * ((3 * (ρ + 1 + 2)) ^ 2 * rateGamma k ρ + rateQ hk hρ M Λ) / rateC k ρ (1 / 4)))
    (50 * rateA k ρ ^ 2 / rateC k ρ (1 / 4))

/-- The explicit noise threshold in logarithmic scale:
`ℓ* = max(2 y₀⁴, 2|log (√(8πk)/k²)|) + 1`; the rate holds for `δ ≤ e^{-ℓ*}`. -/
def rateLogThreshold {ρ : ℝ} (hρ : 0 < ρ) (M Λ T : ℝ) : ℝ :=
  max (2 * rateY₀ hk hρ M Λ T ^ 4) (2 * |Real.log (Real.sqrt (8 * Real.pi * k) / k ^ 2)|) + 1

/-- The constant of the `τ^{-2/11}` bound:
`48 R² k⁴ B₀² / (π² (2b)³) + 64 R² D² / π² + K`. -/
def rateCtot {ρ : ℝ} (hρ : 0 < ρ) (M Λ D K : ℝ) : ℝ :=
  48 * (ρ + 1 + 2) ^ 2 * k ^ 4 * rateB₀ hk hρ M Λ ^ 2 /
      (Real.pi ^ 2 * (2 * (3 * (ρ + 1 + 2)) ^ 2) ^ 3) +
    64 * (ρ + 1 + 2) ^ 2 * D ^ 2 / Real.pi ^ 2 + K

theorem rateLogThreshold_pos {ρ : ℝ} (hρ : 0 < ρ) (M Λ T : ℝ) :
    0 < rateLogThreshold hk hρ M Λ T := by
  unfold rateLogThreshold
  have : 0 ≤ max (2 * rateY₀ hk hρ M Λ T ^ 4)
      (2 * |Real.log (Real.sqrt (8 * Real.pi * k) / k ^ 2)|) :=
    le_max_of_le_right (by positivity)
  linarith

include hk in
/-- **Choice of the CGO parameter.** For `0 < δ` with `log (1/δ) ≥ ℓ*`, the
parameter `τ = γ ℓ₀^{1/4}` satisfies `τ ≥ T`,
`β(τ, δ) ≤ B₀ e^{-2bτ}` and `τ^{-2/11} ≤ γ^{-2/11} 2^{1/22} (log 1/δ)^{-1/22}`. -/
theorem exists_cgo_parameter (hρ : 0 < ρ) {M Λ T δ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (hℓ : rateLogThreshold hk hρ M Λ T ≤ Real.log δ⁻¹) :
    ∃ τ : ℝ, T ≤ τ ∧
      unifPairingBound2D hk ρ hρ M Λ (‖oneLp (ρ + 1 + 2)‖ * cgoSize (ρ + 1 + 2) τ)
        (cgoSize (ρ + 1 + 2) τ) δ ≤
        rateB₀ hk hρ M Λ * Real.exp (-(2 * (3 * (ρ + 1 + 2)) ^ 2 * τ)) ∧
      τ ^ (-(2 / 11 : ℝ)) ≤ rateGamma k ρ ^ (-(2 / 11 : ℝ)) * (2 ^ (1 / 22 : ℝ) *
        (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) := by
  have hc : 0 < rateC k ρ (1 / 4) := rateC_pos hk hρ (by norm_num)
  have hQ : 0 ≤ rateQ hk hρ M Λ := rateQ_nonneg hk hρ M Λ
  have hB₀ : 0 ≤ rateB₀ hk hρ M Λ := rateB₀_nonneg hk hρ M Λ
  have hγ : 0 < rateGamma k ρ := rateGamma_pos hk hρ
  have hy₀1 : 1 ≤ rateY₀ hk hρ M Λ T := le_max_of_le_left (le_max_of_le_left
    (le_max_of_le_left (le_max_left _ _)))
  set c₀ : ℝ := Real.sqrt (8 * Real.pi * k) / k ^ 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
    positivity
  obtain ⟨hℓ0, hℓ₀half, hℓ₀y⟩ := log_threshold_facts hy₀1 hℓ
  set ℓ₀ : ℝ := Real.log (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)⁻¹ with hℓ₀def
  have hℓ₀eq : ℓ₀ = Real.log δ⁻¹ - Real.log c₀ := by
    rw [hℓ₀def, show Real.sqrt (8 * Real.pi * k) * δ / k ^ 2 = c₀ * δ by
      rw [hc₀def]; ring, Real.log_inv, Real.log_inv, Real.log_mul hc₀.ne' hδ.ne']
    ring
  rw [← hℓ₀eq] at hℓ₀half hℓ₀y
  have hℓ₀0 : 0 < ℓ₀ := lt_of_lt_of_le (by positivity) hℓ₀y
  -- `y = ℓ₀^{1/4}` and `τ = γ y`
  set y : ℝ := ℓ₀ ^ ((4 : ℕ)⁻¹ : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hℓ₀0.le _
  have hy4 : y ^ 4 = ℓ₀ := Real.rpow_inv_natCast_pow hℓ₀0.le (by norm_num)
  have hyy₀ : rateY₀ hk hρ M Λ T ≤ y := by
    by_contra hlt
    have : y ^ 4 < rateY₀ hk hρ M Λ T ^ 4 := pow_lt_pow_left₀ (not_le.1 hlt) hy0 (by norm_num)
    linarith
  obtain ⟨-, hτT, hℓ₀a, hYc, hYa⟩ := y_threshold_facts hγ hc hQ hyy₀
  have hsq : √ℓ₀ = y ^ 2 := by
    rw [← hy4, show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hy4] at hℓ₀a
  set τ : ℝ := rateGamma k ρ * y with hτdef
  have hYc' : rateC k ρ (1 / 4) / 2 * y ^ 2 ≤ rateC k ρ (1 / 4) * √ℓ₀ -
      (3 * (ρ + 1 + 2)) ^ 2 * τ - rateQ hk hρ M Λ := by rw [hsq]; exact hYc
  have hτ0 : 0 ≤ τ := by positivity
  refine ⟨τ, hτT, ?_, ?_⟩
  · refine (unifPairingBound2D_cgo_le hk hρ hM hΛ hτ0 hδ hℓ₀a (hYa.trans hYc')).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB₀
    exact exp_growth_decay_le hk hρ hYc'
  · rw [hτdef, Real.mul_rpow hγ.le hy0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hyr : y ^ (-(2 / 11 : ℝ)) = ℓ₀ ^ (-(1 / 22 : ℝ)) := by
      rw [hydef, ← Real.rpow_mul hℓ₀0.le]; norm_num
    rw [hyr]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hℓ₀half (by norm_num)).trans
      (le_of_eq ?_)
    rw [Real.div_rpow hℓ0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      neg_neg, mul_comm]

include hk in
/-- **Rung AB4-R6: explicit logarithmic stability for 2D noisy plane-wave data.** Fix `k > 0`,
`ρ > 0` and the a priori class of `integral_norm_sq_sub_le_of_noisy_farField_unif`: Lipschitz
contrasts with compact support in `D_ρ`, `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, passive, with resolvent norms
`‖(1 - V_k ηⱼ)⁻¹‖ ≤ Λ`. There are `C ≥ 0` and `0 < δ₀ < 1` such that plane-wave far fields within
`δ ≤ δ₀` on `S¹ × S¹` give

  `‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}`.

The exponent `θ = 1/22` is explicit, and so are `C` and `δ₀` given the Bukhgeim constants
`(T, D, K)` of rung R5: `C = rateCtot · γ^{-2/11} 2^{1/22} / k⁴`, `δ₀ = e^{-ℓ*}`
(`rateLogThreshold`). Route: the noisy dual Runge modulus is `e^{-c√(log 1/ε)}` at the cut
`1 + 4πK/k = √(log 1/ε)/a` (`dualRungeModulus2D_le_rate`); applied twice it is `e^{-c' ℓ₀^{1/4}}`
against the CGO growth `e^{18R²τ}`; `τ = γ ℓ₀^{1/4}` (`exists_cgo_parameter`); the Bukhgeim
remainder `τ^{-2/11}` then sets the rate `(ℓ₀^{1/4})^{-2/11}`. -/
theorem integral_norm_sq_sub_le_log_rate (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁))‖ ≤ Λ →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂))‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨T, D, K, hT1, hD, hK, hmain⟩ :=
    integral_norm_sq_sub_le_of_noisy_farField_unif hk hρ L M hΛ
  have hCtot : 0 ≤ rateCtot hk hρ M Λ D K := by
    have := Real.pi_pos; unfold rateCtot; positivity
  have hℓs := rateLogThreshold_pos hk hρ M Λ T
  have hγ := rateGamma_pos hk hρ
  refine ⟨rateCtot hk hρ M Λ D K * rateGamma k ρ ^ (-(2 / 11 : ℝ)) * 2 ^ (1 / 22 : ℝ) / k ^ 4,
    Real.exp (-rateLogThreshold hk hρ M Λ T), by positivity, Real.exp_pos _,
    (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero,
    fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hδ hδ₀ hdata => ?_⟩
  have hℓ : rateLogThreshold hk hρ M Λ T ≤ Real.log δ⁻¹ := by
    have := Real.log_le_log hδ hδ₀
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  obtain ⟨τ, hτT, hβ, hτr⟩ := exists_cgo_parameter hk hρ M.2 hΛ hδ hℓ
  have hβ0 := unifPairingBound2D_nonneg hk ρ hρ M.2 hΛ
    (mul_nonneg (norm_nonneg (oneLp (ρ + 1 + 2))) (cgoSize_nonneg (ρ + 1 + 2) τ))
    (cgoSize_nonneg (ρ + 1 + 2) τ) δ
  have hm := hmain η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hdata τ hτT
  have hfin := le_rpow_of_main_ineq (hT1.trans hτT) hK hβ0
    (by positivity : (0 : ℝ) < 2 * (3 * (ρ + 1 + 2)) ^ 2) (by simpa only [mul_assoc] using hβ) hm
  have hk4 : 0 < k ^ 4 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hk4, mul_comm]
  calc k ^ 4 * ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ rateCtot hk hρ M Λ D K * τ ^ (-(2 / 11 : ℝ)) := hfin
    _ ≤ rateCtot hk hρ M Λ D K * (rateGamma k ρ ^ (-(2 / 11 : ℝ)) * (2 ^ (1 / 22 : ℝ) *
        (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)))) := mul_le_mul_of_nonneg_left hτr hCtot
    _ = _ := by ring

end Rate

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D
