/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
public import MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D

/-!
# 2D noisy plane-wave stability: the assembly (AB4 rung R5)

Rungs R1 (`NoisyPlaneWaveStability2D`) and R3 (`NoisyDualRungeDisc2D`) bound the CGO pairing
`∫_{D_ρ} (η₁ - η₂) v₁ v₂` of any two weak solutions by noisy plane-wave far-field data, through an
explicit modulus that depends on the test solutions only through their `L¹(D_{ρ+1})` and
`L²(D_ρ)` sizes. Rung R4 (`BukhgeimQuantitativeStationaryPhase2D`, with the uniform constants of
`BukhgeimUniformConstants2D`) turns small CGO pairings at every centre into a small `L²` norm of
the potential difference. This file joins them.

* `dualRungeModulus2D_mono'`: the R3 modulus is monotone in the noise level, the source mass and
  the test-solution mass.
* `unifPairingBound2D`: the R1+R3 pairing bound with every contrast-dependent quantity replaced by
  an a priori bound: `M` for `|ηⱼ|`, `Λ` for the resolvent norms `‖(1 - V_k ηⱼ)⁻¹‖`, `W₁, W₂` for
  the test-solution masses; `noisyPairingBound_le_unif` and `tendsto_unifPairingBound2D`.
* **CGO size bound** (`eLpNorm_cgo_le`, `integral_norm_cgo_le`): a Bukhgeim CGO
  `e^{τ(z-z₀)²}(1 + r)` on `D_R` with `‖S_τ‖ ≤ 1/2` and centre `|z₀| ≤ 2R` has
  `‖u‖_{L²(D_R)} ≤ cgoSize R τ = e^{9R²|τ|} · 2|D_R|^{1/2}` and
  `‖u‖_{L¹(D_R)} ≤ |D_R|^{1/2} cgoSize R τ`.
* **`integral_norm_sq_sub_le_of_noisy_farField_unif`**: for the class of passive Lipschitz
  contrasts on `D_ρ` with `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M` and resolvent norms `≤ Λ`, there are `T, D, K`
  depending only on `k, ρ, L, M` such that plane-wave far fields within `δ` on `S¹ × S¹` give, for
  every `τ ≥ T`,

    `k⁴ ‖η₁ - η₂‖²_{L²} ≤ 8 R² ((2τ/π)(k² β(τ, δ) + D τ^{-12/11}))² + K/√τ`,   `R = ρ + 3`,

  with `β(τ, δ) = unifPairingBound2D … (|D_R|^{1/2} cgoSize R τ) (cgoSize R τ) δ → 0` as `δ → 0`.
* **`exists_noise_level_unif`**: hence a modulus of continuity uniform over the class: for every
  `ε > 0` there is `δ₀ > 0` such that far fields within `δ₀` force `‖η₁ - η₂‖²_{L²} ≤ ε`.

## Scope

This is conditional stability with a modulus uniform over the a priori class; it is not yet the
explicit `(log 1/δ)^{-θ}` rate. The rate needs the `δ`-dependence of `dualRungeModulus2D` after
choosing the spectral cut `K(δ)`, balanced against the CGO growth `e^{9R²τ}` here; that is the
remaining arithmetic step. The resolvent bound `Λ` is an a priori hypothesis of the class (the 2D
analogue of the explicit 3D bound `ExplicitResolventBound3D` is not in the repository).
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

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

/-! ### Monotonicity of the R3 modulus -/

section Modulus
variable {k : ℝ} (hk : 0 < k)

include hk in
theorem shellBound2D_mono_eps (R d : ℝ) {ε ε' S : ℝ} (hε : 0 ≤ ε) (hεε : ε ≤ ε') (hS : 0 ≤ S)
    {K : ℝ} (hK : k / Real.pi ≤ K) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁) :
    shellBound2D k R d ε S K (stripWidth2D k K) I₁ I₂ ≤
      shellBound2D k R d ε' S K (stripWidth2D k K) I₁ I₂ := by
  obtain ⟨hτ, hLτ, -⟩ := stripWidth2D_spec hk hK
  have hq : 0 ≤ 1 - Real.log (1 + 4 * Real.pi * K / k) / stripWidth2D k K := by
    rw [sub_nonneg, div_le_one hτ]; exact hLτ
  have h1 := Real.rpow_le_rpow hε hεε hq
  unfold shellBound2D
  gcongr

include hk in
theorem dualRungeTerm2D_mono' (R d : ℝ) {M₁ M₂ S S' Cw Cw' ε ε' : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hSS : S ≤ S') (hCw : 0 ≤ Cw) (hCC : Cw ≤ Cw') (hε : 0 ≤ ε)
    (hεε : ε ≤ ε') {K : ℝ} (hK : k / Real.pi ≤ K) :
    dualRungeTerm2D k R d M₁ M₂ S Cw ε K ≤ dualRungeTerm2D k R d M₁ M₂ S' Cw' ε' K := by
  have hε' : 0 ≤ ε' := hε.trans hεε
  have hS' : 0 ≤ S' := hS.trans hSS
  have a1 := shellBound2D_mono hk R d hε hS hSS hK (gradientIntegral2D_nonneg hk.le d)
    (gradientIntegral2D_nonneg hk.le (d / 2))
  have a2 := shellBound2D_mono_eps hk R d hε hεε hS' hK (gradientIntegral2D_nonneg hk.le d)
    (I₂ := gradientIntegral2D k (d / 2))
  have b1 := shellBound2D_mono hk R d hε hS hSS hK (valueIntegral2D_nonneg k d)
    (valueIntegral2D_nonneg k (d / 2))
  have b2 := shellBound2D_mono_eps hk R d hε hεε hS' hK (valueIntegral2D_nonneg k d)
    (I₂ := valueIntegral2D k (d / 2))
  have n3 := shellBound2D_nonneg (k := k) R d hε' hS' K (stripWidth2D k K)
    (gradientIntegral2D_nonneg hk.le d) (gradientIntegral2D_nonneg hk.le (d / 2))
  have n4 := shellBound2D_nonneg (k := k) R d hε' hS' K (stripWidth2D k K)
    (valueIntegral2D_nonneg k d) (valueIntegral2D_nonneg k (d / 2))
  unfold dualRungeTerm2D
  refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity))
    (mul_le_mul_of_nonneg_right (b1.trans b2) hM₂)) hCC hCw
    (add_nonneg (mul_nonneg (by positivity) n3) (mul_nonneg n4 hM₂))

include hk in
/-- **The R3 modulus is monotone** in the source mass `S`, the test-solution mass `Cw` and the
noise level `|ε|`. -/
theorem dualRungeModulus2D_mono' (R d : ℝ) {M₁ M₂ S S' Cw Cw' ε ε' : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hSS : S ≤ S') (hCw : 0 ≤ Cw) (hCC : Cw ≤ Cw')
    (hεε : |ε| ≤ |ε'|) :
    dualRungeModulus2D k R d M₁ M₂ S Cw ε ≤ dualRungeModulus2D k R d M₁ M₂ S' Cw' ε' := by
  have : Nonempty {K : ℝ // k / Real.pi ≤ K} := ⟨⟨k / Real.pi, le_rfl⟩⟩
  refine le_ciInf fun K => ?_
  exact (dualRungeModulus2D_le hk R d hM₁ hM₂ hS hCw ε K.2).trans
    (dualRungeTerm2D_mono' hk R d hM₁ hM₂ hS hSS hCw hCC (abs_nonneg ε) hεε K.2)

end Modulus

/-! ### The R1 + R3 pairing bound over an a priori class -/

section Bound
variable {k : ℝ} (hk : 0 < k)

/-- The source-mass constant of R3 with the resolvent norm replaced by an a priori bound `Λ`:
`‖1‖_{L²(X)} (1 + M Λ ‖V_k 1‖)`. -/
def unifSourceMass2D (ρ M Λ : ℝ) : ℝ :=
  ‖RungeDensity2D.oneLp (ballX_subset ρ)‖ * (1 + M * Λ *
    ‖lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (RungeDensity2D.oneLp (ballX_subset ρ))‖)

theorem unifSourceMass2D_nonneg (ρ : ℝ) {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ unifSourceMass2D hk ρ M Λ := by
  unfold unifSourceMass2D; positivity

/-- **The uniform R1 + R3 pairing bound**: `noisyPairingBound` with `‖(1 - V_k ηⱼ)⁻¹‖ ≤ Λ`,
`|ηⱼ| ≤ M`, test-solution `L¹(D_{ρ+1})` masses `≤ W₁` and `L²(D_ρ)` size `≤ W₂`. -/
def unifPairingBound2D (ρ : ℝ) (hρ : 0 < ρ) (M Λ W₁ W₂ δ : ℝ) : ℝ :=
  dualRungeModulus2D k ρ (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ)
    (unifSourceMass2D hk ρ M Λ * (2 * M * W₂)) W₁
    (dualRungeModulus2D k ρ (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ)
      (unifSourceMass2D hk ρ M Λ *
        (2 * M * (Λ * (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ)))) W₁
      (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2))

theorem unifPairingBound2D_nonneg (ρ : ℝ) (hρ : 0 < ρ) {M Λ W₁ W₂ : ℝ} (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (δ : ℝ) :
    0 ≤ unifPairingBound2D hk ρ hρ M Λ W₁ W₂ δ :=
  dualRungeModulus2D_nonneg hk ρ (1 / 4) (shellM₁2D_nonneg hρ) (shellM₂2D_nonneg hρ)
    (mul_nonneg (unifSourceMass2D_nonneg hk ρ hM hΛ) (by positivity)) hW₁ _

include hk in
/-- `noisyPairingBound` is at most the uniform bound. -/
theorem noisyPairingBound_le_unif (ρ : ℝ) (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ} {M Λ W₁ W₂ : ℝ}
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hΛ₁ : ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₁))‖ ≤ Λ)
    (hΛ₂ : ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₂))‖ ≤ Λ)
    {ι₁ ι₂ : Type*} (v₁ : ι₁ → ℂ → ℂ) (v₂ : ι₂ → ℂ → ℂ) (i : ι₁) (j : ι₂)
    (h₁ : ∫ z, ‖v₁ i z‖ ∂μD (ρ + 1) ≤ W₁) (h₂ : ∫ z, ‖v₂ j z‖ ∂μD (ρ + 1) ≤ W₁)
    (h₃ : (eLpNorm (fun x => v₁ i (toR2.symm x)) 2 (volX (ballX ρ))).toReal ≤ W₂) (δ : ℝ) :
    noisyPairingBound hk ρ hρ η₁ η₂ M v₁ v₂ i j δ ≤
      unifPairingBound2D hk ρ hρ M Λ W₁ W₂ δ := by
  have hM₁ := shellM₁2D_nonneg hρ
  have hM₂ := shellM₂2D_nonneg hρ
  have hX0 : 0 ≤ (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ) := by positivity
  have hS : ∀ {η : ℂ → ℂ}, ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η))‖ ≤ Λ →
      sourceMassConst2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η) M ≤
        unifSourceMass2D hk ρ M Λ := fun hη => by
    unfold sourceMassConst2D unifSourceMass2D
    gcongr
  have hSn : ∀ (η : ℂ → ℂ),
      0 ≤ sourceMassConst2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η) M :=
    fun η => sourceMassConst2D_nonneg hk _ _ _ hM
  have hU0 := unifSourceMass2D_nonneg hk ρ hM hΛ
  have hC₁ : 0 ≤ ∫ z, ‖v₁ i z‖ ∂μD (ρ + 1) := integral_nonneg fun _ => norm_nonneg _
  have hC₂ : 0 ≤ ∫ z, ‖v₂ j z‖ ∂μD (ρ + 1) := integral_nonneg fun _ => norm_nonneg _
  have hE0 : 0 ≤ (eLpNorm (fun x => v₁ i (toR2.symm x)) 2 (volX (ballX ρ))).toReal :=
    ENNReal.toReal_nonneg
  have hI0 : 0 ≤ ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₂))‖ := norm_nonneg _
  unfold noisyPairingBound noisyDualRungeModulus2D unifPairingBound2D
  refine dualRungeModulus2D_mono' hk ρ (1 / 4) hM₁ hM₂
    (mul_nonneg (hSn η₂) (abs_nonneg _)) ?_ hC₂ h₂ ?_
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (hS hΛ₂) (by gcongr) (by positivity) hU0
  · rw [abs_of_nonneg (dualRungeModulus2D_nonneg hk ρ (1 / 4) hM₁ hM₂
      (mul_nonneg (hSn η₁) (abs_nonneg _)) hC₁ _),
      abs_of_nonneg (dualRungeModulus2D_nonneg hk ρ (1 / 4) hM₁ hM₂
      (mul_nonneg hU0 (by positivity)) (hC₁.trans h₁) _)]
    refine dualRungeModulus2D_mono' hk ρ (1 / 4) hM₁ hM₂
      (mul_nonneg (hSn η₁) (abs_nonneg _)) ?_ hC₁ h₁ le_rfl
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (hS hΛ₁) (by gcongr) (by positivity) hU0

include hk in
/-- **The uniform pairing bound tends to `0` with the noise level**, for fixed masses. -/
theorem tendsto_unifPairingBound2D (ρ : ℝ) (hρ : 0 < ρ) {M Λ W₁ W₂ : ℝ} (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) :
    Tendsto (fun δ => unifPairingBound2D hk ρ hρ M Λ W₁ W₂ δ) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun δ : ℝ => Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) := by fun_prop
    simpa using h.tendsto 0
  have hU0 := unifSourceMass2D_nonneg hk ρ hM hΛ
  have h1 := (tendsto_dualRungeModulus2D hk ρ (by norm_num : (0 : ℝ) < 1 / 4)
    (shellM₁2D_nonneg hρ) (shellM₂2D_nonneg hρ)
    (mul_nonneg hU0 (by positivity : 0 ≤ 2 * M * (Λ *
      (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ)))) hW₁).comp hc
  exact (tendsto_dualRungeModulus2D hk ρ (by norm_num : (0 : ℝ) < 1 / 4)
    (shellM₁2D_nonneg hρ) (shellM₂2D_nonneg hρ)
    (mul_nonneg hU0 (by positivity : 0 ≤ 2 * M * W₂)) hW₁).comp h1

end Bound

/-! ### Size of the Bukhgeim CGO solutions -/

section CGOSize

/-- `|e^{τ(z - z₀)²}| ≤ e^{|τ| c²}` when `|z - z₀| ≤ c`. -/
theorem norm_cgoExp_le (τ : ℝ) {c : ℝ} {z₀ z : ℂ} (hz : ‖z - z₀‖ ≤ c) :
    ‖cgoExp z₀ τ z‖ ≤ Real.exp (|τ| * c ^ 2) := by
  unfold cgoExp
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (abs_nonneg τ)

/-- A remainder of a contraction `‖S‖ ≤ 1/2` has `‖r‖ ≤ ‖1‖`. -/
theorem norm_le_norm_oneLp_of_contraction {R : ℝ} {S : Lp ℂ 2 (μD R) →L[ℂ] Lp ℂ 2 (μD R)}
    (hS : ‖S‖ ≤ 1 / 2) {r : Lp ℂ 2 (μD R)} (hr : r = S (oneLp R + r)) :
    ‖r‖ ≤ ‖oneLp R‖ := by
  have h := norm_le_two_mul_of_eq_apply_add hS hr
  have h2 : ‖S (oneLp R)‖ ≤ 1 / 2 * ‖oneLp R‖ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  linarith

/-- The CGO size `e^{9R²|τ|} · 2 ‖1‖_{L²(D_R)}`. -/
def cgoSize (R τ : ℝ) : ℝ := Real.exp (|τ| * (3 * R) ^ 2) * (2 * ‖oneLp R‖)

theorem cgoSize_nonneg (R τ : ℝ) : 0 ≤ cgoSize R τ := by
  unfold cgoSize; positivity

/-- **CGO size bound in `L²(D_R)`**: for a centre with `|z₀| ≤ 2R` and a remainder with
`‖r‖ ≤ ‖1‖`, `‖e^{τ(z-z₀)²}(1 + r)‖_{L²(D_R)} ≤ cgoSize R τ`. -/
theorem eLpNorm_cgo_le {R : ℝ} (τ : ℝ) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 2 * R)
    (r : Lp ℂ 2 (μD R)) (hr : ‖r‖ ≤ ‖oneLp R‖) :
    eLpNorm (fun z => cgoExp z₀ τ z * (1 + r z)) 2 (μD R) ≤ ENNReal.ofReal (cgoSize R τ) := by
  have hae : ∀ᵐ z ∂μD R, ‖cgoExp z₀ τ z * (1 + r z)‖ ≤
      Real.exp (|τ| * (3 * R) ^ 2) * ‖((oneLp R + r : Lp ℂ 2 (μD R)) : ℂ → ℂ) z‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (disc R)),
      Lp.coeFn_add (oneLp R) r, oneLp_ae_eq R] with z hz hadd h1
    rw [norm_mul, hadd, Pi.add_apply, h1]
    refine mul_le_mul_of_nonneg_right (norm_cgoExp_le τ ?_) (norm_nonneg _)
    have : ‖z‖ < R := by simpa using hz
    calc ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le _ _
      _ ≤ 3 * R := by linarith
  have hmeas : AEStronglyMeasurable (fun z => cgoExp z₀ τ z * (1 + r z)) (μD R) :=
    (contDiff_cgoExp z₀ τ).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable r))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hae 2).trans ?_
  have hL : eLpNorm (((oneLp R + r : Lp ℂ 2 (μD R)) : ℂ → ℂ)) 2 (μD R) =
      ENNReal.ofReal ‖oneLp R + r‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [hL, ← ENNReal.ofReal_mul (Real.exp_pos _).le, cgoSize]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  linarith [norm_add_le (oneLp R) r]

/-- `∫_{D_R} |f| ≤ ‖1‖_{L²(D_R)} ‖f‖_{L²(D_R)}` (Cauchy–Schwarz). -/
theorem integral_norm_le_mul_eLpNorm {R : ℝ} {f : ℂ → ℂ} (hf : MemLp f 2 (μD R)) :
    ∫ z, ‖f z‖ ∂μD R ≤ ‖oneLp R‖ * (eLpNorm f 2 (μD R)).toReal := by
  set a : ℂ → ℂ := fun z => ((‖f z‖ : ℝ) : ℂ) with ha_def
  have ham : AEStronglyMeasurable a (μD R) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  have hna : ∀ z, ‖a z‖ = ‖f z‖ := fun z => by simp [a]
  have ha : MemLp a 2 (μD R) := hf.of_le ham (Eventually.of_forall fun z => (hna z).le)
  have h := norm_integral_mul_le ha (Lp.memLp (oneLp R))
  have e1 : ∫ z, a z * (oneLp R : ℂ → ℂ) z ∂μD R = ((∫ z, ‖f z‖ ∂μD R : ℝ) : ℂ) := by
    rw [show ∫ z, a z * (oneLp R : ℂ → ℂ) z ∂μD R = ∫ z, a z ∂μD R from
      integral_congr_ae (by filter_upwards [oneLp_ae_eq R] with z hz; rw [hz, mul_one])]
    exact integral_ofReal
  have e2 : eLpNorm a 2 (μD R) = eLpNorm f 2 (μD R) :=
    eLpNorm_congr_norm_ae ham hf.aestronglyMeasurable (Eventually.of_forall hna)
  rw [e1, e2, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ← Lp.norm_def] at h
  linarith

/-- **CGO size bound in `L¹(D_r)`, `r ≤ R`**. -/
theorem integral_norm_cgo_le {r R : ℝ} (hrR : r ≤ R) (τ : ℝ) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 2 * R)
    (q : Lp ℂ 2 (μD R)) (hq : ‖q‖ ≤ ‖oneLp R‖)
    (hm : MemLp (fun z => cgoExp z₀ τ z * (1 + q z)) 2 (μD R)) :
    ∫ z, ‖cgoExp z₀ τ z * (1 + q z)‖ ∂μD r ≤ ‖oneLp R‖ * cgoSize R τ := by
  have hle : μD r ≤ μD R := Measure.restrict_mono (Metric.ball_subset_ball hrR) le_rfl
  refine (integral_mono_measure hle (Eventually.of_forall fun _ => norm_nonneg _)
    (hm.integrable one_le_two).norm).trans ?_
  refine (integral_norm_le_mul_eLpNorm hm).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ENNReal.toReal_le_of_le_ofReal (cgoSize_nonneg R τ) (eLpNorm_cgo_le τ hz₀ q hq)

/-- Reading a function on `D_R` in `ℝ²` over `closedBall 0 ρ`, `ρ < R`, does not increase its
`L²` norm. -/
theorem eLpNorm_comp_toR2_le {ρ R : ℝ} (hρR : ρ < R) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (μD R)) :
    eLpNorm (fun x => f (toR2.symm x)) 2 (volX (ballX ρ)) ≤ eLpNorm f 2 (μD R) := by
  have hmp := (toR2.symm.measurePreserving).restrict_preimage
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).measurableSet
  have h := eLpNorm_comp_measurePreserving (p := 2) hf hmp
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl))
    (le_of_eq h)
  have hx' : ‖x‖ ≤ ρ := by simpa [ballX] using hx
  change toR2.symm x ∈ Metric.ball (0 : ℂ) R
  rw [Metric.mem_ball, dist_zero_right, norm_toR2_symm]
  linarith

end CGOSize

/-! ### The cut potentials of an a priori class -/

section CutPot
variable {ρ : ℝ}

/-- A product of bounded Lipschitz functions is Lipschitz, with the explicit constant
`A C_g + C_f B`. -/
theorem lipschitzWith_mul_of_bounds {f g : ℂ → ℂ} {Cf Cg : ℝ≥0} (hf : LipschitzWith Cf f)
    (hg : LipschitzWith Cg g) {A B : ℝ≥0} (hA : ∀ z, ‖f z‖ ≤ A) (hB : ∀ z, ‖g z‖ ≤ B) :
    LipschitzWith (A * Cg + Cf * B) (fun z => f z * g z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mul]
  have h1 := mul_le_mul (hA x) (hg.dist_le_mul x y) dist_nonneg A.2
  have h2 := mul_le_mul (hf.dist_le_mul x y) (hB y) (norm_nonneg _)
    (mul_nonneg Cf.2 dist_nonneg)
  nlinarith

/-- The sup bound `k² (1 + M)` of the cut potentials `χ k² (1 + η)`, `|η| ≤ M`. -/
def cutPotBound (k : ℝ) (M : ℝ≥0) : ℝ≥0 := ‖(k : ℂ) ^ 2‖₊ * (1 + M)

theorem norm_cutoff_le (hρ : 0 < ρ) (z : ℂ) : ‖((cutoff ρ hρ z : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg ((cutoff ρ hρ).nonneg)]
  exact (cutoff ρ hρ).le_one

theorem norm_helmholtzPot_le (k : ℝ) {η : ℂ → ℂ} {M : ℝ≥0} (hM : ∀ z, ‖η z‖ ≤ M) (z : ℂ) :
    ‖helmholtzPot k η z‖ ≤ cutPotBound k M := by
  rw [helmholtzPot, norm_mul, cutPotBound, NNReal.coe_mul, coe_nnNorm, NNReal.coe_add,
    NNReal.coe_one]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simpa using hM z))
    (norm_nonneg _)

theorem norm_cutPot_le (hρ : 0 < ρ) (k : ℝ) {η : ℂ → ℂ} {M : ℝ≥0} (hM : ∀ z, ‖η z‖ ≤ M)
    (z : ℂ) : ‖cutPot ρ hρ k η z‖ ≤ cutPotBound k M := by
  rw [cutPot, norm_mul]
  calc ‖((cutoff ρ hρ z : ℝ) : ℂ)‖ * ‖helmholtzPot k η z‖ ≤ 1 * (cutPotBound k M : ℝ) :=
        mul_le_mul (norm_cutoff_le hρ z) (norm_helmholtzPot_le k hM z) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **The cut potentials of the class `Lip η ≤ L`, `|η| ≤ M` lie in one `IsLipB` class** on
`D_{ρ+2}`, with constants depending on `k, L, M` and the cut-off only. -/
theorem isLipB_cutPot (hρ : 0 < ρ) (k : ℝ) {Cχ : ℝ≥0}
    (hCχ : LipschitzWith Cχ (fun z => ((cutoff ρ hρ z : ℝ) : ℂ))) {η : ℂ → ℂ} {L M : ℝ≥0}
    (h : IsLipc ρ η) (hL : LipschitzWith L η) (hM : ∀ z, ‖η z‖ ≤ M) :
    IsLipB (ρ + 2) (1 * (‖(k : ℂ) ^ 2‖₊ * L) + Cχ * cutPotBound k M) (cutPotBound k M)
      (cutPot ρ hρ k η) :=
  ⟨lipschitzWith_mul_of_bounds hCχ (lipschitzWith_helmholtzPot k hL)
      (fun z => by simpa using norm_cutoff_le hρ z) (norm_helmholtzPot_le k hM),
    norm_cutPot_le hρ k hM, (isLipc_cutPot hρ k h).tsupport_subset⟩

theorem exists_lipschitzWith_cutoff (hρ : 0 < ρ) :
    ∃ Cχ : ℝ≥0, LipschitzWith Cχ (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) := by
  have hχ : HasCompactSupport (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) :=
    HasCompactSupport.comp_left (g := Complex.ofReal) (cutoff ρ hρ).hasCompactSupport
      Complex.ofReal_zero
  have hχd : ContDiff ℝ 1 (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (cutoff ρ hρ).contDiff
  exact hχd.lipschitzWith_of_hasCompactSupport hχ one_ne_zero

end CutPot

/-! ### Assembly -/

section Assembly
variable {k ρ : ℝ} (hk : 0 < k)

/-- A function vanishing off `D_ρ`: its integral over `ℂ` is its integral over `closedBall 0 ρ`
read through `toR2`. -/
theorem integral_ballX_eq {f : ℂ → ℂ} (hf : ∀ z, z ∉ disc ρ → f z = 0) :
    ∫ x in ballX ρ, f (toR2.symm x) = ∫ z, f z := by
  rw [← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : toR2 z ∈ ballX ρ
  · simp only [Set.indicator_of_mem hz, LinearIsometryEquiv.symm_apply_apply]
  · have hz' : z ∉ disc ρ := fun h => hz (by
      rw [Metric.mem_ball, dist_zero_right] at h
      rw [ballX, Metric.mem_closedBall, dist_zero_right, norm_toR2]
      exact h.le)
    simp only [Set.indicator_of_notMem hz, hf z hz']

include hk in
/-- **2D noisy plane-wave stability, uniform inequality (rung AB4-R5).** Fix `k > 0`, `ρ > 0`
and an a priori class: Lipschitz contrasts `η` with compact support in `D_ρ`, `Lip η ≤ L`,
`|η| ≤ M`, passive (`Im η ≥ 0`), with `‖(1 - V_k η)⁻¹‖ ≤ Λ`. There are `T ≥ 1`, `D, K ≥ 0`,
depending only on `k, ρ, L, M`, such that for all `η₁, η₂` in the class whose plane-wave far
fields differ by at most `δ` on `S¹ × S¹`, and every `τ ≥ T`,
`k⁴ ‖η₁ - η₂‖²_{L²} ≤ 8 R² ((2τ/π)(k² β + D τ^{-12/11}))² + K/√τ`, `R = ρ + 3`, where
`β = unifPairingBound2D … (‖1‖ cgoSize R τ) (cgoSize R τ) δ` tends to `0` with `δ` for each `τ`.
Route: Bukhgeim CGOs on `D_R` for the cut potentials (R4 with uniform constants), restricted to
`D_{ρ+1}` they are weak solutions, so R1 + R3 bound their pairing by `β` (CGO sizes from
`eLpNorm_cgo_le`). -/
theorem integral_norm_sq_sub_le_of_noisy_farField_unif (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ T D K : ℝ, 1 ≤ T ∧ 0 ≤ D ∧ 0 ≤ K ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁))‖ ≤ Λ →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂))‖ ≤ Λ →
      ∀ δ : ℝ, (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∀ τ : ℝ, T ≤ τ →
        k ^ 4 * ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
          8 * (ρ + 1 + 2) ^ 2 * (2 * τ / Real.pi * (k ^ 2 * unifPairingBound2D hk ρ hρ M Λ
              (‖oneLp (ρ + 1 + 2)‖ * cgoSize (ρ + 1 + 2) τ) (cgoSize (ρ + 1 + 2) τ) δ +
            D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 + K / √τ := by
  have hρ1 : 0 < ρ + 1 := by linarith
  set R : ℝ := ρ + 1 + 2 with hRdef
  have hR : 0 < R := by linarith
  have hρR : ρ + 1 ≤ R := by linarith
  obtain ⟨Cχ, hCχ⟩ := exists_lipschitzWith_cutoff hρ1
  set Cv : ℝ≥0 := 1 * (‖(k : ℂ) ^ 2‖₊ * L) + Cχ * cutPotBound k M with hCvdef
  set Mv : ℝ≥0 := cutPotBound k M with hMvdef
  obtain ⟨T, hT1, hT, hmain⟩ := exists_integral_norm_sq_le_of_pairing_unif hR Cv Mv
  refine ⟨T, pairConst R Cv Mv, 64 * Real.pi * R ^ 3 * ((Cv + Cv : ℝ≥0) : ℝ) ^ 2 /
    √(2 / Real.pi), hT1, pairConst_nonneg hR.le Cv Mv.2, by positivity,
    fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hdata τ hτ => ?_⟩
  set V₁ : ℂ → ℂ := cutPot (ρ + 1) hρ1 k η₁ with hV₁def
  set V₂ : ℂ → ℂ := cutPot (ρ + 1) hρ1 k η₂ with hV₂def
  have hB₁ : IsLipB R Cv Mv V₁ := isLipB_cutPot hρ1 k hCχ (isLipc_mono h₁ (by linarith)) hL₁ hM₁
  have hB₂ : IsLipB R Cv Mv V₂ := isLipB_cutPot hρ1 k hCχ (isLipc_mono h₂ (by linarith)) hL₂ hM₂
  have hV₁ : Measurable V₁ := hB₁.lipschitz.continuous.measurable
  have hMv₁ : ∀ z, ‖V₁ z‖ ≤ Mv := hB₁.bound
  have hW : Measurable (fun z => conj (V₂ z)) :=
    (Complex.continuous_conj.comp hB₂.lipschitz.continuous).measurable
  have hMW : ∀ z, ‖conj (V₂ z)‖ ≤ Mv := fun z => by rw [Complex.norm_conj]; exact hB₂.bound z
  have hdiff : ∀ z, V₁ z - V₂ z = ((k : ℂ) ^ 2) * (η₁ z - η₂ z) := fun z => by
    by_cases hz : z ∈ disc (ρ + 1)
    · rw [hV₁def, hV₂def, cutPot_eq hρ1 k η₁ hz, cutPot_eq hρ1 k η₂ hz, helmholtzPot,
        helmholtzPot]; ring
    · have hz' : z ∉ disc ρ := fun h => hz (Metric.ball_subset_ball (by linarith) h)
      simp [hV₁def, hV₂def, cutPot, helmholtzPot, isLipc_eq_zero h₁ hz', isLipc_eq_zero h₂ hz']
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos (hT1.trans hτ)
  have hτa : T ≤ |τ| := by rw [abs_of_pos hτ0]; exact hτ
  have hτa' : T ≤ |-τ| := by rw [abs_neg]; exact hτa
  have hM₁' : ∀ z, ‖η₁ z‖ ≤ (M : ℝ) := hM₁
  have hM₂' : ∀ z, ‖η₂ z‖ ≤ (M : ℝ) := hM₂
  -- the test-solution families: all Bukhgeim CGOs on `D_R`
  let ι₁ := {p : ℂ × ℝ × Lp ℂ 2 (μD R) // p.2.2 = cgoOp hV₁ hMv₁ R p.1 p.2.1 (oneLp R + p.2.2)}
  let ι₂ := {p : ℂ × ℝ × Lp ℂ 2 (μD R) // p.2.2 = cgoOp hW hMW R p.1 p.2.1 (oneLp R + p.2.2)}
  let v₁ : ι₁ → ℂ → ℂ := fun i z => cgoExp i.1.1 i.1.2.1 z * (1 + i.1.2.2 z)
  let v₂ : ι₂ → ℂ → ℂ := fun j z => conj (cgoExp j.1.1 j.1.2.1 z * (1 + j.1.2.2 z))
  have hv₁R : ∀ i : ι₁, IsWeakSol R V₁ (v₁ i) := fun i =>
    isWeakSol_cgoExp hV₁ hMv₁ i.1.1 i.1.2.1 i.2
  have hw₂R : ∀ j : ι₂, IsWeakSol R (fun z => conj (V₂ z))
      (fun z => cgoExp j.1.1 j.1.2.1 z * (1 + j.1.2.2 z)) := fun j =>
    isWeakSol_cgoExp hW hMW j.1.1 j.1.2.1 j.2
  have hv₁ : ∀ i : ι₁, IsWeakSol (ρ + 1) (helmholtzPot k η₁) (v₁ i) := fun i =>
    isWeakSol_restrict hρR (hv₁R i) fun z hz => cutPot_eq hρ1 k η₁ hz
  have hv₂ : ∀ j : ι₂, IsWeakSol (ρ + 1) (helmholtzPot k η₂) (v₂ j) := fun j =>
    isWeakSol_restrict hρR (isWeakSol_conj (hw₂R j)) fun z hz => cutPot_eq hρ1 k η₂ hz
  set W₁ : ℝ := ‖oneLp R‖ * cgoSize R τ with hW₁def
  set W₂ : ℝ := cgoSize R τ with hW₂def
  set β : ℝ := unifPairingBound2D hk ρ hρ M Λ W₁ W₂ δ with hβdef
  have key := hmain V₁ V₂ hB₁ hB₂ hV₁ hMv₁ hW hMW τ hτ ((k : ℝ) ^ 2 * β) fun z₀ hre him => by
    have hz₀ : ‖z₀‖ ≤ 2 * R := by
      have := Complex.norm_le_abs_re_add_abs_im z₀
      linarith
    obtain ⟨hS₁, ⟨r₁, hr₁⟩, -⟩ := remainder_decay_unif hR hT1 hT hV₁ hMv₁ hB₁ hτa z₀
    obtain ⟨hS₂, ⟨r₂, hr₂⟩, -⟩ := remainder_decay_unif hR hT1 hT hW hMW hB₂.conj hτa' z₀
    refine ⟨r₁, r₂, hr₁, hr₂, ?_⟩
    set i : ι₁ := ⟨(z₀, τ, r₁), hr₁⟩ with hidef
    set j : ι₂ := ⟨(z₀, -τ, r₂), hr₂⟩ with hjdef
    have hq₁ := norm_le_norm_oneLp_of_contraction hS₁ hr₁
    have hq₂ := norm_le_norm_oneLp_of_contraction hS₂ hr₂
    have hs₁ : ∫ z, ‖v₁ i z‖ ∂μD (ρ + 1) ≤ W₁ :=
      integral_norm_cgo_le hρR τ hz₀ r₁ hq₁ (hv₁R i).1
    have hs₂ : ∫ z, ‖v₂ j z‖ ∂μD (ρ + 1) ≤ W₁ := by
      have h := integral_norm_cgo_le hρR (-τ) hz₀ r₂ hq₂ (hw₂R j).1
      have e : cgoSize R (-τ) = cgoSize R τ := by simp [cgoSize]
      rw [e] at h
      refine le_trans (le_of_eq ?_) h
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change ‖conj (cgoExp z₀ (-τ) z * (1 + r₂ z))‖ = _
      rw [Complex.norm_conj]
    have hs₃ : (eLpNorm (fun x => v₁ i (toR2.symm x)) 2 (volX (ballX ρ))).toReal ≤ W₂ := by
      refine ENNReal.toReal_le_of_le_ofReal (cgoSize_nonneg R τ) ?_
      exact (eLpNorm_comp_toR2_le (by linarith) (hv₁R i).1.aestronglyMeasurable).trans
        (eLpNorm_cgo_le τ hz₀ r₁ hq₁)
    have hb := (norm_integral_sub_mul_mul_le_of_noisy_farField_weakSol hk hρ
      (isBddc_of_isLipc h₁) (isBddc_of_isLipc h₂) hp₁ hp₂ hM₁' hM₂' hdata v₁ v₂ hv₁ hv₂ i j).trans
      (noisyPairingBound_le_unif hk ρ hρ M.2 hΛ hΛ₁ hΛ₂ v₁ v₂ i j hs₁ hs₂ hs₃ δ)
    -- the R4 pairing is `k²` times the R3 pairing
    have hpt : ∀ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) =
        (k : ℂ) ^ 2 * ((η₁ z - η₂ z) * v₁ i z * v₂ j z) := fun z => by
      rw [hdiff, mul_assoc, ← cgoExp_mul_conj_cgoExp z₀ τ z (r₁ z) (r₂ z)]
      simp only [v₁, v₂, i, j]
      ring
    have hvan : ∀ z, z ∉ disc ρ → (η₁ z - η₂ z) * v₁ i z * v₂ j z = 0 := fun z hz => by
      rw [isLipc_eq_zero h₁ hz, isLipc_eq_zero h₂ hz]; ring
    have hvanR : ∀ z, z ∉ disc R → (k : ℂ) ^ 2 * ((η₁ z - η₂ z) * v₁ i z * v₂ j z) = 0 :=
      fun z hz => by
        rw [hvan z fun h => hz (Metric.ball_subset_ball (by linarith) h), mul_zero]
    simp_rw [hpt]
    rw [integral_μD_eq_integral hvanR, integral_const_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hk.le, ← integral_ballX_eq hvan]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hL2 : ∫ z, ‖V₁ z - V₂ z‖ ^ 2 = k ^ 4 * ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
    simp_rw [hdiff, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le, mul_pow]
    rw [integral_const_mul]; ring
  rw [← hL2]
  exact key

include hk in
/-- **2D noisy plane-wave stability with a uniform modulus (rung AB4-R5).** For the a priori
class of `integral_norm_sq_sub_le_of_noisy_farField_unif` (passive Lipschitz contrasts on `D_ρ`
with `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, resolvent norms `≤ Λ`): for every `ε > 0` there is `δ₀ > 0` such
that any two contrasts of the class whose plane-wave far fields differ by at most `δ₀` on
`S¹ × S¹` satisfy `‖η₁ - η₂‖²_{L²} ≤ ε`. -/
theorem exists_noise_level_unif (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁))‖ ≤ Λ →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂))‖ ≤ Λ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ₀) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ ε := by
  obtain ⟨T, D, K, hT1, hD, hK, hmain⟩ :=
    integral_norm_sq_sub_le_of_noisy_farField_unif hk hρ L M hΛ
  set R : ℝ := ρ + 1 + 2 with hRdef
  have hk4 : 0 < k ^ 4 := by positivity
  set e : ℝ := k ^ 4 * ε / 2 with hedef
  have he : 0 < e := by positivity
  -- step 1: choose `τ` with the `δ`-free part below `e`
  set g : ℝ → ℝ := fun τ => 16 * R ^ 2 * (2 * τ / Real.pi * (D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 +
    K / √τ with hgdef
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ ^ (-(1 / 11 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun τ : ℝ => K / √τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h3 : Tendsto (fun τ : ℝ => 16 * R ^ 2 * (2 * D / Real.pi * τ ^ (-(1 / 11 : ℝ))) ^ 2 +
        K / √τ) atTop (𝓝 0) := by
      have := ((h1.const_mul (2 * D / Real.pi)).pow 2).const_mul (16 * R ^ 2) |>.add h2
      simpa using this
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    simp only [hgdef]
    congr 2
    have : τ * τ ^ (-(12 / 11 : ℝ)) = τ ^ (-(1 / 11 : ℝ)) := by
      rw [← Real.rpow_one_add' hτ.le (by norm_num)]; norm_num
    rw [← this]; ring
  obtain ⟨τ, hτT, hτg⟩ := ((eventually_ge_atTop T).and (hg.eventually (gt_mem_nhds he))).exists
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos (hT1.trans hτT)
  -- step 2: choose `δ₀` with the `δ` part below `e`
  have hβ := tendsto_unifPairingBound2D hk ρ hρ M.2 hΛ
    (mul_nonneg (norm_nonneg (oneLp R)) (cgoSize_nonneg R τ)) (cgoSize_nonneg R τ)
  set β : ℝ → ℝ := fun δ => unifPairingBound2D hk ρ hρ M Λ (‖oneLp R‖ * cgoSize R τ)
    (cgoSize R τ) δ with hβdef
  have hb : Tendsto (fun δ => 16 * R ^ 2 * (2 * τ / Real.pi * (k ^ 2 * β δ)) ^ 2) (𝓝 0)
      (𝓝 0) := by
    have := ((hβ.const_mul (k ^ 2)).const_mul (2 * τ / Real.pi)).pow 2 |>.const_mul (16 * R ^ 2)
    simpa using this
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.eventually_nhds_iff.1 (hb.eventually (gt_mem_nhds he))
  refine ⟨δ₁ / 2, by positivity, fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ hdata => ?_⟩
  have hδ := hδ₁b (y := δ₁ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hm := hmain η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ (δ₁ / 2) hdata τ hτT
  have hgτ : g τ < e := hτg
  simp only [hgdef] at hgτ
  simp only [hβdef] at hδ
  set x : ℝ := 2 * τ / Real.pi with hxdef
  set a : ℝ := k ^ 2 * unifPairingBound2D hk ρ hρ M Λ (‖oneLp R‖ * cgoSize R τ) (cgoSize R τ)
    (δ₁ / 2) with hadef
  set b : ℝ := D * τ ^ (-(12 / 11 : ℝ)) with hbdef
  have hsq : 8 * R ^ 2 * (x * (a + b)) ^ 2 ≤
      16 * R ^ 2 * (x * a) ^ 2 + 16 * R ^ 2 * (x * b) ^ 2 := by
    nlinarith [sq_nonneg (x * a - x * b), sq_nonneg R]
  have : k ^ 4 * ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ k ^ 4 * ε := by
    have := hm.trans (add_le_add hsq le_rfl)
    rw [hedef] at hgτ hδ
    linarith
  exact le_of_mul_le_mul_left this hk4

end Assembly

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D
