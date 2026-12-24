/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy

/-!
# Noisy plane-wave stability with an explicit rate in `δ` (3D, passive media)

Rung R6a of the noisy plane-wave stability line. `NoisyDualRungeRate3D` (R4b) proves the
logarithmic `L²` bound `C (log 1/ω)^{-2α/(2α+3)}` for every level `ω` that dominates the composed
dual Runge modulus `Ω(4πδ/k², K₁, K₂)` at two spectral cuts, and chooses the cuts by a limit
argument, so the capstone clause 6 (`NoisyPlaneWaveStability`, R5) is qualitative. This file
chooses the cuts from `δ` and gets a rate.

1. **One cut, explicit (`cutTerm_le_exp`).** Parametrise the cut by `u = 1 + 4πK/k`
   (`K = cutAt k u`). For `γ > 0`, `μ > 0` with `(1+γ)(2kRe + dk/8) ≤ γ μ^{1+γ}`, `t > 0`,
   `t/μ ≥ 5` and data level `0 ≤ ε ≤ exp(-t^{1+γ})`, the cut `u = t/μ` gives
   `cutTerm(c, ε, K) ≤ V_w ((1+c) P + c Q e^{dk/8}) exp(-dk t/(8μ))`.
   The proof uses `log u ≤ u^γ/γ` (so the Hölder exponent `1/(log u + 1)` of the three-lines step
   is `≥ γ/((1+γ)u^γ)`) against the growth `E(K) = exp(2kRe u)` of the outer constant.
2. **Two cuts (`composedModulus_le_exp`).** The inner step turns `ε ≤ exp(-t₁^{1+γ})` into a level
   `≤ D₁ exp(-b t₁)`, `b = dk/(8μ)`; with `t₂^{1+γ} = b t₁/2` the outer step gives
   `Ω ≤ D₂ exp(-b t₂)`.
3. **Rate (`norm_sub_le_rate_of_noisy_farField`).** With `ℓ = log(k²/(4πδ))`, `β = 1/(1+γ)`,
   `t₁ = ℓ^β`, `t₂ = (b t₁/2)^β`, `T = b t₂/2` and `ω = e^{-T}` the R4b bound holds for all small
   `δ`, so
   `‖1_X (η₁ - η₂)‖_{L²} ≤ C (b/2)^{-θ(1+β)} (log (k²/(4πδ)))^{-θ β²}`, `θ = 2α/(2α+3)`,
   for every `γ > 0`; the exponent `θ/(1+γ)²` approaches the `θ` of the classical
   `log`-`loglog` rate.
4. **Class bounds (`sourceMassConst_le_of_bounds`, `toReal_eLpNorm_sub_le`).** The source-mass
   constants and `‖η₁ - η₂‖_{L²(X)}` are bounded by `‖ηⱼ‖_∞ ≤ M` and the resolvent bound `Λ`
   alone; the a priori class is `‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ` and the `H^α` bound.
5. **Capstone clause 7 (`NoisyPlaneWaveStabilityRate`, `physical_diffraction_tomography_3D_rate`).**

## Not in this file

* `δ₀` is given by eventual conditions (each explicit, combined through a filter), not in closed
  form.
* The resolvent bound `Λ` is a class parameter: a bound uniform over passive `‖η‖_∞ ≤ M` (by
  collective compactness, or a quantitative unique continuation) is not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

open MeasureTheory FourierTransform Filter Topology Metric Set Laplacian
open scoped SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open scoped ENNReal

/-! ### Section 1: one spectral cut chosen from the data level -/

/-- The spectral cut at scale `u`: `K = k (u - 1)/(4π)`, i.e. `1 + 4πK/k = u`. -/
def cutAt (k u : ℝ) : ℝ := k * (u - 1) / (4 * Real.pi)

theorem one_add_cutAt {k : ℝ} (hk : 0 < k) (u : ℝ) :
    1 + 4 * Real.pi * cutAt k u / k = u := by
  unfold cutAt; field_simp; ring

theorem le_cutAt {k u : ℝ} (hk : 0 < k) (hu : 5 ≤ u) : k / Real.pi ≤ cutAt k u := by
  unfold cutAt
  rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
  have h : 0 ≤ k * Real.pi := by positivity
  nlinarith

theorem stripWidth_cutAt {k : ℝ} (hk : 0 < k) (u : ℝ) :
    stripWidth k (cutAt k u) = Real.log u + 1 := by
  rw [stripWidth, one_add_cutAt hk]

theorem cutGrowth_cutAt {k : ℝ} (hk : 0 < k) (R : ℝ) {u : ℝ} (hu : 0 < u) :
    cutGrowth k R (cutAt k u) = Real.exp (2 * k * R * Real.exp 1 * u) := by
  rw [cutGrowth, stripWidth_cutAt hk, Real.exp_add, Real.exp_log hu]
  ring_nf

theorem tail_cutAt {k : ℝ} (hk : 0 < k) (d u : ℝ) :
    Real.exp (-(Real.pi * d * cutAt k u / 2)) =
      Real.exp (d * k / 8) * Real.exp (-(d * k / 8 * u)) := by
  rw [← Real.exp_add]
  congr 1
  unfold cutAt
  field_simp
  ring

/-- **Hölder exponent of the cut against the data level.** With `log u ≤ u^γ/γ`:
`t^{1+γ} / (log u + 1) ≥ γ μ^γ t / (1+γ)` at `u = t/μ`. -/
theorem le_div_stripWidth {γ μ t : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (ht : 0 < t)
    (hu : 1 ≤ t / μ) :
    γ * μ ^ γ * t / (1 + γ) ≤ t ^ (1 + γ) / (Real.log (t / μ) + 1) := by
  have hu0 : 0 < t / μ := by positivity
  have hlog : Real.log (t / μ) ≤ (t / μ) ^ γ / γ := Real.log_le_rpow_div hu0.le hγ
  have hlog0 : 0 ≤ Real.log (t / μ) := Real.log_nonneg hu
  have hU1 : 1 ≤ (t / μ) ^ γ := Real.one_le_rpow hu hγ.le
  have hUeq : (t / μ) ^ γ = t ^ γ / μ ^ γ := Real.div_rpow ht.le hμ.le γ
  have htγ : t ^ (1 + γ) = t * t ^ γ := by
    rw [Real.rpow_add ht, Real.rpow_one]
  have hA : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  have hB : 0 < t ^ γ := Real.rpow_pos_of_pos ht γ
  -- `log u + 1 ≤ (1+γ) u^γ / γ`
  have hden : Real.log (t / μ) + 1 ≤ (1 + γ) * (t ^ γ / μ ^ γ) / γ := by
    rw [← hUeq]
    have : (t / μ) ^ γ / γ + 1 ≤ (1 + γ) * (t / μ) ^ γ / γ := by
      rw [div_add_one hγ.ne', div_le_div_iff_of_pos_right hγ]; nlinarith
    linarith
  rw [htγ, le_div_iff₀ (by linarith)]
  calc γ * μ ^ γ * t / (1 + γ) * (Real.log (t / μ) + 1)
      ≤ γ * μ ^ γ * t / (1 + γ) * ((1 + γ) * (t ^ γ / μ ^ γ) / γ) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = t * t ^ γ := by field_simp

/-- **One dual Runge step at the cut `u = t/μ`, explicit.** For data level
`0 ≤ ε ≤ exp(-t^{1+γ})`,
`cutTerm(c, ε, K) ≤ V_w ((1+c) P + c Q e^{dk/8}) exp(-dk t/(8μ))`. -/
theorem cutTerm_le_exp {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {d : ℝ}
    {M₁ M₂ Vw c ε γ μ t : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hc : 0 ≤ c)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (hμγ : (1 + γ) * (2 * k * R * Real.exp 1 + d * k / 8) ≤ γ * μ ^ (1 + γ))
    (ht : 0 < t) (hu : 5 ≤ t / μ) (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-t ^ (1 + γ))) :
    cutTerm k R d M₁ M₂ Vw c ε (cutAt k (t / μ)) ≤
      Vw * ((1 + c) * shellP k d M₁ M₂ + c * shellQ k d M₁ M₂ * Real.exp (d * k / 8)) *
        Real.exp (-(d * k / (8 * μ) * t)) := by
  have hu0 : 0 < t / μ := by positivity
  have hP := shellP_nonneg hk d hM₁ hM₂
  have hQ := shellQ_nonneg hk d hM₁ hM₂
  have hτ : 0 < Real.log (t / μ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ t / μ by linarith); linarith
  have hp : cutExponent k (cutAt k (t / μ)) = 1 / (Real.log (t / μ) + 1) := by
    rw [cutExponent, stripWidth_cutAt hk]
  have hA : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  -- `ε^p ≤ exp(-γ μ^γ t / (1+γ))`
  have hεp : ε ^ cutExponent k (cutAt k (t / μ)) ≤ Real.exp (-(γ * μ ^ γ * t / (1 + γ))) := by
    rw [hp]
    calc ε ^ (1 / (Real.log (t / μ) + 1))
        ≤ Real.exp (-t ^ (1 + γ)) ^ (1 / (Real.log (t / μ) + 1)) :=
          Real.rpow_le_rpow hε0 hε (by positivity)
      _ = Real.exp (-(t ^ (1 + γ) / (Real.log (t / μ) + 1))) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (le_div_stripWidth hγ hμ ht (by linarith)))
  -- the exponent balance: `γ μ^γ t/(1+γ) - 2kRe t/μ ≥ dk t/(8μ)`
  have hbal : 2 * k * R * Real.exp 1 * (t / μ) - γ * μ ^ γ * t / (1 + γ) ≤
      -(d * k / (8 * μ) * t) := by
    have hμ1 : μ ^ (1 + γ) = μ * μ ^ γ := by rw [Real.rpow_add hμ, Real.rpow_one]
    rw [hμ1] at hμγ
    have key : (2 * k * R * Real.exp 1 + d * k / 8) * t ≤ γ * (μ * μ ^ γ) * t / (1 + γ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have e1 : 2 * k * R * Real.exp 1 * (t / μ) + d * k / (8 * μ) * t =
        (2 * k * R * Real.exp 1 + d * k / 8) * t / μ := by field_simp
    have e2 : γ * (μ * μ ^ γ) * t / (1 + γ) / μ = γ * μ ^ γ * t / (1 + γ) := by
      field_simp
    have : (2 * k * R * Real.exp 1 + d * k / 8) * t / μ ≤ γ * (μ * μ ^ γ) * t / (1 + γ) / μ :=
      div_le_div_of_nonneg_right key hμ.le
    linarith
  have hE := cutGrowth_cutAt hk R hu0
  have hεE : ε ^ cutExponent k (cutAt k (t / μ)) * cutGrowth k R (cutAt k (t / μ)) ≤
      Real.exp (-(d * k / (8 * μ) * t)) := by
    rw [hE]
    calc _ ≤ Real.exp (-(γ * μ ^ γ * t / (1 + γ))) *
          Real.exp (2 * k * R * Real.exp 1 * (t / μ)) :=
          mul_le_mul_of_nonneg_right hεp (Real.exp_pos _).le
      _ = Real.exp (2 * k * R * Real.exp 1 * (t / μ) - γ * μ ^ γ * t / (1 + γ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hbal
  have hE1 := one_le_cutGrowth hk hR (cutAt k (t / μ))
  have hεp0 := Real.rpow_nonneg hε0 (cutExponent k (cutAt k (t / μ)))
  have hεalone : ε ^ cutExponent k (cutAt k (t / μ)) ≤ Real.exp (-(d * k / (8 * μ) * t)) :=
    (le_mul_of_one_le_right hεp0 hE1).trans hεE
  have htail : Real.exp (-(Real.pi * d * cutAt k (t / μ) / 2)) =
      Real.exp (d * k / 8) * Real.exp (-(d * k / (8 * μ) * t)) := by
    rw [tail_cutAt hk]; congr 2; field_simp
  unfold cutTerm
  rw [htail]
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(d * k / (8 * μ) * t)) := ⟨_, rfl⟩
  rw [← he] at hεE hεalone ⊢
  have hcE : c * (ε ^ cutExponent k (cutAt k (t / μ)) * cutGrowth k R (cutAt k (t / μ))) ≤
      c * e := mul_le_mul_of_nonneg_left hεE hc
  have h1 : ε ^ cutExponent k (cutAt k (t / μ)) * (1 + c * cutGrowth k R (cutAt k (t / μ))) ≤
      (1 + c) * e := by nlinarith
  have h2 : ε ^ cutExponent k (cutAt k (t / μ)) * (1 + c * cutGrowth k R (cutAt k (t / μ))) *
      shellP k d M₁ M₂ ≤ (1 + c) * e * shellP k d M₁ M₂ :=
    mul_le_mul_of_nonneg_right h1 hP
  have h3 : ε ^ cutExponent k (cutAt k (t / μ)) * (1 + c * cutGrowth k R (cutAt k (t / μ))) *
      shellP k d M₁ M₂ + Real.exp (d * k / 8) * e * c * shellQ k d M₁ M₂ ≤
      ((1 + c) * shellP k d M₁ M₂ + c * shellQ k d M₁ M₂ * Real.exp (d * k / 8)) * e := by
    nlinarith
  calc Vw * (ε ^ cutExponent k (cutAt k (t / μ)) * (1 + c * cutGrowth k R (cutAt k (t / μ))) *
        shellP k d M₁ M₂ + Real.exp (d * k / 8) * e * c * shellQ k d M₁ M₂)
      ≤ Vw * (((1 + c) * shellP k d M₁ M₂ + c * shellQ k d M₁ M₂ * Real.exp (d * k / 8)) * e) :=
        mul_le_mul_of_nonneg_left h3 hVw
    _ = _ := by ring

/-! ### Section 2: the two cuts -/

/-- The constant of one explicit step: `D(c) = V_w ((1+c) P + c Q e^{dk/8})`. -/
def stepConst (k d M₁ M₂ Vw c : ℝ) : ℝ :=
  Vw * ((1 + c) * shellP k d M₁ M₂ + c * shellQ k d M₁ M₂ * Real.exp (d * k / 8))

theorem stepConst_nonneg {k : ℝ} (hk : 0 < k) (d : ℝ) {M₁ M₂ Vw c : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hc : 0 ≤ c) : 0 ≤ stepConst k d M₁ M₂ Vw c := by
  have := shellP_nonneg hk d hM₁ hM₂
  have := shellQ_nonneg hk d hM₁ hM₂
  unfold stepConst; positivity

/-- **The composed modulus at the cuts `t₁/μ`, `t₂/μ`.** If `ε ≤ exp(-t₁^{1+γ})` and the inner
level `D₁ e^{-b t₁}` is `≤ exp(-t₂^{1+γ})` (`b = dk/(8μ)`), then `Ω ≤ D₂ e^{-b t₂}`. -/
theorem composedModulus_le_exp {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {d : ℝ}
    {M₁ M₂ Vw c₁ c₂ ε γ μ t₁ t₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hγ : 0 < γ) (hμ : 0 < μ)
    (hμγ : (1 + γ) * (2 * k * R * Real.exp 1 + d * k / 8) ≤ γ * μ ^ (1 + γ))
    (ht₁ : 0 < t₁) (hu₁ : 5 ≤ t₁ / μ) (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-t₁ ^ (1 + γ)))
    (ht₂ : 0 < t₂) (hu₂ : 5 ≤ t₂ / μ)
    (hlink : stepConst k d M₁ M₂ Vw c₁ * Real.exp (-(d * k / (8 * μ) * t₁)) ≤
      Real.exp (-t₂ ^ (1 + γ))) :
    composedModulus k R d M₁ M₂ Vw c₁ c₂ ε (cutAt k (t₁ / μ)) (cutAt k (t₂ / μ)) ≤
      stepConst k d M₁ M₂ Vw c₂ * Real.exp (-(d * k / (8 * μ) * t₂)) := by
  have h1 := cutTerm_le_exp hk hR hM₁ hM₂ hVw hc₁ hγ hμ hμγ ht₁ hu₁ hε0 hε
  have hY0 := cutTerm_nonneg hk hR d hM₁ hM₂ hVw hc₁ hε0 (cutAt k (t₁ / μ))
  exact cutTerm_le_exp hk hR hM₁ hM₂ hVw hc₂ hγ hμ hμγ ht₂ hu₂ hY0 (h1.trans hlink)

/-! ### Section 3: the rate -/

/-- The cut scale `μ` used below: `μ = max 1 (((1+γ)(2kRe + dk/8)/γ)^{1/(1+γ)})`. -/
def cutScale (k R d γ : ℝ) : ℝ :=
  max 1 (((1 + γ) * (2 * k * R * Real.exp 1 + d * k / 8) / γ) ^ (1 / (1 + γ)))

theorem cutScale_spec {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {d : ℝ} (hd : 0 ≤ d) {γ : ℝ}
    (hγ : 0 < γ) :
    0 < cutScale k R d γ ∧
      (1 + γ) * (2 * k * R * Real.exp 1 + d * k / 8) ≤ γ * cutScale k R d γ ^ (1 + γ) := by
  have h1 : 0 < cutScale k R d γ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨h1, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + γ) * (2 * k * R * Real.exp 1 + d * k / 8) / γ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hle : a ^ (1 / (1 + γ)) ≤ cutScale k R d γ := by
    rw [cutScale, ← ha]; exact le_max_right _ _
  have hpow : a ≤ cutScale k R d γ ^ (1 + γ) := by
    calc a = (a ^ (1 / (1 + γ))) ^ (1 + γ) := by
          rw [← Real.rpow_mul ha0, one_div_mul_cancel (by linarith), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hle (by linarith)
  rw [ha, div_le_iff₀ hγ] at hpow
  linarith

/-- The rate exponent `θ β²`, `θ = 2α/(2α+3)`, `β = 1/(1+γ)`. -/
def rateExponent (α γ : ℝ) : ℝ := 2 * α / (2 * α + 3) * (1 / (1 + γ)) ^ 2

/-- The level parameter `T(ℓ) = (b/2) ((b/2) ℓ^β)^β` reached from `ℓ = log(1/ε)`. -/
def levelT (b β ℓ : ℝ) : ℝ := b / 2 * (b / 2 * ℓ ^ β) ^ β

theorem levelT_rpow_neg {b β θ ℓ : ℝ} (hb : 0 < b) (hℓ : 0 ≤ ℓ) :
    levelT b β ℓ ^ (-θ) = (b / 2) ^ (-(θ * (1 + β))) * ℓ ^ (-(θ * β ^ 2)) := by
  have hb2 : 0 < b / 2 := by positivity
  have hℓβ : 0 ≤ ℓ ^ β := Real.rpow_nonneg hℓ β
  rw [levelT, Real.mul_rpow hb2.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), Real.mul_rpow hb2.le hℓβ, ← Real.rpow_mul hℓ,
    ← mul_assoc, ← Real.rpow_add hb2]
  congr 2 <;> ring


/-- `D e^{c π T^κ} ≤ e^T` for all large `T` (`κ < 1`). -/
theorem eventually_mul_exp_rpow_le_exp {D c κ : ℝ} (hκ : κ < 1) :
    ∀ᶠ T in atTop, D * Real.exp (c * (Real.pi * T ^ κ)) ≤ Real.exp T := by
  have h0 : Tendsto (fun T : ℝ => T ^ (-(1 - κ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h1 : Tendsto (fun T : ℝ => |c| * Real.pi * T ^ (-(1 - κ))) atTop (𝓝 0) := by
    simpa using h0.const_mul (|c| * Real.pi)
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_gt_atTop 0, eventually_ge_atTop (2 * Real.log (max D 1))] with T hT hT0 hTD
  have hDpos : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hD : D ≤ Real.exp (T / 2) := by
    calc D ≤ max D 1 := le_max_left _ _
      _ = Real.exp (Real.log (max D 1)) := (Real.exp_log hDpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hpow : T ^ κ = T ^ (-(1 - κ)) * T := by
    rw [← Real.rpow_add_one hT0.ne']; congr 1; ring
  have hc : c * (Real.pi * T ^ κ) ≤ T / 2 := by
    have hTk : 0 ≤ T ^ κ := Real.rpow_nonneg hT0.le κ
    calc c * (Real.pi * T ^ κ) ≤ |c| * (Real.pi * T ^ κ) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ = |c| * Real.pi * T ^ (-(1 - κ)) * T := by rw [hpow]; ring
      _ ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hT hT0.le
      _ = T / 2 := by ring
  rcases le_or_gt D 0 with hD0 | hD0
  · exact (mul_nonpos_of_nonpos_of_nonneg hD0 (Real.exp_pos _).le).trans (Real.exp_pos _).le
  calc D * Real.exp (c * (Real.pi * T ^ κ)) ≤ Real.exp (T / 2) * Real.exp (T / 2) :=
        mul_le_mul hD (Real.exp_le_exp.2 hc) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp T := by rw [← Real.exp_add]; ring_nf

/-- **All side conditions hold for large `ℓ = log(1/ε)`.** With `β = 1/(1+γ)`, `t₁ = ℓ^β`,
`t₂ = ((b/2) t₁)^β`, `T = (b/2) t₂ = levelT b β ℓ`. -/
theorem eventually_rate_conditions {b γ μ κ c D₁ D₂ s₀ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hμ : 0 < μ) (hκ : κ < 1) :
    ∀ᶠ ℓ in atTop, 0 < ℓ ∧ 0 < ℓ ^ (1 / (1 + γ)) ∧ 5 ≤ ℓ ^ (1 / (1 + γ)) / μ ∧
      D₁ ≤ Real.exp (b / 2 * ℓ ^ (1 / (1 + γ))) ∧
      0 < (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) ∧
      5 ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) / μ ∧
      1 ≤ levelT b (1 / (1 + γ)) ℓ ∧ s₀ ≤ levelT b (1 / (1 + γ)) ℓ ∧
      D₂ * Real.exp (c * (Real.pi * levelT b (1 / (1 + γ)) ℓ ^ κ)) ≤
        Real.exp (levelT b (1 / (1 + γ)) ℓ) := by
  have hβ : 0 < 1 / (1 + γ) := by positivity
  have hb2 : 0 < b / 2 := by positivity
  have ht₁ : Tendsto (fun ℓ : ℝ => ℓ ^ (1 / (1 + γ))) atTop atTop := tendsto_rpow_atTop hβ
  have hbt₁ : Tendsto (fun ℓ : ℝ => b / 2 * ℓ ^ (1 / (1 + γ))) atTop atTop :=
    ht₁.const_mul_atTop hb2
  have ht₂ : Tendsto (fun ℓ : ℝ => (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp hbt₁
  have hT : Tendsto (fun ℓ : ℝ => levelT b (1 / (1 + γ)) ℓ) atTop atTop :=
    ht₂.const_mul_atTop hb2
  have hexp : Tendsto (fun ℓ : ℝ => Real.exp (b / 2 * ℓ ^ (1 / (1 + γ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hbt₁
  have hdiv : ∀ {f : ℝ → ℝ}, Tendsto f atTop atTop → ∀ᶠ ℓ in atTop, 5 ≤ f ℓ / μ := by
    intro f hf
    filter_upwards [hf.eventually_ge_atTop (5 * μ)] with ℓ h
    rw [le_div_iff₀ hμ]; exact h
  filter_upwards [eventually_gt_atTop 0, ht₁.eventually_gt_atTop 0, hdiv ht₁,
    hexp.eventually_ge_atTop D₁, ht₂.eventually_gt_atTop 0, hdiv ht₂,
    hT.eventually_ge_atTop 1, hT.eventually_ge_atTop s₀,
    hT.eventually (eventually_mul_exp_rpow_le_exp (D := D₂) (c := c) hκ)] with
    ℓ h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Section 4: the a priori class needs only `M` and the resolvent bound -/

/-- The source-mass constant of the class `‖η‖_∞ ≤ M`, `‖(1 - Gη)⁻¹‖ ≤ Λ`. -/
def classSourceMass (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (M Λ : ℝ) : ℝ :=
  (volume X).toReal ^ (1 / 2 : ℝ) * (1 + Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M *
    (Λ * (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖RungeDensityPropertyC3D.oneX X‖)))

theorem classSourceMass_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {M Λ : ℝ} (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) : 0 ≤ classSourceMass k hX hR hXsub M Λ := by
  unfold classSourceMass; positivity

/-- **Source-mass constant from `M` and `Λ`.** -/
theorem sourceMassConst_le_classSourceMass (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {M Λ : ℝ}
    (hM : ‖η‖ ≤ M) (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ) :
    sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ≤
      classSourceMass k hX hR hXsub M Λ := by
  have hηL2 : ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M :=
    (norm_lInfToSupportedL2_apply_le hX hR hXsub η).trans
      (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hG : 0 ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖RungeDensityPropertyC3D.oneX X‖ := by
    positivity
  have h1 := mul_le_mul hηL2 (mul_le_mul_of_nonneg_right hΛ hG) (by positivity) (by positivity)
  unfold sourceMassConst classSourceMass
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **`‖η₁ - η₂‖_{L²(X)} ≤ 2M |X|^{1/2}`** on the class `‖ηⱼ‖_∞ ≤ M`. -/
theorem toReal_eLpNorm_sub_le {X : Set R3} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X) {M : ℝ} (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) :
    (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal ≤
      (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hM : 0 ≤ 2 * M := by linarith [norm_nonneg η₁]
  have hae : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖((η₁ - η₂ : LInfR3 X) : R3 → ℂ) y‖ ≤ 2 * M := by
    filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm (η₁ - η₂)] with y hy
    exact hy.trans ((norm_sub_le η₁ η₂).trans (by linarith))
  have h := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hae
  rw [Measure.restrict_apply_univ] at h
  have hfin : volume X ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (2 * M) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hXfin)
      ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hfin h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM]
  norm_num

/-! ### Section 5: the explicit rate on the a priori class -/

/-- The decay constant of one cut step: `b = dk/(8μ)`, `d = (L - 2R)/8`, `μ = cutScale`. -/
def cutDecay (k R L γ : ℝ) : ℝ :=
  (L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ)

theorem cutDecay_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {L : ℝ} (hRL : 2 * R < L)
    {γ : ℝ} (hγ : 0 < γ) : 0 < cutDecay k R L γ := by
  have hd := shellGap_pos hRL
  have := (cutScale_spec hk hR hd.le hγ).1
  unfold cutDecay; positivity

/-- **The rate constant:** `(√(4π/3)(1 + 2c·6L³M(Lk²M/π)) + S_H) (b/2)^{-θ(1+β)}`,
`c = 3(R + 2d)`, `b = cutDecay`, `θ = 2α/(2α+3)`, `β = 1/(1+γ)`. -/
def rateConst (k R L M S_H α γ : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi / 3) *
      (1 + 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
        (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H) *
    (cutDecay k R L γ / 2) ^ (-(2 * α / (2 * α + 3) * (1 + 1 / (1 + γ))))

/-- `ℓ(δ) = log(k²/(4πδ)) → ∞` as `δ → 0⁺`. -/
theorem tendsto_log_dataLevel {k : ℝ} (hk : 0 < k) :
    Tendsto (fun δ : ℝ => Real.log (k ^ 2 / (4 * Real.pi * δ))) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun δ : ℝ => k ^ 2 / (4 * Real.pi) * δ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  refine Real.tendsto_log_atTop.comp (h.congr fun δ => ?_)
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Rung R6a: noisy plane-wave stability with an explicit logarithmic rate (3D, passive
media).** On the class `‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ`, `H^α` bound `S_H`, for every `γ > 0`
there is `δ₀ > 0`, depending only on `k, X, R, L, M, Λ, α, S_H, γ`, such that plane-wave far fields
within `0 < δ < δ₀` on `S² × S²` give
`‖1_X (η₁ - η₂)‖_{L²} ≤ C (log (k²/(4πδ)))^{-θ/(1+γ)²}`, `θ = 2α/(2α+3)`,
`C = rateConst k R L M S_H α γ`. -/
theorem norm_sub_le_rate_of_noisy_farField {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M Λ α S_H γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hd := shellGap_pos hRL
  obtain ⟨hμ, hμγ⟩ := cutScale_spec hk hR.le hd.le hγ
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
  have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) := by positivity
  have hVX := boxWaveConst_nonneg X L
  have hκ : 2 / (2 * α + 3) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨δ₀, hδ₀, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    ((tendsto_log_dataLevel hk).eventually (eventually_rate_conditions (μ := cutScale k R
      ((L - 2 * R) / 8) γ) (c := 3 * (R + 2 * ((L - 2 * R) / 8)))
      (D₁ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))))
      (D₂ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)))
      (s₀ := 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi)) hb hγ hμ hκ))
  refine ⟨δ₀, hδ₀, ?_⟩
  intro η₁ η₂ hp₁ hp₂ hM₁ hM₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδδ hdata
  obtain ⟨hℓ0, ht₁0, hu₁, hD₁, ht₂0, hu₂, hT1, hTs, hT⟩ := hδ ⟨hδ0, hδδ⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓ] at hℓ0 ht₁0 hu₁ hD₁ ht₂0 hu₂ hT1 hTs hT ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTd] at hT1 hTs hT
  have hT0 : 0 < T := by linarith
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  -- the data level is exactly `exp(-t₁^{1+γ})`
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓ, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  -- the inner level feeds the outer cut
  have hlink : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) *
        Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
          ℓ ^ (1 / (1 + γ)))) ≤
      Real.exp (-((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul (by positivity), hβγ, Real.rpow_one]
    calc _ ≤ Real.exp (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) *
          Real.exp (-(cutDecay k R L γ * ℓ ^ (1 / (1 + γ)))) :=
          mul_le_mul_of_nonneg_right hD₁ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΩ := composedModulus_le_exp hk hR.le hm₁ hm₂ (shellWaveConst_nonneg R L)
    (mul_nonneg hCs (mul_nonneg hΛ hF))
    (c₂ := classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
    (mul_nonneg hCs (by positivity)) hγ hμ hμγ ht₁0 hu₁
    (abs_nonneg _) hε ht₂0 hu₂ hlink
  have hlogω : Real.log (1 / Real.exp (-T)) = T := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTd, levelT]; ring
  have hmain := norm_sub_le_log_of_noisy_farField_fixedCuts hk hX hR hXsub η₁ η₂ hp₁ hp₂ hM₁ hM₂
    hdata hRL (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hM₁ hΛ₁)
    (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hM₂ hΛ₂) hΛ₂
    (toReal_eLpNorm_sub_le hXsub η₁ η₂ hM₁ hM₂) (le_cutAt hk hu₁) (le_cutAt hk hu₂) hα hSH
    (Real.exp_pos (-T)) (Real.exp_lt_one_iff.2 (by linarith))
    (Real.exp_le_exp.2 (by linarith)) ?_ hsob_int hsob_le
  · refine hmain.trans_eq ?_
    rw [hlogω, Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le, hTd,
      levelT_rpow_neg hb hℓ0.le, rateConst, rateExponent]
    ring_nf
  · rw [hlogω, Real.inv_rpow hT0.le, Real.rpow_neg hT0.le, inv_inv]
    calc _ ≤ Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          (stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
              (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))))) :=
          mul_le_mul_of_nonneg_left hΩ (Real.exp_pos _).le
      _ = stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          Real.exp (-(2 * T)) := by
          rw [← hb2T, cutDecay]; ring
      _ ≤ Real.exp T * Real.exp (-(2 * T)) :=
          mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf

/-! ### Section 6: capstone clause 7 -/

variable {X : Set R3}

/-- **Noisy plane-wave stability with an explicit rate** (clause 7): on the class
`‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ`, `H^α` bound `S_H`, for every `γ > 0` there is `δ₀ > 0` with
`‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst · (log (k²/(4πδ)))^{-(2α/(2α+3))/(1+γ)²}` for `0 < δ < δ₀`. -/
def NoisyPlaneWaveStabilityRate (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (_hRL : 2 * R < L) : Prop :=
  ∀ M Λ α S_H γ : ℝ, 0 ≤ M → 0 ≤ Λ → 0 < α → 0 ≤ S_H → 0 < γ →
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ → ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ)

/-- **Clause 7 holds** for every `k > 0`, `X ⊆ closedBall 0 R` and box `L > 2R`. -/
theorem noisyPlaneWaveStabilityRate {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL := by
  intro M Λ α S_H γ hM hΛ hα hSH hγ
  exact norm_sub_le_rate_of_noisy_farField hk hX hR hXsub hRL hM hΛ hα hSH hγ

/-- **Physical diffraction tomography in 3D with an explicit noisy-data stability rate** (a
stability estimate, not a reconstruction from noisy data).
Clauses 1-6 are those of `physical_diffraction_tomography_3D_noisy`; clause 7 is
`NoisyPlaneWaveStabilityRate`. -/
theorem physical_diffraction_tomography_3D_rate {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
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
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := physical_diffraction_tomography_3D_noisy hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, noisyPlaneWaveStabilityRate hk hX hR hXsub hRL⟩

end MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
