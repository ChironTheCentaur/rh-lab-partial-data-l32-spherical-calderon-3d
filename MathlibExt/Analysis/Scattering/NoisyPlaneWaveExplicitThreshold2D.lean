/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
public import MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D

/-!
# 2D noisy plane-wave stability with a fully explicit noise threshold (AB4 rung R8, part 2)

Rungs R5-R7 (`NoisyPlaneWaveStabilityAssembly2D`, `NoisyPlaneWaveLogRate2D`,
`ExplicitResolventBound2D`) give `‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}` for `δ ≤ δ₀`, with
`δ₀ = e^{-ℓ*(T)}` explicit only given the Bukhgeim CGO threshold `T`, an existential of
`BukhgeimUniformConstants2D` (compactness). Part 1 (`BukhgeimExplicitThreshold2D`) makes `T`
explicit: `T = cgoThreshold R M_V`. This file re-runs the R5 and R6 assemblies with that `T` and
names the resulting noise level:

* `noisyThreshold2D k ρ M = cgoThreshold (ρ + 3) (cutPotBound k M)`: the CGO parameter threshold
  for the cut potentials `χ k² (1 + η)` on `D_{ρ+3}`.
* `logRateNoiseLevel2D hk hρ M Λ = exp(-rateLogThreshold hk hρ M Λ (noisyThreshold2D k ρ M))`.
* `explicitNoiseLevel2D hk hρ M = logRateNoiseLevel2D hk hρ M (explicitResolventBound2D k hρ M)`:
  the noise level `δ₀` as a closed expression in `k, ρ, M` (no existential, no hypothesis).
* `integral_norm_sq_sub_le_of_noisy_farField_explicitT`: R5 with `τ ≥ noisyThreshold2D k ρ M`.
* `integral_norm_sq_sub_le_log_rate_explicitT`: R6 for `δ ≤ logRateNoiseLevel2D hk hρ M Λ`.
* **`integral_norm_sq_sub_le_log_rate_explicit_threshold`** (headline): for the passive Lipschitz
  class (`Lip ≤ L`, `|η| ≤ M`, support in `D_ρ`) there is `C ≥ 0` with
  `‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}` for all far-field data within
  `δ ≤ explicitNoiseLevel2D hk hρ M`.

## Scope

`δ₀` is now explicit. `C` is still an existential: it carries the Lipschitz constant of the
`ContDiffBump` cutoff in `NoisyPlaneWaveStabilityAssembly2D.exists_lipschitzWith_cutoff` (through
`D, K`), which this rung does not touch. `θ = 1/22` is unchanged and not optimal. `δ₀` is
astronomically small (it contains `(2 Q M_V)^{11}` inside a fourth power inside an exponential),
which is expected for log-type stability, not a sharp value.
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
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D

/-! ### The explicit thresholds -/

section Thresholds

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)

/-- The CGO parameter threshold for the cut potentials of the R5 class:
`cgoThreshold (ρ + 3) (k² (1 + M))`. -/
def noisyThreshold2D (k ρ : ℝ) (M : ℝ≥0) : ℝ := cgoThreshold (ρ + 1 + 2) (cutPotBound k M)

/-- The R6 noise level with the explicit CGO threshold, for a resolvent bound `Λ`. -/
def logRateNoiseLevel2D (M : ℝ≥0) (Λ : ℝ) : ℝ :=
  Real.exp (-rateLogThreshold hk hρ M Λ (noisyThreshold2D k ρ M))

/-- **The explicit noise level** `δ₀(k, ρ, M)`: the R6 level at the explicit resolvent bound
`explicitResolventBound2D k hρ M` of rung R7. -/
def explicitNoiseLevel2D (M : ℝ≥0) : ℝ :=
  logRateNoiseLevel2D hk hρ M (explicitResolventBound2D k hρ M)

theorem logRateNoiseLevel2D_pos (M : ℝ≥0) (Λ : ℝ) : 0 < logRateNoiseLevel2D hk hρ M Λ :=
  Real.exp_pos _

theorem logRateNoiseLevel2D_lt_one (M : ℝ≥0) (Λ : ℝ) : logRateNoiseLevel2D hk hρ M Λ < 1 := by
  have h := rateLogThreshold_pos hk hρ M Λ (noisyThreshold2D k ρ M)
  exact (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero

theorem explicitNoiseLevel2D_pos (M : ℝ≥0) : 0 < explicitNoiseLevel2D hk hρ M :=
  logRateNoiseLevel2D_pos hk hρ M _

theorem explicitNoiseLevel2D_lt_one (M : ℝ≥0) : explicitNoiseLevel2D hk hρ M < 1 :=
  logRateNoiseLevel2D_lt_one hk hρ M _

end Thresholds

/-! ### R5 with the explicit threshold -/

section Assembly
variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **R5 with the explicit CGO threshold.** `integral_norm_sq_sub_le_of_noisy_farField_unif` with
`∃ T` replaced by `noisyThreshold2D k ρ M`: there are `D, K ≥ 0` such that for all `η₁, η₂` of the
class with far fields within `δ` and every `τ ≥ noisyThreshold2D k ρ M`,
`k⁴ ‖η₁ - η₂‖²_{L²} ≤ 8 R² ((2τ/π)(k² β + D τ^{-12/11}))² + K/√τ`. -/
theorem integral_norm_sq_sub_le_of_noisy_farField_explicitT (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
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
      ∀ τ : ℝ, noisyThreshold2D k ρ M ≤ τ →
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
  have hmain := integral_norm_sq_le_of_pairing_explicit hR Cv Mv
  set T : ℝ := cgoThreshold R Mv with hTdef
  have hT1 : 1 ≤ T := one_le_cgoThreshold R Mv
  have hT := norm_cgoOp_le_explicit hR Mv
  refine ⟨pairConst R Cv Mv, 64 * Real.pi * R ^ 3 * ((Cv + Cv : ℝ≥0) : ℝ) ^ 2 /
    √(2 / Real.pi), pairConst_nonneg hR.le Cv Mv.2, by positivity,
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

end Assembly

/-! ### R6 and R7 with the explicit noise level -/

section Rate
variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **R6 with the explicit CGO threshold.** For the R5 class with resolvent norms `≤ Λ` there is
`C ≥ 0` such that far fields within `δ ≤ logRateNoiseLevel2D hk hρ M Λ` give
`‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}`. -/
theorem integral_norm_sq_sub_le_log_rate_explicitT (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁))‖ ≤ Λ →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂))‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ → δ ≤ logRateNoiseLevel2D hk hρ M Λ → (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨D, K, hD, hK, hmain⟩ :=
    integral_norm_sq_sub_le_of_noisy_farField_explicitT hk hρ L M hΛ
  set T : ℝ := noisyThreshold2D k ρ M with hTdef
  have hT1 : 1 ≤ T := one_le_cgoThreshold _ _
  have hCtot : 0 ≤ rateCtot hk hρ M Λ D K := by
    have := Real.pi_pos; unfold rateCtot; positivity
  have hℓs := rateLogThreshold_pos hk hρ M Λ T
  have hγ := rateGamma_pos hk hρ
  refine ⟨rateCtot hk hρ M Λ D K * rateGamma k ρ ^ (-(2 / 11 : ℝ)) * 2 ^ (1 / 22 : ℝ) / k ^ 4,
    by positivity, fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hδ hδ₀ hdata => ?_⟩
  have hℓ : rateLogThreshold hk hρ M Λ T ≤ Real.log δ⁻¹ := by
    have := Real.log_le_log hδ hδ₀
    rw [logRateNoiseLevel2D, Real.log_exp] at this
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

include hk in
/-- **Rung AB4-R8: 2D noisy plane-wave stability with an explicit noise level.** For `k > 0`,
`ρ > 0`, `L, M ≥ 0` there is `C ≥ 0` such that for all Lipschitz contrasts `η₁, η₂` with compact
support in `D_ρ`, `Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, passive (`Im ηⱼ ≥ 0`), and plane-wave far fields within
`δ` on `S¹ × S¹`, where `0 < δ ≤ explicitNoiseLevel2D hk hρ M`:
`∫ |η₁ - η₂|² ≤ C (log 1/δ)^{-1/22}`. The level `δ₀ = explicitNoiseLevel2D hk hρ M` is a closed
expression in `k, ρ, M`: the R7 resolvent bound and the R8 CGO threshold are both explicit. -/
theorem integral_norm_sq_sub_le_log_rate_explicit_threshold (hρ : 0 < ρ) (L M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ∀ δ : ℝ, 0 < δ → δ ≤ explicitNoiseLevel2D hk hρ M → (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := integral_norm_sq_sub_le_log_rate_explicitT hk hρ L M
    (explicitResolventBound2D_pos hρ hk M.2).le
  refine ⟨C, hC, fun η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ => ?_⟩
  have hΛ : ∀ η : ℂ → ℂ, IsLipc ρ η → (∀ z, ‖η z‖ ≤ M) → (∀ z, 0 ≤ (η z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η))‖ ≤
        explicitResolventBound2D k hρ M := fun η h hM hp =>
    norm_lsResolvent2D_le_explicit hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ
      (contrastLp ρ η) M.2 (contrastLp_bdd_of_isBddc (isBddc_of_isLipc h) hM)
      (contrastLp_passive_of_isBddc (isBddc_of_isLipc h) hp)
  exact hmain η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ (hΛ η₁ h₁ hM₁ hp₁) (hΛ η₂ h₂ hM₂ hp₂)

end Rate

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
