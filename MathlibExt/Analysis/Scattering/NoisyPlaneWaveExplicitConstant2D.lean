/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D

/-!
# 2D noisy plane-wave stability with a named leading constant (AB4 rung R9)

Rung R8 (`NoisyPlaneWaveExplicitThreshold2D`) gives, for the passive Lipschitz class,
`∃ C ≥ 0, ‖η₁ - η₂‖²_{L²} ≤ C (log 1/δ)^{-1/22}` for `δ ≤ explicitNoiseLevel2D hk hρ M`. The only
existential left in `C` was the Lipschitz constant `Cχ` of the `ContDiffBump` cutoff used to cut
the potentials `k² (1 + η)` off outside `D_{ρ+1}`
(`NoisyPlaneWaveStabilityAssembly2D.exists_lipschitzWith_cutoff`, obtained by compactness from
`ContDiff`). That cutoff is built from Mathlib's chosen bump base, so its Lipschitz constant has
no closed form.

This file replaces it by the clamped linear cutoff
`linCutoff r z = max 0 (min 1 (r + 1 - |z|))` (`= 1` on `closedBall 0 r`, `= 0` off
`closedBall 0 (r + 1)`, `1`-Lipschitz) and re-runs the R5 and R6 assemblies, so every constant
is a named definition:

* `linCutPot r k η = linCutoff r · k² (1 + η)`: in the `IsLipB (r + 2)` class with Lipschitz
  constant `linCutLip k L M = k² L + k² (1 + M)` and bound `cutPotBound k M = k² (1 + M)`.
* `explicitPairD2D k ρ L M = pairConst (ρ + 3) (linCutLip k L M) (cutPotBound k M)` and
  `explicitPairK2D k ρ L M = 64 π (ρ + 3)³ (2 linCutLip k L M)² / √(2/π)`: the R5 constants
  `D, K`.
* `explicitRateConst2D hk hρ L M Λ`
  `= rateCtot hk hρ M Λ D K · rateGamma k ρ^{-2/11} · 2^{1/22} / k⁴`:
  the R6 constant for resolvent bound `Λ`.
* `explicitStabilityConst2D hk hρ L M`
  `= explicitRateConst2D hk hρ L M (explicitResolventBound2D k hρ M)`.
* **`integral_norm_sq_sub_le_log_rate_explicit_const`** (headline): the R8 headline with
  `∃ C` replaced by `explicitStabilityConst2D hk hρ L M`.

## Scope

The rate is now `‖η₁ - η₂‖²_{L²} ≤ C(k, ρ, L, M) (log 1/δ)^{-1/22}` for
`0 < δ ≤ δ₀(k, ρ, M)` with both `C` and `δ₀` named definitions and no existential. "Named" is not
"numerically evaluated": `C` and `δ₀` both still contain the sup norms `shellM₁2D`, `shellM₂2D`
of the first and second derivatives of the R3 shell cutoff (another `ContDiffBump`), the norms
`‖oneLp⋯‖` of indicator functions, and `‖lsOp2D (oneLp⋯)‖`; these are fixed real numbers that
are defined but not computed. `θ = 1/22` is unchanged and not optimal. The constants are
astronomically large and not sharp.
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
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D

/-! ### The clamped linear cutoff -/

section LinCutoff

/-- The clamped linear cutoff: `1` on `closedBall 0 r`, `0` off `closedBall 0 (r + 1)`, linear in
`|z|` in between. -/
def linCutoff (r : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (r + 1 - ‖z‖))

variable {r : ℝ}

theorem linCutoff_nonneg (z : ℂ) : 0 ≤ linCutoff r z := le_max_left _ _

theorem linCutoff_le_one (z : ℂ) : linCutoff r z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem linCutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ r) : linCutoff r z = 1 := by
  rw [linCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem linCutoff_eq_zero {z : ℂ} (hz : r + 1 ≤ ‖z‖) : linCutoff r z = 0 := by
  rw [linCutoff]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem norm_linCutoff_le (z : ℂ) : ‖((linCutoff r z : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (linCutoff_nonneg z)]
  exact linCutoff_le_one z

/-- **The linear cutoff is `1`-Lipschitz.** -/
theorem lipschitzWith_linCutoff : LipschitzWith 1 (fun z => ((linCutoff r z : ℝ) : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one,
    one_mul, linCutoff, linCutoff, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [show r + 1 - ‖x‖ - (r + 1 - ‖y‖) = ‖y‖ - ‖x‖ by ring, abs_sub_comm, dist_eq_norm]
  exact abs_norm_sub_norm_le x y

theorem tsupport_linCutoff_subset :
    tsupport (fun z => ((linCutoff r z : ℝ) : ℂ)) ⊆ Metric.closedBall 0 (r + 1) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (show ((linCutoff r z : ℝ) : ℂ) = 0 by
    rw [linCutoff_eq_zero (not_le.1 h).le, Complex.ofReal_zero])

end LinCutoff

/-! ### The cut potentials with the linear cutoff -/

section LinCutPot
variable {r : ℝ}

/-- The cut potential `linCutoff r · k² (1 + η)`. -/
def linCutPot (r k : ℝ) (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((linCutoff r z : ℝ) : ℂ) * helmholtzPot k η z

/-- The Lipschitz constant of the linear cut potentials: `k² L + k² (1 + M)`. -/
def linCutLip (k : ℝ) (L M : ℝ≥0) : ℝ≥0 := 1 * (‖(k : ℂ) ^ 2‖₊ * L) + 1 * cutPotBound k M

theorem linCutPot_eq (k : ℝ) (η : ℂ → ℂ) {z : ℂ} (hz : z ∈ disc r) :
    linCutPot r k η z = helmholtzPot k η z := by
  have hz' : ‖z‖ ≤ r := by
    have := Metric.mem_ball.1 hz
    rw [dist_zero_right] at this
    exact this.le
  rw [linCutPot, linCutoff_eq_one hz', Complex.ofReal_one, one_mul]

theorem norm_linCutPot_le (k : ℝ) {η : ℂ → ℂ} {M : ℝ≥0} (hM : ∀ z, ‖η z‖ ≤ M) (z : ℂ) :
    ‖linCutPot r k η z‖ ≤ cutPotBound k M := by
  rw [linCutPot, norm_mul]
  calc ‖((linCutoff r z : ℝ) : ℂ)‖ * ‖helmholtzPot k η z‖ ≤ 1 * (cutPotBound k M : ℝ) :=
        mul_le_mul (norm_linCutoff_le z) (norm_helmholtzPot_le k hM z) (norm_nonneg _)
          zero_le_one
    _ = _ := one_mul _

/-- **The linear cut potentials of the class `Lip η ≤ L`, `|η| ≤ M` lie in one explicit `IsLipB`
class** on `D_{r+2}`: Lipschitz constant `linCutLip k L M`, bound `cutPotBound k M`. -/
theorem isLipB_linCutPot (k : ℝ) {η : ℂ → ℂ} {L M : ℝ≥0} (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) :
    IsLipB (r + 2) (linCutLip k L M) (cutPotBound k M) (linCutPot r k η) := by
  refine ⟨?_, norm_linCutPot_le k hM, ?_⟩
  · have h := lipschitzWith_mul_of_bounds (lipschitzWith_linCutoff (r := r))
      (lipschitzWith_helmholtzPot k hL) (A := 1) (fun z => by simpa using norm_linCutoff_le z)
      (norm_helmholtzPot_le k hM)
    exact h
  · refine (tsupport_mul_subset_left (f := fun z => ((linCutoff r z : ℝ) : ℂ))).trans ?_
    exact tsupport_linCutoff_subset.trans (Metric.closedBall_subset_ball (by linarith))

end LinCutPot

/-! ### The explicit constants -/

section Constants

/-- The R5 constant `D`: `pairConst (ρ + 3) (linCutLip k L M) (cutPotBound k M)`. -/
def explicitPairD2D (k ρ : ℝ) (L M : ℝ≥0) : ℝ :=
  pairConst (ρ + 1 + 2) (linCutLip k L M) (cutPotBound k M)

/-- The R5 constant `K`: `64 π (ρ + 3)³ (2 linCutLip k L M)² / √(2/π)`. -/
def explicitPairK2D (k ρ : ℝ) (L M : ℝ≥0) : ℝ :=
  64 * Real.pi * (ρ + 1 + 2) ^ 3 * ((linCutLip k L M + linCutLip k L M : ℝ≥0) : ℝ) ^ 2 /
    √(2 / Real.pi)

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)

/-- **The R6 constant** for resolvent bound `Λ`:
`rateCtot · rateGamma^{-2/11} · 2^{1/22} / k⁴` at the explicit `D, K`. -/
def explicitRateConst2D (L M : ℝ≥0) (Λ : ℝ) : ℝ :=
  rateCtot hk hρ M Λ (explicitPairD2D k ρ L M) (explicitPairK2D k ρ L M) *
    rateGamma k ρ ^ (-(2 / 11 : ℝ)) * 2 ^ (1 / 22 : ℝ) / k ^ 4

/-- **The explicit stability constant** `C(k, ρ, L, M)`: the R6 constant at the explicit resolvent
bound `explicitResolventBound2D k hρ M` of rung R7. -/
def explicitStabilityConst2D (L M : ℝ≥0) : ℝ :=
  explicitRateConst2D hk hρ L M (explicitResolventBound2D k hρ M)

include hρ in
theorem explicitPairD2D_nonneg (L M : ℝ≥0) : 0 ≤ explicitPairD2D k ρ L M :=
  pairConst_nonneg (by linarith) _ (cutPotBound k M).2

include hρ in
theorem explicitPairK2D_nonneg (L M : ℝ≥0) : 0 ≤ explicitPairK2D k ρ L M := by
  have : 0 < ρ + 1 + 2 := by linarith
  unfold explicitPairK2D; positivity

theorem explicitRateConst2D_nonneg (L M : ℝ≥0) (Λ : ℝ) :
    0 ≤ explicitRateConst2D hk hρ L M Λ := by
  have hD := explicitPairD2D_nonneg (k := k) (ρ := ρ) hρ L M
  have hK := explicitPairK2D_nonneg (k := k) (ρ := ρ) hρ L M
  have hCtot : 0 ≤ rateCtot hk hρ M Λ (explicitPairD2D k ρ L M) (explicitPairK2D k ρ L M) := by
    have := Real.pi_pos; unfold rateCtot; positivity
  have hγ := rateGamma_pos hk hρ
  unfold explicitRateConst2D; positivity

theorem explicitStabilityConst2D_nonneg (L M : ℝ≥0) : 0 ≤ explicitStabilityConst2D hk hρ L M :=
  explicitRateConst2D_nonneg hk hρ L M _

end Constants

/-! ### R5 with explicit `D, K` -/

section Assembly
variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **R5 with explicit constants.** `integral_norm_sq_sub_le_of_noisy_farField_explicitT` with
`∃ D K` replaced by `explicitPairD2D k ρ L M`, `explicitPairK2D k ρ L M`: for all `η₁, η₂` of the
class with far fields within `δ` and every `τ ≥ noisyThreshold2D k ρ M`,
`k⁴ ‖η₁ - η₂‖²_{L²} ≤ 8 R² ((2τ/π)(k² β + D τ^{-12/11}))² + K/√τ`. -/
theorem integral_norm_sq_sub_le_of_noisy_farField_explicitDK (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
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
            explicitPairD2D k ρ L M * τ ^ (-(12 / 11 : ℝ)))) ^ 2 +
            explicitPairK2D k ρ L M / √τ := by
  intro η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hdata τ hτ
  set R : ℝ := ρ + 1 + 2 with hRdef
  have hR : 0 < R := by linarith
  have hρR : ρ + 1 ≤ R := by linarith
  set Cv : ℝ≥0 := linCutLip k L M with hCvdef
  set Mv : ℝ≥0 := cutPotBound k M with hMvdef
  have hmain := integral_norm_sq_le_of_pairing_explicit hR Cv Mv
  set T : ℝ := cgoThreshold R Mv with hTdef
  have hT1 : 1 ≤ T := one_le_cgoThreshold R Mv
  have hT := norm_cgoOp_le_explicit hR Mv
  set V₁ : ℂ → ℂ := linCutPot (ρ + 1) k η₁ with hV₁def
  set V₂ : ℂ → ℂ := linCutPot (ρ + 1) k η₂ with hV₂def
  have hB₁ : IsLipB R Cv Mv V₁ := isLipB_linCutPot k hL₁ hM₁
  have hB₂ : IsLipB R Cv Mv V₂ := isLipB_linCutPot k hL₂ hM₂
  have hV₁ : Measurable V₁ := hB₁.lipschitz.continuous.measurable
  have hMv₁ : ∀ z, ‖V₁ z‖ ≤ Mv := hB₁.bound
  have hW : Measurable (fun z => conj (V₂ z)) :=
    (Complex.continuous_conj.comp hB₂.lipschitz.continuous).measurable
  have hMW : ∀ z, ‖conj (V₂ z)‖ ≤ Mv := fun z => by rw [Complex.norm_conj]; exact hB₂.bound z
  have hdiff : ∀ z, V₁ z - V₂ z = ((k : ℂ) ^ 2) * (η₁ z - η₂ z) := fun z => by
    by_cases hz : z ∈ disc (ρ + 1)
    · rw [hV₁def, hV₂def, linCutPot_eq k η₁ hz, linCutPot_eq k η₂ hz, helmholtzPot,
        helmholtzPot]; ring
    · have hz' : z ∉ disc ρ := fun h => hz (Metric.ball_subset_ball (by linarith) h)
      simp [hV₁def, hV₂def, linCutPot, helmholtzPot, isLipc_eq_zero h₁ hz',
        isLipc_eq_zero h₂ hz']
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
    isWeakSol_restrict hρR (hv₁R i) fun z hz => linCutPot_eq k η₁ hz
  have hv₂ : ∀ j : ι₂, IsWeakSol (ρ + 1) (helmholtzPot k η₂) (v₂ j) := fun j =>
    isWeakSol_restrict hρR (isWeakSol_conj (hw₂R j)) fun z hz => linCutPot_eq k η₂ hz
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

/-! ### R6 and the headline with the explicit constant -/

section Rate
variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **R6 with the explicit constant.** For the R5 class with resolvent norms `≤ Λ`, far fields
within `δ ≤ logRateNoiseLevel2D hk hρ M Λ` give
`‖η₁ - η₂‖²_{L²} ≤ explicitRateConst2D hk hρ L M Λ · (log 1/δ)^{-1/22}`. -/
theorem integral_norm_sq_sub_le_log_rate_explicitC (hρ : 0 < ρ) (L M : ℝ≥0) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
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
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        explicitRateConst2D hk hρ L M Λ * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  intro η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hδ hδ₀ hdata
  set D : ℝ := explicitPairD2D k ρ L M with hDdef
  set K : ℝ := explicitPairK2D k ρ L M with hKdef
  have hK : 0 ≤ K := explicitPairK2D_nonneg hρ L M
  set T : ℝ := noisyThreshold2D k ρ M with hTdef
  have hT1 : 1 ≤ T := one_le_cgoThreshold _ _
  have hCtot : 0 ≤ rateCtot hk hρ M Λ D K := by
    have := Real.pi_pos; unfold rateCtot; positivity
  have hℓ : rateLogThreshold hk hρ M Λ T ≤ Real.log δ⁻¹ := by
    have := Real.log_le_log hδ hδ₀
    rw [logRateNoiseLevel2D, Real.log_exp] at this
    rw [Real.log_inv]; linarith
  obtain ⟨τ, hτT, hβ, hτr⟩ := exists_cgo_parameter hk hρ M.2 hΛ hδ hℓ
  have hβ0 := unifPairingBound2D_nonneg hk ρ hρ M.2 hΛ
    (mul_nonneg (norm_nonneg (oneLp (ρ + 1 + 2))) (cgoSize_nonneg (ρ + 1 + 2) τ))
    (cgoSize_nonneg (ρ + 1 + 2) τ) δ
  have hm := integral_norm_sq_sub_le_of_noisy_farField_explicitDK hk hρ L M hΛ η₁ η₂ h₁ h₂ hL₁
    hL₂ hM₁ hM₂ hp₁ hp₂ hΛ₁ hΛ₂ δ hdata τ hτT
  have hfin := le_rpow_of_main_ineq (hT1.trans hτT) hK hβ0
    (by positivity : (0 : ℝ) < 2 * (3 * (ρ + 1 + 2)) ^ 2) (by simpa only [mul_assoc] using hβ) hm
  have hk4 : 0 < k ^ 4 := by positivity
  rw [explicitRateConst2D, ← hDdef, ← hKdef, div_mul_eq_mul_div, le_div_iff₀ hk4, mul_comm]
  calc k ^ 4 * ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤ rateCtot hk hρ M Λ D K * τ ^ (-(2 / 11 : ℝ)) := hfin
    _ ≤ rateCtot hk hρ M Λ D K * (rateGamma k ρ ^ (-(2 / 11 : ℝ)) * (2 ^ (1 / 22 : ℝ) *
        (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)))) := mul_le_mul_of_nonneg_left hτr hCtot
    _ = _ := by ring

include hk in
/-- **Rung AB4-R9: 2D noisy plane-wave stability with explicit constant and noise level.** For
`k > 0`, `ρ > 0`, `L, M ≥ 0`, all Lipschitz contrasts `η₁, η₂` with compact support in `D_ρ`,
`Lip ηⱼ ≤ L`, `|ηⱼ| ≤ M`, passive (`Im ηⱼ ≥ 0`), and plane-wave far fields within `δ` on
`S¹ × S¹`, where `0 < δ ≤ explicitNoiseLevel2D hk hρ M`:
`∫ |η₁ - η₂|² ≤ explicitStabilityConst2D hk hρ L M · (log 1/δ)^{-1/22}`. Both the constant and
the noise level are named definitions; no existential is left. -/
theorem integral_norm_sq_sub_le_log_rate_explicit_const (hρ : 0 < ρ) (L M : ℝ≥0) :
    ∀ η₁ η₂ : ℂ → ℂ, IsLipc ρ η₁ → IsLipc ρ η₂ →
      LipschitzWith L η₁ → LipschitzWith L η₂ →
      (∀ z, ‖η₁ z‖ ≤ M) → (∀ z, ‖η₂ z‖ ≤ M) →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      ∀ δ : ℝ, 0 < δ → δ ≤ explicitNoiseLevel2D hk hρ M → (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
          lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
            (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
          δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        explicitStabilityConst2D hk hρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  intro η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂
  have hΛ : ∀ η : ℂ → ℂ, IsLipc ρ η → (∀ z, ‖η z‖ ≤ M) → (∀ z, 0 ≤ (η z).im) →
      ‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η))‖ ≤
        explicitResolventBound2D k hρ M := fun η h hM hp =>
    norm_lsResolvent2D_le_explicit hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ
      (contrastLp ρ η) M.2 (contrastLp_bdd_of_isBddc (isBddc_of_isLipc h) hM)
      (contrastLp_passive_of_isBddc (isBddc_of_isLipc h) hp)
  exact integral_norm_sq_sub_le_log_rate_explicitC hk hρ L M
    (explicitResolventBound2D_pos hρ hk M.2).le η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂
    (hΛ η₁ h₁ hM₁ hp₁) (hΛ η₂ h₂ hM₂ hp₂)

end Rate

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
