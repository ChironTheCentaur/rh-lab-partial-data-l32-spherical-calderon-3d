/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Data.Nat.Log
public import MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

/-!
# Regularity-Blind Adaptive Lepskii Parameter Selection for Diffraction Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 22**: removes the **last a-priori regularity parameter (`α`, `S_H`)**
from Stage 1 of the closed-form nonlinear diffraction tomography solver (`∀ d ≥ 3`), constructing
a **100% data-driven, regularity-blind, integral-free, measurability-free dyadic Lepskii balancing
reconstructor** `adaptiveLepskiiClosedFormReconND`:
- Takes **ZERO knowledge of the Sobolev smoothness `α > 0` or Sobolev norm `S_H ≥ 0`**!
- Evaluates ONLY finitely many scalar far-field readings on a nested polylogarithmic dyadic lattice
  grid (`(2 K_J + 1)^d · M₁ · M₂ ≤ C · (log(1/δ))^{1 + d/2}`), using ZERO continuous integrals and
  ZERO measurability/integrability/continuity hypotheses on `A_noisy`!
- Achieves **exact oracle Mandache minimax optimality**
  `‖ℛ_Lepskii(A_noisy) - η_L2‖ ≤ C_adapt(α, S_H) · (log(1/δ))^{-(α / (2α + d))}`
  **simultaneously for EVERY unknown `α > 0` and EVERY unknown `S_H ≥ 0`**!
- Automatically warm-starts **Step 21's 100% finite-dimensional projected Galerkin–Neumann
  Stage-2 solver** (`ZERO Ring.inverse`!), recovering any contrast in the basin to the pure
  optimal linear noise floor `≤ 10 κ δ_gn` in `O(log(1 / δ_gn))` finite-dimensional steps!

## Main Results

1. **Abstract Normed-Space Lepskii Balancing Principle (`Section 1`):**
   - `lepskiiAdmissibleSet`, `self_mem_lepskiiAdmissibleSet`, `lepskiiSelectIndex`: fully
     data-driven minimum admissible resolution level `ĵ ∈ {0, ..., J}`.
   - `lepskii_oracle_bound`: for EVERY unknown monotone decreasing bias `b` and EVERY known
     monotone increasing variance `σ` with `‖u_j - η‖ ≤ b(j) + σ(j)` (`∀ j ≤ J`), any balanced
     oracle index `j_* ≤ J` (`b(j_*) ≤ σ(j_*)`) guarantees `ĵ ≤ j_*` AND `‖u_{ĵ} - η‖ ≤ 6 σ(j_*)`!
2. **Regularity-Blind Fully Discrete Dyadic Lepskii Reconstructor (`Section 2`, `∀ d ≥ 3`):**
   - `norm_fullyDiscreteSynthL2ND_cube_general_sub_le`: sharp dimension-free `∀ K : ℕ` Parseval
     bound `L^α S_H / (K + 1)^α + ((2K + 1) / L)^{d/2} · ε` with ZERO hypotheses on `F_est`.
   - `adaptiveFourierErrorConstND`, `adaptiveLatticeOrder`, `adaptiveMaxLatticeOrderND`,
     `adaptiveDyadicHorizonND`, `adaptiveCandidateReconND`, `adaptiveNoiseBoundND`,
     `adaptiveLepskiiIndexND`, `adaptiveLepskiiClosedFormReconND` (ZERO `α`, ZERO `S_H`!).
   - `adaptiveLepskii_total_samples_le`: polylogarithmic total sample complexity
     `O((log(1 / δ))^{1 + d / 2})` across the entire dyadic family.
   - `adaptiveLepskiiClosedFormReconND_oracle_rate` and
     `adaptiveLepskiiClosedFormReconND_tendsto_zero`: simultaneous Mandache-optimal
     `O((log(1 / δ))^{-(α / (2α + d))})` convergence for EVERY unknown `α > 0` and `S_H ≥ 0`!
3. **End-to-End Regularity-Blind Stage 1 → 100% Finite-Dim Galerkin Stage 2 (`Section 3`):**
   - `twoStageAdaptiveGalerkinReconND`, `twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND`, and
     `twoStage_adaptiveLepskii_optimal_linear_floor_ND`: couples regularity-blind Stage 1 directly
     into Step 21's finite-dimensional `N`-term polynomial Galerkin Stage 2 (`≤ 10 κ δ_gn`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

/-!
## Section 1: Abstract Normed-Space Lepskii Balancing Principle
-/

section AbstractLepskiiPrinciple

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Data-Driven Lepskii Admissible Index Set:**
all indices `j ∈ {0, ..., J}` consistent with every finer resolution `m ∈ {j, ..., J}` within the
known tolerance `‖u j - u m‖ ≤ 4 * σ m`. Uses **ZERO knowledge** of the bias `b`! -/
def lepskiiAdmissibleSet (u : ℕ → E) (σ : ℕ → ℝ) (J : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range (J + 1)).filter
    (fun j => ∀ m ∈ Finset.range (J + 1), j ≤ m → ‖u j - u m‖ ≤ 4 * σ m)

theorem mem_lepskiiAdmissibleSet {u : ℕ → E} {σ : ℕ → ℝ} {J j : ℕ} :
    j ∈ lepskiiAdmissibleSet u σ J ↔
      j ≤ J ∧ ∀ m : ℕ, m ≤ J → j ≤ m → ‖u j - u m‖ ≤ 4 * σ m := by
  classical
  unfold lepskiiAdmissibleSet
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The maximal resolution `J` is ALWAYS admissible whenever `0 ≤ σ J`, guaranteeing that the
Lepskii selection set is unconditionally nonempty. -/
theorem self_mem_lepskiiAdmissibleSet (u : ℕ → E) (σ : ℕ → ℝ) (J : ℕ) (hσJ : 0 ≤ σ J) :
    J ∈ lepskiiAdmissibleSet u σ J := by
  rw [mem_lepskiiAdmissibleSet]
  refine ⟨le_rfl, fun m hm hJm => ?_⟩
  have heq : m = J := le_antisymm hm hJm
  subst heq
  rw [sub_self, norm_zero]
  linarith

/-- **Data-Driven Lepskii Parameter Selector `ĵ ∈ {0, ..., J}`:**
chooses the coarsest (smallest) resolution index `ĵ` in `lepskiiAdmissibleSet u σ J`. -/
def lepskiiSelectIndex (u : ℕ → E) (σ : ℕ → ℝ) (J : ℕ) (hσJ : 0 ≤ σ J) : ℕ :=
  (lepskiiAdmissibleSet u σ J).min' ⟨J, self_mem_lepskiiAdmissibleSet u σ J hσJ⟩

theorem lepskiiSelectIndex_mem (u : ℕ → E) (σ : ℕ → ℝ) (J : ℕ) (hσJ : 0 ≤ σ J) :
    lepskiiSelectIndex u σ J hσJ ∈ lepskiiAdmissibleSet u σ J :=
  Finset.min'_mem _ _

theorem lepskiiSelectIndex_le_horizon (u : ℕ → E) (σ : ℕ → ℝ) (J : ℕ) (hσJ : 0 ≤ σ J) :
    lepskiiSelectIndex u σ J hσJ ≤ J :=
  (mem_lepskiiAdmissibleSet.mp (lepskiiSelectIndex_mem u σ J hσJ)).1

/-- **ABSTRACT LEPSKII ORACLE INEQUALITY:**
for ANY unknown target `η : E`, ANY unknown monotone decreasing bias bound `b : ℕ → ℝ`, and ANY
known monotone increasing variance bound `σ : ℕ → ℝ` satisfying `‖u j - η‖ ≤ b j + σ j` for all
`j ≤ J`: for EVERY balanced oracle index `j_star ≤ J` with `b j_star ≤ σ j_star`, the purely
data-driven Lepskii selector `ĵ` satisfies:
1. `ĵ ≤ j_star`;
2. `‖u ĵ - η‖ ≤ 6 * σ j_star`! -/
theorem lepskii_oracle_bound {u : ℕ → E} {b σ : ℕ → ℝ} {J j_star : ℕ} {η : E}
    (hσJ : 0 ≤ σ J)
    (hσ_mono : ∀ ⦃j m : ℕ⦄, j ≤ m → m ≤ J → σ j ≤ σ m)
    (hb_mono : ∀ ⦃j m : ℕ⦄, j ≤ m → m ≤ J → b m ≤ b j)
    (herr : ∀ j : ℕ, j ≤ J → ‖u j - η‖ ≤ b j + σ j)
    (hj_le : j_star ≤ J) (hbal : b j_star ≤ σ j_star) :
    lepskiiSelectIndex u σ J hσJ ≤ j_star ∧
      ‖u (lepskiiSelectIndex u σ J hσJ) - η‖ ≤ 6 * σ j_star := by
  have hj_mem : j_star ∈ lepskiiAdmissibleSet u σ J := by
    rw [mem_lepskiiAdmissibleSet]
    refine ⟨hj_le, fun m hm hjm => ?_⟩
    have hbm : b m ≤ σ m := ((hb_mono hjm hm).trans hbal).trans (hσ_mono hjm hm)
    have hσjm : σ j_star ≤ σ m := hσ_mono hjm hm
    have htri : ‖u j_star - u m‖ ≤ ‖u j_star - η‖ + ‖u m - η‖ := by
      have hdecomp : u j_star - u m = (u j_star - η) - (u m - η) := by abel
      rw [hdecomp]
      exact norm_sub_le _ _
    have hj_err := herr j_star hj_le
    have hm_err := herr m hm
    linarith
  have hjhat_le : lepskiiSelectIndex u σ J hσJ ≤ j_star :=
    Finset.min'_le _ _ hj_mem
  have hjhat_adm := mem_lepskiiAdmissibleSet.mp (lepskiiSelectIndex_mem u σ J hσJ)
  have hdiff : ‖u (lepskiiSelectIndex u σ J hσJ) - u j_star‖ ≤ 4 * σ j_star :=
    hjhat_adm.2 j_star hj_le hjhat_le
  have htri : ‖u (lepskiiSelectIndex u σ J hσJ) - η‖ ≤
      ‖u (lepskiiSelectIndex u σ J hσJ) - u j_star‖ + ‖u j_star - η‖ := by
    have hdecomp : u (lepskiiSelectIndex u σ J hσJ) - η =
        (u (lepskiiSelectIndex u σ J hσJ) - u j_star) + (u j_star - η) := by abel
    rw [hdecomp]
    exact norm_add_le _ _
  have hj_err := herr j_star hj_le
  exact ⟨hjhat_le, by linarith⟩

end AbstractLepskiiPrinciple

/-!
## Section 2: Regularity-Blind Fully Discrete Dyadic Lepskii Reconstructor (`∀ d ≥ 3`)
-/

section RegularityBlindLepskiiReconND

/-- **Dimension-Free General `∀ K : ℕ` Parseval Lattice Synthesis Bound (`ZERO` Hypotheses on
`F_est`):**
for EVERY `K : ℕ` (including `K = 0`), EVERY `d : ℕ`, EVERY periodic `H^α(Q_L)` contrast `η`,
and EVERY arbitrary `F_est : Rd d → ℂ` with uniform error `≤ ε` on `latticeCubeND d K`:
```
‖fullyDiscreteSynthL2ND hL (latticeCubeND d K) F_est - contrastExtL2ND η‖
  ≤ L^α · S_H / (K + 1)^α + ((2 K + 1) / L)^{d / 2} · ε.
```
-/
theorem norm_fullyDiscreteSynthL2ND_cube_general_sub_le {d : ℕ}
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {α S_H ε : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hε : 0 ≤ ε)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (K : ℕ) (F_est : Rd d → ℂ)
    (hF_err : ∀ m ∈ latticeCubeND d K,
      ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ≤ ε) :
    ‖fullyDiscreteSynthL2ND (by linarith : 0 < L) (latticeCubeND d K) F_est -
        contrastExtL2ND hX hR hXsub η‖ ≤
      L ^ α * S_H / ((K + 1 : ℕ) : ℝ) ^ α +
        (((2 * K + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε := by
  have hL : 0 < L := by linarith
  set S := latticeCubeND d K
  set K1 : ℝ := ((K + 1 : ℕ) : ℝ)
  have hK1_pos : 0 < K1 := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hratio_pos : 0 < K1 / L := div_pos hK1_pos hL
  -- Term 1: finite lattice cube estimation error squared.
  have hterm1 : (L ^ d)⁻¹ * ∑ m ∈ S,
        ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
      ((((2 * K + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε) ^ 2 := by
    have hsum_le : ∑ m ∈ S,
          ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
        ((S.card : ℕ) : ℝ) * ε ^ 2 := by
      calc ∑ m ∈ S,
            ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
          ≤ ∑ _m ∈ S, ε ^ 2 :=
            Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hF_err m hm) 2
        _ = ((S.card : ℕ) : ℝ) * ε ^ 2 := by simp
    have hcard_eq : ((S.card : ℕ) : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ d := by
      dsimp only [S]
      rw [card_latticeCubeND]
      push_cast
      rfl
    have hbase_nn : 0 ≤ ((2 * K + 1 : ℕ) : ℝ) / L := by positivity
    have hsq_rpow : ((((2 * K + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2)) ^ 2 =
        (((2 * K + 1 : ℕ) : ℝ) / L) ^ d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]
      have hd2 : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
      rw [hd2, Real.rpow_natCast]
    calc (L ^ d)⁻¹ * ∑ m ∈ S,
            ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
        ≤ (L ^ d)⁻¹ * (((S.card : ℕ) : ℝ) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((2 * K + 1 : ℕ) : ℝ) / L) ^ d * ε ^ 2 := by
          rw [hcard_eq, div_pow]; ring
      _ = ((((2 * K + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε) ^ 2 := by
          rw [mul_pow, hsq_rpow]
  -- Term 2: sharp dimension-free periodic `H^α(Q_L)` tail outside `[-K, K]^d`.
  have hterm2 :
      L ^ d * ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
      (L ^ α * S_H / K1 ^ α) ^ 2 := by
    have hpt : ∀ m : Fin d → ℤ,
        ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
        ((L / K1) ^ (2 * α)) *
          (‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := fun m => by
      by_cases hm : m ∈ S
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
        positivity
      · rw [Set.indicator_of_mem (Set.mem_compl hm)]
        have hnorm_ge : K1 / L ≤ ‖latticeFreqND L m‖ := by
          simpa [K1, Nat.cast_add, Nat.cast_one] using
            div_le_norm_latticeFreqND_of_notMem_latticeCubeND hL hm
        have hpow_ge : (K1 / L) ^ (2 * α) ≤ ‖latticeFreqND L m‖ ^ (2 * α) :=
          Real.rpow_le_rpow hratio_pos.le hnorm_ge (by positivity)
        have hprod_ge : 1 ≤ (L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α) := by
          have h1 : (L / K1) ^ (2 * α) * (K1 / L) ^ (2 * α) = 1 := by
            rw [← Real.mul_rpow (div_nonneg hL.le hK1_pos.le) hratio_pos.le]
            have hinv : (L / K1) * (K1 / L) = 1 := by field_simp [hL.ne', hK1_pos.ne']
            rw [hinv, Real.one_rpow]
          calc (1 : ℝ) = (L / K1) ^ (2 * α) * (K1 / L) ^ (2 * α) := h1.symm
            _ ≤ (L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α) :=
                mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (div_nonneg hL.le hK1_pos.le) _)
        calc ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
            = 1 * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 :=
              (one_mul _).symm
          _ ≤ ((L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α)) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
          _ = (L / K1) ^ (2 * α) * (‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by ring
    have hind_sum : Summable (fun m : Fin d → ℤ =>
        ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m) :=
      Summable.of_nonneg_of_le
        (fun m => Set.indicator_nonneg (fun _ _ => sq_nonneg _) m) hpt
        (hsob_sum.mul_left _)
    have htsum_le := hind_sum.tsum_le_tsum hpt (hsob_sum.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hsq_rhs : (L / K1) ^ (2 * α) * S_H ^ 2 = (L ^ α * S_H / K1 ^ α) ^ 2 := by
      rw [div_pow, mul_pow, Real.div_rpow hL.le hK1_pos.le,
        mul_comm (2 : ℝ) α, Real.rpow_mul hL.le, Real.rpow_mul hK1_pos.le,
        Real.rpow_two, Real.rpow_two]
      ring
    calc L ^ d * ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
            (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m
        ≤ L ^ d * ((L / K1) ^ (2 * α) * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = (L / K1) ^ (2 * α) * (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by ring
      _ ≤ (L / K1) ^ (2 * α) * S_H ^ 2 :=
          mul_le_mul_of_nonneg_left hsob_le (Real.rpow_nonneg (div_nonneg hL.le hK1_pos.le) _)
      _ = (L ^ α * S_H / K1 ^ α) ^ 2 := hsq_rhs
  set A : ℝ := (((2 * K + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε
  set B : ℝ := L ^ α * S_H / K1 ^ α
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hsq_le :
      ‖fullyDiscreteSynthL2ND hL S F_est - contrastExtL2ND hX hR hXsub η‖ ^ 2 ≤ (B + A) ^ 2 := by
    rw [norm_fullyDiscreteSynthL2ND_sub_sq hX hR hXsub hRL η S F_est]
    nlinarith [hterm1, hterm2, mul_nonneg hA_nn hB_nn]
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg hB_nn hA_nn)] at hrt

/-- **Regularity-Blind Pointwise 2D DFT Fourier Error Constant `C_F` (ZERO `α`, ZERO `S_H`):**
depends ONLY on geometry `(d, X, R, k, L)` and contrast ceiling `M_η`. -/
def adaptiveFourierErrorConstND (d : ℕ) (X : Set (Rd d)) (R k L M_η : ℝ) : ℝ :=
  let c_recon := realSphereReconRateConst R k
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi

theorem adaptiveFourierErrorConstND_pos {d : ℕ} (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) :
    0 < adaptiveFourierErrorConstND d X R k L M_η := by
  unfold adaptiveFourierErrorConstND
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_pos : 0 < realSphereReconRateConst R k := by
    unfold realSphereReconRateConst; positivity
  have hs_pos : 0 < max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hCamp_nn : 0 ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by positivity
  have hfirst_pos : 0 < (k ^ 2)⁻¹ * (1 / (realSphereReconRateConst R k *
      max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi) +
      18 * (k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)))) := by positivity
  have hsec_nn : 0 ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi := by positivity
  linarith

/-- Dyadic lattice cutoff schedule `K_j := 2^j - 1` (so `K_j + 1 = 2^j` identically!). -/
def adaptiveLatticeOrder (j : ℕ) : ℕ := 2 ^ j - 1

theorem adaptiveLatticeOrder_add_one (j : ℕ) : adaptiveLatticeOrder j + 1 = 2 ^ j := by
  unfold adaptiveLatticeOrder
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  omega

theorem two_mul_adaptiveLatticeOrder_add_one_le (j : ℕ) :
    2 * adaptiveLatticeOrder j + 1 ≤ 2 * 2 ^ j := by
  unfold adaptiveLatticeOrder
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  omega

theorem adaptiveLatticeOrder_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    adaptiveLatticeOrder j₁ ≤ adaptiveLatticeOrder j₂ := by
  unfold adaptiveLatticeOrder
  have hpow : 2 ^ j₁ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- **Regularity-Blind Maximum Valid Lattice Cutoff `K_max(δ)` (ZERO `α`, ZERO `S_H`):**
largest lattice order whose cube `[-K, K]^d` stays strictly inside the valid 2D DFT Fourier ball
`‖ζ‖ ≤ s(δ) / π`. -/
def adaptiveMaxLatticeOrderND (d : ℕ) (R k L δ : ℝ) : ℕ :=
  Nat.floor (L * realSphereReconScaleND R k δ / (Real.pi * Real.sqrt d))

/-- **Regularity-Blind Dyadic Horizon `J(δ) := ⌊log₂(K_max(δ) + 1)⌋` (ZERO `α`, ZERO `S_H`).** -/
def adaptiveDyadicHorizonND (d : ℕ) (R k L δ : ℝ) : ℕ :=
  Nat.log 2 (adaptiveMaxLatticeOrderND d R k L δ + 1)

theorem adaptiveLatticeOrder_le_max_of_le_horizon {d : ℕ} {R k L δ : ℝ} {j : ℕ}
    (hj : j ≤ adaptiveDyadicHorizonND d R k L δ) :
    adaptiveLatticeOrder j ≤ adaptiveMaxLatticeOrderND d R k L δ := by
  have h1 : 2 ^ j ≤ 2 ^ adaptiveDyadicHorizonND d R k L δ :=
    Nat.pow_le_pow_right (by norm_num) hj
  have h2 : 2 ^ adaptiveDyadicHorizonND d R k L δ ≤ adaptiveMaxLatticeOrderND d R k L δ + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have h3 : 2 ^ j ≤ adaptiveMaxLatticeOrderND d R k L δ + 1 := h1.trans h2
  unfold adaptiveLatticeOrder
  omega

/-- **Regularity-Blind Dyadic Candidate Family `u_j` (`0 ≤ j ≤ J(δ)`, ZERO `α`, ZERO `S_H`):**
evaluates Step 20's 100% integral-free, measurability-free finite-sum reconstructor at dyadic
lattice resolution `K_j = 2^j - 1`. -/
def adaptiveCandidateReconND {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    (R k δ : ℝ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (j : ℕ) : L2R d :=
  fullyDiscreteClosedFormReconND hd hL k (realSphereReconScaleND R k δ)
    (adaptiveLatticeOrder j) (realSphereReconOrder1ND R k δ)
    (realSphereReconOrder2ND R k δ) A_noisy

/-- **KNOWN Regularity-Blind Variance/Noise Profile `σ(j)` (ZERO `α`, ZERO `S_H`):**
`σ(j) := (2 / L)^{d / 2} · (C_F / s(δ)) · (2^j)^{d / 2}`. -/
def adaptiveNoiseBoundND (d : ℕ) (X : Set (Rd d)) (R k L M_η δ : ℝ) (j : ℕ) : ℝ :=
  (2 / L) ^ ((d : ℝ) / 2) *
    (adaptiveFourierErrorConstND d X R k L M_η / realSphereReconScaleND R k δ) *
    ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)

theorem adaptiveNoiseBoundND_nonneg {d : ℕ} (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ) (j : ℕ) :
    0 ≤ adaptiveNoiseBoundND d X R k L M_η δ j := by
  unfold adaptiveNoiseBoundND
  have hCF : 0 < adaptiveFourierErrorConstND d X R k L M_η :=
    adaptiveFourierErrorConstND_pos X hR hk hL hM_η
  have hs_nn : 0 ≤ realSphereReconScaleND R k δ := Real.sqrt_nonneg _
  positivity

theorem adaptiveNoiseBoundND_mono {d : ℕ} (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ) {j m : ℕ} (hjm : j ≤ m) :
    adaptiveNoiseBoundND d X R k L M_η δ j ≤ adaptiveNoiseBoundND d X R k L M_η δ m := by
  unfold adaptiveNoiseBoundND
  have hCF : 0 < adaptiveFourierErrorConstND d X R k L M_η :=
    adaptiveFourierErrorConstND_pos X hR hk hL hM_η
  have hs_nn : 0 ≤ realSphereReconScaleND R k δ := Real.sqrt_nonneg _
  have hpow : ((2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
  have hrpow : ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ m) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hpre : 0 ≤ (2 / L) ^ ((d : ℝ) / 2) *
      (adaptiveFourierErrorConstND d X R k L M_η / realSphereReconScaleND R k δ) := by positivity
  exact mul_le_mul_of_nonneg_left hrpow hpre

/-- **REGULARITY-BLIND ADAPTIVE LEPSKII INDEX `ĵ` (`ZERO α`, `ZERO S_H`, `ZERO` Integrals):**
selects the data-driven resolution `ĵ ∈ {0, ..., J(δ)}` solely from raw discrete noisy samples
`A_noisy` and the known geometry/noise level `(X, R, k, L, M_η, δ)`. -/
def adaptiveLepskiiIndexND {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) : ℕ :=
  lepskiiSelectIndex
    (adaptiveCandidateReconND hd hL R k δ A_noisy)
    (adaptiveNoiseBoundND d X R k L M_η δ)
    (adaptiveDyadicHorizonND d R k L δ)
    (adaptiveNoiseBoundND_nonneg X hR hk hL hM_η δ _)

/-- **REGULARITY-BLIND ADAPTIVE LEPSKII CLOSED-FORM RECONSTRUCTOR (`∀ d ≥ 3`, ZERO `α`,
ZERO `S_H`, ZERO Continuous Integrals, ZERO Measurability Hypotheses on `A_noisy`!):**
evaluates the finite-sum 2D DFT × `d`-dim lattice FFT reconstructor at the data-driven Lepskii
resolution `K_{ĵ} = 2^{ĵ} - 1`. -/
def adaptiveLepskiiClosedFormReconND {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) : L2R d :=
  adaptiveCandidateReconND hd hL R k δ A_noisy
    (adaptiveLepskiiIndexND hd X hR hk hL hM_η δ A_noisy)

theorem adaptiveLepskiiIndexND_le_horizon {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d)) {R k L M_η : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) :
    adaptiveLepskiiIndexND hd X hR hk hL hM_η δ A_noisy ≤
      adaptiveDyadicHorizonND d R k L δ :=
  lepskiiSelectIndex_le_horizon _ _ _ _

/-- Regularity-blind polylogarithmic total measurement-complexity constant across the ENTIRE
nested dyadic Lepskii family (`0 ≤ j ≤ J(δ)`). -/
def adaptiveTotalSamplesConstND (d : ℕ) (R k L : ℝ) : ℝ :=
  (2 * L + 1) ^ d * (Real.pi * Real.sqrt (2 * realSphereReconRateConst R k)) ^ (-(d : ℝ)) *
    dftSampleComplexityConstND R k

/-- **Polylogarithmic Total Physical Measurement Complexity of the Entire Dyadic Lepskii Family
(ZERO `α`, ZERO `S_H`):**
all `J(δ) + 1` nested resolutions share the single discrete measurement cube
`latticeCubeND d (2^{J(δ)} - 1) × [0, M₁) × [0, M₂)`, requiring ONLY
`O((log(1 / δ))^{1 + d / 2})` scalar readings! -/
theorem adaptiveLepskii_total_samples_le {d : ℕ} (hd : 3 ≤ d)
    {R k L M_η δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereReconLogThresholdND R k L M_η) :
    let J := adaptiveDyadicHorizonND d R k L δ
    (((latticeCubeND d (adaptiveLatticeOrder J)).card *
        (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
      adaptiveTotalSamplesConstND d R k L * (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) := by
  intro J
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_ge_pi : Real.pi ≤ s_min := le_max_right _ _
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos hs_min_ge_pi
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [realSphereReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := realSphereReconScaleND R k δ
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hpi_le_s : Real.pi ≤ s := hs_min_ge_pi.trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have h1_le_spi : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hKJ_le : (adaptiveLatticeOrder J : ℝ) ≤ L * (s / Real.pi) := by
    have h1 : (adaptiveLatticeOrder J : ℝ) ≤ (adaptiveMaxLatticeOrderND d R k L δ : ℝ) :=
      Nat.cast_le.mpr (adaptiveLatticeOrder_le_max_of_le_horizon le_rfl)
    have h2 : (adaptiveMaxLatticeOrderND d R k L δ : ℝ) ≤ L * s / (Real.pi * Real.sqrt d) :=
      Nat.floor_le (by positivity)
    have h3 : L * s / (Real.pi * Real.sqrt d) ≤ L * s / Real.pi := by
      have hden : Real.pi ≤ Real.pi * Real.sqrt d := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_left (by positivity) Real.pi_pos hden
    calc (adaptiveLatticeOrder J : ℝ) ≤ L * s / Real.pi := (h1.trans h2).trans h3
      _ = L * (s / Real.pi) := by ring
  have h2K1_le : 2 * (adaptiveLatticeOrder J : ℝ) + 1 ≤ (2 * L + 1) * (s / Real.pi) := by
    nlinarith
  have hcard_le : ((latticeCubeND d (adaptiveLatticeOrder J)).card : ℝ) ≤
      (2 * L + 1) ^ d * (s / Real.pi) ^ d := by
    rw [card_latticeCubeND]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2K1_le d
  have hspi_pow : (s / Real.pi) ^ d =
      (Real.pi * Real.sqrt (2 * c_recon)) ^ (-(d : ℝ)) * (Real.log (1 / δ)) ^ ((d : ℝ) / 2) := by
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 2) * (Real.pi * Real.sqrt (2 * c_recon))⁻¹ := by
      dsimp only [s, realSphereReconScaleND]
      change Real.sqrt (Real.log (1 / δ) / (2 * c_recon)) / Real.pi = _
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_eq_rpow]
      have hsq2c : 0 < Real.sqrt (2 * c_recon) := Real.sqrt_pos.mpr (by positivity)
      field_simp [Real.pi_pos.ne', hsq2c.ne']
    rw [← Real.rpow_natCast (s / Real.pi) d, hs_fact,
      Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
    congr 2
    ring
  have hang := dftRealSphere_angular_sample_complexity_le hR hk hM_η hδ_pos hδ_le
  have hlog_comb : (Real.log (1 / δ)) ^ ((d : ℝ) / 2) * Real.log (1 / δ) =
      (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) := by
    calc (Real.log (1 / δ)) ^ ((d : ℝ) / 2) * Real.log (1 / δ)
        = (Real.log (1 / δ)) ^ (1 : ℝ) * (Real.log (1 / δ)) ^ ((d : ℝ) / 2) := by
          rw [Real.rpow_one, mul_comm]
      _ = (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) := (Real.rpow_add hlog_pos _ _).symm
  rw [Nat.cast_mul]
  calc ((latticeCubeND d (adaptiveLatticeOrder J)).card : ℝ) *
          ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ)
      ≤ ((2 * L + 1) ^ d * (s / Real.pi) ^ d) *
          (dftSampleComplexityConstND R k * Real.log (1 / δ)) :=
        mul_le_mul hcard_le hang (Nat.cast_nonneg _) (by positivity)
    _ = adaptiveTotalSamplesConstND d R k L *
          ((Real.log (1 / δ)) ^ ((d : ℝ) / 2) * Real.log (1 / δ)) := by
        rw [hspi_pow]
        unfold adaptiveTotalSamplesConstND
        dsimp only [c_recon]
        ring
    _ = adaptiveTotalSamplesConstND d R k L * (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) := by
        rw [hlog_comb]

/-- **Per-Level Bias–Variance Error Decomposition Across the Entire Dyadic Family `0 ≤ j ≤ J(δ)`:**
for EVERY unknown `α > 0`, EVERY unknown `S_H ≥ 0`, and EVERY resolution level `j ≤ J(δ)`:
```
‖u_j - η_L2‖ ≤ L^α · S_H / (2^j)^α + σ(j),
```
where `σ(j)` is completely independent of `(α, S_H)`! -/
theorem adaptiveCandidateReconND_error_decomposition {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereReconLogThresholdND R k L M_η)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
            (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ)
    {j : ℕ} (hj : j ≤ adaptiveDyadicHorizonND d R k L δ) :
    ‖adaptiveCandidateReconND hd (by linarith : 0 < L) R k δ A_noisy j -
        contrastExtL2ND hX hR hXsub η‖ ≤
      L ^ α * S_H / ((2 : ℝ) ^ j) ^ α + adaptiveNoiseBoundND d X R k L M_η δ j := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_ge_pi : Real.pi ≤ s_min := le_max_right _ _
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos hs_min_ge_pi
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [realSphereReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := realSphereReconScaleND R k δ
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs_ge_smin
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge_smin
  have hpi_le_s : Real.pi ≤ s := hs_min_ge_pi.trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (2 * c_recon) := Real.sq_sqrt (by positivity)
  have hδ_exp_le : δ * Real.exp (c_recon * s ^ 2) ≤ 1 / (c_recon * s_min * s) := by
    have hc : c_recon * s ^ 2 = Real.log (1 / δ) / 2 := by
      rw [hs_sq]; field_simp [hc_pos.ne']
    have hprod : δ * Real.exp (c_recon * s ^ 2) = (Real.exp (c_recon * s ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_log hδ_pos, ← Real.exp_add]
      congr 1; rw [hc, one_div, Real.log_inv]; ring
    rw [hprod, one_div]
    apply inv_anti₀ (by positivity)
    calc c_recon * s_min * s ≤ c_recon * s * s := by gcongr
      _ = c_recon * s ^ 2 := by ring
      _ ≤ c_recon * s ^ 2 + 1 := by linarith
      _ ≤ Real.exp (c_recon * s ^ 2) := Real.add_one_le_exp _
  set C_amp : ℝ := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  set C_F : ℝ := adaptiveFourierErrorConstND d X R k L M_η
  have hCF_pos : 0 < C_F := adaptiveFourierErrorConstND_pos X hR hk hL hM_η
  set N₁ := realSphereReconOrder1ND R k δ
  set N₂ := realSphereReconOrder2ND R k δ
  -- Pointwise 2D DFT Fourier error `≤ C_F / s` on every lattice mode `m ∈ latticeCubeND d K_j`.
  have hF_err : ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder j),
      ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy (latticeFreqND L m) -
        𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ≤ C_F / s := by
    intro m hm
    have hmJ : m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)) :=
      latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj) hm
    have hK_max : (adaptiveLatticeOrder j : ℝ) ≤ L * s / (Real.pi * Real.sqrt d) :=
      (Nat.cast_le.mpr (adaptiveLatticeOrder_le_max_of_le_horizon hj)).trans
        (Nat.floor_le (by positivity))
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hm_ball : latticeFreqND L m ∈ Metric.closedBall (0 : Rd d) (s / Real.pi) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖latticeFreqND L m‖
          ≤ Real.sqrt d * (adaptiveLatticeOrder j : ℝ) / L :=
            norm_latticeFreqND_le_of_mem_latticeCubeND hL hm
        _ ≤ Real.sqrt d * (L * s / (Real.pi * Real.sqrt d)) / L := by gcongr
        _ = s / Real.pi := by field_simp [hL.ne', Real.pi_pos.ne', hsqd_pos.ne']
    have hρs : Real.pi * (s / Real.pi) ≤ s := by
      rw [mul_div_cancel₀ s Real.pi_pos.ne']
    have hpt := norm_dftRealSphereFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hm_ball
      (fun j' hj' ℓ' hℓ' => hnoise hs_pos m hmJ j' hj' ℓ' hℓ')
    calc ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy (latticeFreqND L m) -
            𝓕 (contrastExtND X η) (latticeFreqND L m)‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (c_recon * s ^ 2) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := hpt
      _ ≤ (k ^ 2)⁻¹ * (1 / (c_recon * s_min * s) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by
          dsimp only [C_F, adaptiveFourierErrorConstND, C_amp, c_recon, s_min]
          field_simp [hs_pos.ne', Real.pi_pos.ne']
  have hgen := norm_fullyDiscreteSynthL2ND_cube_general_sub_le hX hR hXsub hRL η hα hSH
    (by positivity : 0 ≤ C_F / s) hsob_sum hsob_le (adaptiveLatticeOrder j)
    (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy) hF_err
  have hK1_eq : ((adaptiveLatticeOrder j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ j := by
    rw [adaptiveLatticeOrder_add_one]
    push_cast
    rfl
  have hnoise_le :
      (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * (C_F / s) ≤
        adaptiveNoiseBoundND d X R k L M_η δ j := by
    have h2K_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have hnat := two_mul_adaptiveLatticeOrder_add_one_le j
      exact_mod_cast hnat
    have hdiv_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L ≤ (2 / L) * (2 : ℝ) ^ j := by
      calc ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L
          ≤ (2 * (2 : ℝ) ^ j) / L := div_le_div_of_nonneg_right h2K_le hL.le
        _ = (2 / L) * (2 : ℝ) ^ j := by ring
    have hrpow_le : (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) ≤
        (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by
      calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2)
          ≤ ((2 / L) * (2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
    unfold adaptiveNoiseBoundND
    dsimp only [C_F, s]
    calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * (C_F / s)
        ≤ ((2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) * (C_F / s) :=
          mul_le_mul_of_nonneg_right hrpow_le (by positivity)
      _ = (2 / L) ^ ((d : ℝ) / 2) * (C_F / s) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by ring
  unfold adaptiveCandidateReconND fullyDiscreteClosedFormReconND
  rw [hK1_eq] at hgen
  linarith

/-- Unknown-`(α, S_H)` oracle balance ratio (appears ONLY in analysis theorems, NEVER in the
algorithm!). -/
def adaptiveBalanceRatioND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let C_F := adaptiveFourierErrorConstND d X R k L M_η
  (L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F)) ^
    (2 / (2 * α + (d : ℝ)))

/-- Unknown-`(α, S_H)` minimum CGO scale ensuring the oracle index `j_*` lies strictly inside the
data-driven dyadic horizon `J(δ)` (appears ONLY in analysis theorems, NEVER in the algorithm!). -/
def adaptiveMinScaleND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let A_bal := adaptiveBalanceRatioND d X R k L M_η α S_H
  let p := 2 / (2 * α + (d : ℝ))
  max (max s_min (A_bal ^ (-(1 / p))))
    ((8 * Real.pi * Real.sqrt d * A_bal / L) ^ (1 / (1 - p)))

/-- Unknown-`(α, S_H)` asymptotic noise threshold `δ_adapt > 0` for oracle Mandache optimality
(appears ONLY in analysis theorems, NEVER in the algorithm!). -/
def adaptiveLepskiiThresholdND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  Real.exp (-(2 * realSphereReconRateConst R k * (adaptiveMinScaleND d X R k L M_η α S_H) ^ 2))

theorem adaptiveLepskiiThresholdND_pos (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) :
    0 < adaptiveLepskiiThresholdND d X R k L M_η α S_H :=
  Real.exp_pos _

theorem adaptiveLepskiiThresholdND_le_realSphere (d : ℕ) (X : Set (Rd d))
    {R k L M_η α S_H : ℝ} (hR : 0 < R) (hk : k ≠ 0) :
    adaptiveLepskiiThresholdND d X R k L M_η α S_H ≤ realSphereReconLogThresholdND R k L M_η := by
  unfold adaptiveLepskiiThresholdND realSphereReconLogThresholdND
  apply Real.exp_le_exp.mpr
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hc_pos : 0 < realSphereReconRateConst R k := by unfold realSphereReconRateConst; positivity
  have hs_le : max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi ≤
      adaptiveMinScaleND d X R k L M_η α S_H :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hs_nn : 0 ≤ max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    le_trans Real.pi_pos.le (le_max_right _ _)
  have hsq := pow_le_pow_left₀ hs_nn hs_le 2
  nlinarith

/-- Explicit oracle Mandache-optimal constant `C_adapt(d, X, R, k, L, M_η, α, S_H)` achieved
automatically by the regularity-blind Lepskii reconstructor. -/
def adaptiveReconLogConstND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let c_recon := realSphereReconRateConst R k
  let C_F := adaptiveFourierErrorConstND d X R k L M_η
  let A_bal := adaptiveBalanceRatioND d X R k L M_η α S_H
  6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
    (2 * c_recon) ^ (α / (2 * α + (d : ℝ)))

theorem adaptiveReconLogConstND_nonneg {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hM_η : 0 ≤ M_η) (hSH : 0 ≤ S_H) :
    0 ≤ adaptiveReconLogConstND d X R k L M_η α S_H := by
  unfold adaptiveReconLogConstND adaptiveBalanceRatioND
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hc_pos : 0 < realSphereReconRateConst R k := by unfold realSphereReconRateConst; positivity
  have hCF_pos : 0 < adaptiveFourierErrorConstND d X R k L M_η :=
    adaptiveFourierErrorConstND_pos X hR hk hL hM_η
  positivity

/-- **FLAGSHIP REGULARITY-BLIND ORACLE MANDACHE OPTIMALITY THEOREM (`∀ d ≥ 3`):**
ONE SINGLE data-driven, integral-free, measurability-free closed-form reconstructor
`adaptiveLepskiiClosedFormReconND` — taking **ZERO knowledge of `α` or `S_H`** — simultaneously
achieves for **EVERY unknown `α > 0`** and **EVERY unknown `S_H ≥ 0`**:
1. **Polylogarithmic Total Sensor Complexity:**
   `(2 K_J + 1)^d · M₁ · M₂ ≤ C_samp · (log(1 / δ))^{1 + d / 2}`;
2. **Exact Mandache-Optimal Minimax Rate:**
   ```
   ‖adaptiveLepskiiClosedFormReconND hd X hR hk hL hM_η δ A_noisy - contrastExtL2ND η‖
     ≤ C_adapt(d, X, R, k, L, M_η, α, S_H) · (log(1 / δ))^{-(α / (2α + d))}!
   ```
-/
theorem adaptiveLepskiiClosedFormReconND_oracle_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ adaptiveLepskiiThresholdND d X R k L M_η α S_H)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
            (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) :
    let J := adaptiveDyadicHorizonND d R k L δ
    (((latticeCubeND d (adaptiveLatticeOrder J)).card *
        (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
      adaptiveTotalSamplesConstND d R k L * (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) ∧
    ‖adaptiveLepskiiClosedFormReconND hd X hR hk (by linarith : 0 < L) hM_η δ A_noisy -
        contrastExtL2ND hX hR hXsub η‖ ≤
      adaptiveReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro J
  have hL : 0 < L := by linarith
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hδ_rs : δ ≤ realSphereReconLogThresholdND R k L M_η :=
    hδ_le.trans (adaptiveLepskiiThresholdND_le_realSphere d X hR hk)
  refine ⟨adaptiveLepskii_total_samples_le hd hR hk hL hM_η hδ_pos hδ_rs, ?_⟩
  -- Unpack scale `s ≥ s_adapt` and positive balance parameters.
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set C_F := adaptiveFourierErrorConstND d X R k L M_η
  have hCF_pos : 0 < C_F := adaptiveFourierErrorConstND_pos X hR hk hL hM_η
  set A_bal := adaptiveBalanceRatioND d X R k L M_η α S_H
  have hA_pos : 0 < A_bal := by
    dsimp only [A_bal, adaptiveBalanceRatioND]
    exact Real.rpow_pos_of_pos (by positivity) _
  set den : ℝ := 2 * α + (d : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < den := by dsimp only [den]; linarith
  set p : ℝ := 2 / den
  have hp_pos : 0 < p := div_pos (by norm_num) hden_pos
  have h1mp_pos : 0 < 1 - p := by
    dsimp only [p, den]
    rw [sub_pos, div_lt_one hden_pos]
    linarith
  set s_adapt := adaptiveMinScaleND d X R k L M_η α S_H
  have hs_adapt_ge_pi : Real.pi ≤ s_adapt :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hs_adapt_pos : 0 < s_adapt := lt_of_lt_of_le Real.pi_pos hs_adapt_ge_pi
  have hlog_ge : 2 * c_recon * s_adapt ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [adaptiveLepskiiThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := realSphereReconScaleND R k δ
  have hs_ge : s_adapt ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_adapt_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hs_pos : 0 < s := lt_of_lt_of_le hs_adapt_pos hs_ge
  -- Construct the (unknown!) continuous oracle resolution `r_*` and dyadic index `j_*`.
  set r_star : ℝ := A_bal * s ^ p
  have hr_ge1 : 1 ≤ r_star := by
    have hs1 : A_bal ^ (-(1 / p)) ≤ s :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hs1 hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at hpow
    have hexp : -(1 / p) * p = -1 := by field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hA_pos.le
    rwa [mul_inv_cancel₀ hA_pos.ne'] at hmul
  have hr_pos : 0 < r_star := lt_of_lt_of_le one_pos hr_ge1
  set j_star : ℕ := Nat.log 2 (Nat.ceil r_star) + 1
  have hceil_pos : 0 < Nat.ceil r_star := Nat.ceil_pos.mpr hr_pos
  -- Two-sided dyadic bracket: `r_* < 2^{j_*} < 4 · r_*`.
  have hr_lt_pow : r_star < (2 : ℝ) ^ j_star := by
    have h1 : r_star ≤ (Nat.ceil r_star : ℝ) := Nat.le_ceil r_star
    have h2 : Nat.ceil r_star < 2 ^ j_star :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil r_star)
    have h2' : (Nat.ceil r_star : ℝ) < (2 : ℝ) ^ j_star := by exact_mod_cast h2
    exact lt_of_le_of_lt h1 h2'
  have hpow_le_4r : (2 : ℝ) ^ j_star ≤ 4 * r_star := by
    have h1 : 2 ^ Nat.log 2 (Nat.ceil r_star) ≤ Nat.ceil r_star :=
      Nat.pow_log_le_self 2 hceil_pos.ne'
    have h1' : (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) ≤ (Nat.ceil r_star : ℝ) := by
      exact_mod_cast h1
    have h2 : (Nat.ceil r_star : ℝ) < r_star + 1 := Nat.ceil_lt_add_one hr_pos.le
    have hpow_eq : (2 : ℝ) ^ j_star = 2 * (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) := by
      dsimp only [j_star]; rw [pow_succ]; ring
    linarith
  -- Step 1: Verify `j_* ≤ J` (oracle index lies inside the regularity-blind dyadic horizon!).
  have hj_le_J : j_star ≤ J := by
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hs2 : (8 * Real.pi * Real.sqrt d * A_bal / L) ^ (1 / (1 - p)) ≤ s :=
      (le_max_right _ _).trans hs_ge
    have hbase_nn : 0 ≤ 8 * Real.pi * Real.sqrt d * A_bal / L := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hs2 h1mp_pos.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1mp_pos.ne', Real.rpow_one] at hpow
    have hs_split : s ^ (1 - p) * s ^ p = s := by
      rw [← Real.rpow_add hs_pos]; norm_num
    have h4r_le : 4 * r_star ≤ L * s / (Real.pi * Real.sqrt d) := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs_pos.le p)
      rw [hs_split] at hmul
      have h1 : 8 * Real.pi * Real.sqrt d * r_star / L ≤ s := by
        convert hmul using 1
        dsimp only [r_star]
        ring
      have h2 := (div_le_iff₀ hL).mp h1
      rw [le_div_iff₀ (mul_pos Real.pi_pos hsqd_pos)]
      nlinarith [Real.pi_pos, hsqd_pos, hr_pos]
    have hKmax_lt : L * s / (Real.pi * Real.sqrt d) <
        ((adaptiveMaxLatticeOrderND d R k L δ + 1 : ℕ) : ℝ) := by
      unfold adaptiveMaxLatticeOrderND
      push_cast
      exact Nat.lt_floor_add_one _
    have hpow_nat : 2 ^ j_star ≤ adaptiveMaxLatticeOrderND d R k L δ + 1 := by
      have hreal :
          ((2 ^ j_star : ℕ) : ℝ) ≤ ((adaptiveMaxLatticeOrderND d R k L δ + 1 : ℕ) : ℝ) := by
        push_cast at hKmax_lt ⊢
        linarith
      exact Nat.cast_le.mp hreal
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_nat
  -- Step 2: Verify the oracle balance condition `b(j_*) ≤ σ(j_*)`.
  have hbal : L ^ α * S_H / ((2 : ℝ) ^ j_star) ^ α ≤
      adaptiveNoiseBoundND d X R k L M_η δ j_star := by
    have hr_pow : r_star ^ (α + (d : ℝ) / 2) =
        L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s := by
      dsimp only [r_star]
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p),
        ← Real.rpow_mul hs_pos.le]
      have hpmul : p * (α + (d : ℝ) / 2) = 1 := by
        dsimp only [p, den]; field_simp [hden_pos.ne']
      rw [hpmul, Real.rpow_one]
      dsimp only [A_bal, adaptiveBalanceRatioND]
      rw [← Real.rpow_mul (by positivity)]
      have hpmul' : 2 / (2 * α + (d : ℝ)) * (α + (d : ℝ) / 2) = 1 := by
        field_simp [hden_pos.ne']
      rw [hpmul', Real.rpow_one]
    have h2pow_ge : L ^ (α + (d : ℝ) / 2) * S_H / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s ≤
        ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) := by
      have hle1 : L ^ (α + (d : ℝ) / 2) * S_H / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s ≤
          L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s := by
        gcongr; linarith
      have hle2 : r_star ^ (α + (d : ℝ) / 2) ≤ ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) :=
        Real.rpow_le_rpow hr_pos.le hr_lt_pow.le (by positivity)
      exact hle1.trans (hr_pow ▸ hle2)
    have hsplit_2 : ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) =
        ((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) :=
      Real.rpow_add (by positivity) α ((d : ℝ) / 2)
    have hsplit_L : L ^ (α + (d : ℝ) / 2) = L ^ α * L ^ ((d : ℝ) / 2) :=
      Real.rpow_add hL α ((d : ℝ) / 2)
    rw [hsplit_2, hsplit_L] at h2pow_ge
    have h2L : (2 / L) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) :=
      Real.div_rpow (by norm_num) hL.le _
    unfold adaptiveNoiseBoundND
    rw [h2L]
    have h2j_α : 0 < ((2 : ℝ) ^ j_star) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have hLd2 : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL _
    have h2d2 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h2j_α]
    have hmul := mul_le_mul_of_nonneg_left h2pow_ge
      (div_nonneg (mul_nonneg h2d2.le hCF_pos.le) (mul_nonneg hLd2.le hs_pos.le))
    have hlhs_eq :
        ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
          (L ^ α * L ^ ((d : ℝ) / 2) * S_H / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s) =
        L ^ α * S_H := by
      field_simp [h2d2.ne', hCF_pos.ne', hLd2.ne', hs_pos.ne']
    have hrhs_eq :
        ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
          (((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) =
        (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) * (C_F / s) *
          ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j_star) ^ α := by
      field_simp [h2d2.ne', hCF_pos.ne', hLd2.ne', hs_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  -- Step 3: Apply the abstract Lepskii oracle inequality (`‖u_{ĵ} - η‖ ≤ 6 · σ(j_*)`)!
  have horacle := (lepskii_oracle_bound
    (u := adaptiveCandidateReconND hd hL R k δ A_noisy)
    (b := fun j => L ^ α * S_H / ((2 : ℝ) ^ j) ^ α)
    (σ := adaptiveNoiseBoundND d X R k L M_η δ)
    (J := J) (j_star := j_star) (η := contrastExtL2ND hX hR hXsub η)
    (adaptiveNoiseBoundND_nonneg X hR hk hL hM_η δ J)
    (fun j m hjm _ => adaptiveNoiseBoundND_mono X hR hk hL hM_η δ hjm)
    (fun j m hjm _ => by
      have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
      have hrpow : ((2 : ℝ) ^ j) ^ α ≤ ((2 : ℝ) ^ m) ^ α :=
        Real.rpow_le_rpow (by positivity) hpow hα.le
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (by positivity) _) hrpow)
    (fun j hj => adaptiveCandidateReconND_error_decomposition hd hX hR hXsub hk hRL η hM_η hη
      hα hSH hsob_sum hsob_le hδ_pos hδ_rs A_noisy hnoise hj)
    hj_le_J hbal).2
  -- Step 4: Bound `6 · σ(j_*)` by `C_adapt · (log(1 / δ))^{-(α / (2α + d))}`!
  have h6σ_le : 6 * adaptiveNoiseBoundND d X R k L M_η δ j_star ≤
      adaptiveReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hpow_d2 : ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) ≤
        (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2) := by
      calc ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)
          ≤ (4 * (A_bal * s ^ p)) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hpow_le_4r (by positivity)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * (A_bal * s ^ p) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * (A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2)) := by
            rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p)]
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2) := by ring
    have h24_eq : (2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) = (8 / L) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1; ring
    have hs_exp : (s ^ p) ^ ((d : ℝ) / 2) / s =
        (2 * c_recon) ^ (α / (2 * α + (d : ℝ))) *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
      have hexp1 : p * ((d : ℝ) / 2) + -1 = -(2 * α / den) := by
        dsimp only [p, den]; field_simp [hden_pos.ne']; ring
      have h1 : (s ^ p) ^ ((d : ℝ) / 2) / s = s ^ (-(2 * α / den)) := by
        rw [← Real.rpow_mul hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one s,
          ← Real.rpow_add hs_pos, hexp1]
      have hs_rpow : s = (Real.log (1 / δ) / (2 * c_recon)) ^ ((1 : ℝ) / 2) := by
        dsimp only [s, realSphereReconScaleND]
        exact Real.sqrt_eq_rpow _
      rw [h1, hs_rpow, ← Real.rpow_mul (by positivity)]
      have hexp2 : (1 : ℝ) / 2 * -(2 * α / den) = -(α / den) := by ring
      rw [hexp2, Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    unfold adaptiveNoiseBoundND adaptiveReconLogConstND
    dsimp only [C_F, s, A_bal, c_recon]
    calc 6 * ((2 / L) ^ ((d : ℝ) / 2) * (C_F / s) * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2))
        ≤ 6 * ((2 / L) ^ ((d : ℝ) / 2) * (C_F / s) *
            ((4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2))) := by
          gcongr
      _ = 6 * ((2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)) * C_F *
            A_bal ^ ((d : ℝ) / 2) * ((s ^ p) ^ ((d : ℝ) / 2) / s) := by ring
      _ = 6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
            ((2 * c_recon) ^ (α / (2 * α + (d : ℝ))) *
              (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) := by
          rw [h24_eq, hs_exp]
      _ = 6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
            (2 * c_recon) ^ (α / (2 * α + (d : ℝ))) *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by ring
  exact horacle.trans h6σ_le

/-- **Regularity-Blind Zero-Noise Convergence (`∀ d ≥ 3`):**
`adaptiveLepskiiClosedFormReconND ... → contrastExtL2ND η` as `δ → 0⁺` simultaneously for EVERY
unknown `α > 0` and EVERY unknown `S_H ≥ 0`! -/
theorem adaptiveLepskiiClosedFormReconND_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (A_family : ℝ → Rd d → ℝ → ℝ → ℂ)
    (hnoise_all : ∀ {δ : ℝ}, 0 < δ → δ ≤ adaptiveLepskiiThresholdND d X R k L M_η α S_H →
      ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_family δ (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
            (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) :
    Tendsto
      (fun δ : ℝ =>
        ‖adaptiveLepskiiClosedFormReconND hd X hR hk (by linarith : 0 < L) hM_η δ (A_family δ) -
          contrastExtL2ND hX hR hXsub η‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hL : 0 < L := by linarith
  set C := adaptiveReconLogConstND d X R k L M_η α S_H
  set p := α / (2 * α + (d : ℝ))
  have hp_pos : 0 < p := div_pos hα (by positivity)
  have htend : Tendsto (fun δ : ℝ => C * (Real.log (1 / δ)) ^ (-p)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hrpow : Tendsto (fun δ : ℝ => (Real.log (1 / δ)) ^ (-p)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp_pos).comp hlog
    simpa only [mul_zero] using hrpow.const_mul C
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [Ioo_mem_nhdsGT (adaptiveLepskiiThresholdND_pos d X R k L M_η α S_H)] with δ hδ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (adaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub hk hRL η hM_η hη hα hSH
    hsob_sum hsob_le hδ.1 hδ.2.le (A_family δ) (hnoise_all hδ.1 hδ.2.le)).2

end RegularityBlindLepskiiReconND

/-!
## Section 3: Regularity-Blind Stage 1 → 100% Finite-Dimensional Galerkin Stage 2 (`∀ d ≥ 3`)
-/

section AdaptiveTwoStageFiniteDimGalerkinND

/-- Unknown-`(α, S_H)` warm-start threshold guaranteeing Stage 1's regularity-blind Lepskii
reconstructor lands automatically inside Stage 2's Galerkin contraction basin `R_b / 2`. -/
def adaptiveTwoStageWarmStartThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) : ℝ :=
  min (adaptiveLepskiiThresholdND d X R k L M_η α S_H)
    (Real.exp (-((max 1 (2 * adaptiveReconLogConstND d X R k L M_η α S_H / R_b)) ^
      ((2 * α + (d : ℝ)) / α))))

theorem adaptiveTwoStageWarmStartThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) :
    0 < adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b :=
  lt_min (adaptiveLepskiiThresholdND_pos d X R k L M_η α S_H) (Real.exp_pos _)

theorem adaptiveReconLogConstND_mul_rpow_le_half_Rb {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H R_b δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) (hRb : 0 < R_b)
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b) :
    adaptiveReconLogConstND d X R k L M_η α S_H *
      (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) ≤ R_b / 2 := by
  set C := adaptiveReconLogConstND d X R k L M_η α S_H
  have hC_nn : 0 ≤ C := adaptiveReconLogConstND_nonneg X hR hk hL hM_η hSH
  set A := max 1 (2 * C / R_b)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  have hA_ge_ratio : 2 * C / R_b ≤ A := le_max_right _ _
  set p := α / (2 * α + (d : ℝ))
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hp_pos : 0 < p := div_pos hα hden_pos
  have hδ_exp : δ ≤ Real.exp (-(A ^ ((2 * α + (d : ℝ)) / α))) :=
    hδ_le.trans (min_le_right _ _)
  have hlog_ge : A ^ ((2 * α + (d : ℝ)) / α) ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_exp
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) hlog_ge
  have hpow_ge : A ≤ (Real.log (1 / δ)) ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hlog_ge hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at h1
    have hmul : (2 * α + (d : ℝ)) / α * p = 1 := by
      dsimp only [p]; field_simp [hα.ne', hden_pos.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  have hinv_le : (Real.log (1 / δ)) ^ (-p) ≤ A⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ hA_pos hpow_ge
  calc C * (Real.log (1 / δ)) ^ (-p)
      ≤ C * A⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC_nn
    _ ≤ R_b / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hA_pos]
        have h1 := (div_le_iff₀ hRb).mp hA_ge_ratio
        linarith

/-- **EXPLICIT REGULARITY-BLIND STAGE 1 → 100% FINITE-DIMENSIONAL GALERKIN STAGE 2 SOLVER
(`∀ d ≥ 3`):**
- **Stage 1:** `adaptiveLepskiiClosedFormReconND` — **ZERO `α`, ZERO `S_H`, ZERO continuous
  integrals, ZERO measurability hypotheses on `A_noisy`**!
- **Stage 2:** `galerkinGaussNewtonIter` — **100% finite-dimensional** inside `V_{K₂}` using ONLY
  the finite `N_mat`-term polynomial matrix solver (**ZERO `Ring.inverse`**)! -/
def twoStageAdaptiveGalerkinReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η : ℝ} (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (K₂ N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) (n : ℕ) :
    SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let P_K2 := galerkinLatticeProjND hX hL K₂
  let η_coarse :=
    projectToSupportedL2 hX (adaptiveLepskiiClosedFormReconND hd X hR hk hL hM_η δ A_noisy)
  galerkinGaussNewtonIter S K_pg P_K2 N_mat ϕ_data η_coarse n

/-- **END-TO-END REGULARITY-BLIND STAGE 1 → 100% FINITE-DIMENSIONAL GALERKIN STAGE 2 THEOREM
(`∀ d ≥ 3`):**
Stage 1 knows **NEITHER `α` NOR `S_H`**, uses **ZERO continuous integrals** and **ZERO
measurability** on `A_noisy`, and automatically warm-starts Stage 2's 100% finite-dimensional
`N_mat`-term polynomial Galerkin Gauss–Newton (`ZERO Ring.inverse`) inside `V_{K₂}` for EVERY
`K₂ ≥ adaptiveMaxLatticeOrderND d R k L δ` (also regularity-blind!), hitting the optimal linear
+ Galerkin discretization floor in `O(log(1 / floor))` finite-dimensional steps! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η : ℝ} (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < realSphereReconScaleND R k δ),
              ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
              ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
                ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                    (dftNode (dftGrid2ND R k δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          ∀ (K₂ N_mat : ℕ),
            adaptiveMaxLatticeOrderND d R k L δ ≤ K₂ → 1 ≤ N_mat →
          ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 ≤ δ_gn →
            2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
              4 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let J := adaptiveDyadicHorizonND d R k L δ
            let ρ₀ := adaptiveReconLogConstND d X R k L M_η α S_H *
              (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
            let floor := (1 + 2 * κ * M_D) * ε_K2 + 2 * κ * δ_gn
            let recon := twoStageAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hM_η δ K₂ N_mat A_noisy ϕ_δ
            (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
              ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
            ((((latticeCubeND d (adaptiveLatticeOrder J)).card *
                  (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
                adaptiveTotalSamplesConstND d R k L * (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) ∧
              ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
            (∀ n : ℕ, ‖recon n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_K2 + 4 * κ * δ_gn) ∧
            (0 < floor → ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
              ‖recon n - η_star‖ ≤ 3 * (1 + 2 * κ * M_D) * ε_K2 + 6 * κ * δ_gn) := by
  intro S κ M_D hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  obtain ⟨R_b, hRb_pos, href⟩ := exists_galerkinGaussNewton_warmStart_refinement S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨adaptiveTwoStageWarmStartThresholdND_pos d X R k L M_η α S_H R_b, ?_⟩⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le' hN_mat
    ϕ_δ δ_gn hδ_gn hfl_half hgn_noise J ρ₀ η_star ε_K2 floor recon
  have hδ_ad : δ ≤ adaptiveLepskiiThresholdND d X R k L M_η α S_H := hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hL2⟩ := adaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub hk hRL η hM_η
    hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  let η_coarse :=
    projectToSupportedL2 hX (adaptiveLepskiiClosedFormReconND hd X hR hk hL hM_η δ A_noisy)
  have hjhat_le : adaptiveLatticeOrder (adaptiveLepskiiIndexND hd X hR hk hL hM_η δ A_noisy) ≤ K₂ :=
    (adaptiveLatticeOrder_le_max_of_le_horizon
      (adaptiveLepskiiIndexND_le_horizon hd X hR hk hL hM_η δ A_noisy)).trans hK_le'
  have hfix : galerkinLatticeProjND hX hL K₂ η_coarse = η_coarse := by
    dsimp only [η_coarse, adaptiveLepskiiClosedFormReconND, adaptiveCandidateReconND]
    exact galerkinLatticeProjND_stage1_eq_self hd hX hL k _ hjhat_le _ _ A_noisy
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hinit : ‖galerkinLatticeProjND hX hL K₂ η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix]
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    adaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk hL hM_η hα hSH hRb_pos hδ_pos hδ_le
  have hproj_err : ‖η_star - galerkinLatticeProjND hX hL K₂ η_star‖ ≤ ε_K2 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K₂
  have hεK2_nn : 0 ≤ ε_K2 := by
    dsimp only [ε_K2]
    have hK21 : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
    positivity
  obtain ⟨hinv, hrate, hiter⟩ := href (galerkinLatticeProjND hX hL K₂)
    (galerkinLatticeProjND_idem hX hL K₂) (norm_galerkinLatticeProjND_le_one hX hL K₂)
    N_mat hN_mat η_star η_coarse ρ₀ ε_K2 δ_gn ϕ_δ hεK2_nn hδ_gn hη_half hinit hρ₀_le
    hproj_err hgn_noise hfl_half
  have hmem_all : ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂ := fun n =>
    (galerkinLatticeSubspaceND hX hL K₂).starProjection_eq_self_iff.mp (hinv n)
  exact ⟨⟨finrank_galerkinLatticeSubspaceND_le hX hL K₂, hmem_all⟩,
    ⟨hcomp, hinit, hρ₀_le⟩, hrate, hiter⟩

/-- Noise-balanced Stage-2 Galerkin lattice order paired with regularity-blind Stage 1. -/
def adaptiveGalerkinNoiseBalancedOrderND (d : ℕ) (R k L α S_H κ M_D δ δ_gn : ℝ) : ℕ :=
  max (adaptiveMaxLatticeOrderND d R k L δ)
    (Nat.ceil (L * ((1 + 2 * κ * M_D) * S_H / (2 * κ * δ_gn)) ^ (1 / α)))

theorem adaptiveGalerkinNoiseBalancedOrderND_error_le {d : ℕ} {R k L α S_H κ M_D δ δ_gn : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hκ : 0 < κ) (hMD : 0 ≤ M_D) (hδ_gn : 0 < δ_gn) :
    (1 + 2 * κ * M_D) *
      (L ^ α * S_H /
        ((adaptiveGalerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn + 1 : ℕ) : ℝ) ^ α) ≤
      2 * κ * δ_gn := by
  set K₂ := adaptiveGalerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn
  have hK21_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
  set C := 1 + 2 * κ * M_D
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set D := 2 * κ * δ_gn
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hceil_le : L * (C * S_H / D) ^ (1 / α) ≤ ((K₂ + 1 : ℕ) : ℝ) := by
    have h1 : L * (C * S_H / D) ^ (1 / α) ≤
        (Nat.ceil (L * (C * S_H / D) ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (L * (C * S_H / D) ^ (1 / α)) ≤ K₂ := le_max_right _ _
    have h3 : (K₂ : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
  have hpow_le : L ^ α * (C * S_H / D) ≤ ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have hbase_nn : 0 ≤ L * (C * S_H / D) ^ (1 / α) := by
      have hfrac_nn : 0 ≤ C * S_H / D := by positivity
      exact mul_nonneg hL.le (Real.rpow_nonneg hfrac_nn _)
    have h := Real.rpow_le_rpow hbase_nn hceil_le hα.le
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg (by positivity : 0 ≤ C * S_H / D) _),
      ← Real.rpow_mul (by positivity : 0 ≤ C * S_H / D),
      one_div_mul_cancel hα.ne', Real.rpow_one] at h
    exact h
  have hKpow_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hK21_pos α
  have hmul : C * (L ^ α * S_H) ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le hD_pos.le
    have hlhs : D * (L ^ α * (C * S_H / D)) = C * (L ^ α * S_H) := by
      field_simp [hD_pos.ne']
    rwa [hlhs] at h1
  calc C * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α)
      = C * (L ^ α * S_H) / ((K₂ + 1 : ℕ) : ℝ) ^ α := by ring
    _ ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α / ((K₂ + 1 : ℕ) : ℝ) ^ α :=
        div_le_div_of_nonneg_right hmul hKpow_pos.le
    _ = D := mul_div_cancel_right₀ D hKpow_pos.ne'

/-- **COROLLARY — REGULARITY-BLIND STAGE 1 + FINITE-DIM GALERKIN STAGE 2 HITTING THE PURE
OPTIMAL LINEAR NOISE FLOOR `≤ 10 κ δ_gn` (`∀ d ≥ 3`):**
simultaneously for EVERY unknown `α > 0` and `S_H ≥ 0`, Stage 1 (ZERO `α`, ZERO `S_H`, ZERO
integrals, ZERO measurability) + Stage 2 (100% finite-dimensional `N_mat`-term polynomial Galerkin
Gauss–Newton, ZERO `Ring.inverse`) achieves `‖η_n - η_*‖ ≤ 10 κ δ_gn` in
`⌈log₂(ρ₀ / (2 κ δ_gn))⌉` iterations whenever `0 < δ_gn` and `8 κ δ_gn ≤ R_b / 2`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_adaptiveLepskii_optimal_linear_floor_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η : ℝ} (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < realSphereReconScaleND R k δ),
              ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
              ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
                ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                    (dftNode (dftGrid2ND R k δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          ∀ (N_mat : ℕ), 1 ≤ N_mat →
          ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let K₂ := adaptiveGalerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn
            let ρ₀ := adaptiveReconLogConstND d X R k L M_η α S_H *
              (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let recon := twoStageAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hM_η δ K₂ N_mat A_noisy ϕ_δ
            (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
              ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
            (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
              ‖recon n - η_star‖ ≤ 10 * κ * δ_gn) := by
  intro S κ M_D hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hnorm hα1 hk hRL hM_η
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, ?_⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h8κ hgn_noise K₂ ρ₀ η_star recon
  have hK_le : adaptiveMaxLatticeOrderND d R k L δ ≤ K₂ := le_max_left _ _
  have hbal := adaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k) (δ := δ)
    hL hα hSH hκ_pos hMD_nn hδ_gn_pos
  have hfl_half : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
      4 * κ * δ_gn ≤ R_b / 2 := by
    have h1 : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 4 * κ * δ_gn := by
      linarith
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hα_main η hη hη_half hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le hN_mat
      ϕ_δ δ_gn hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg (recon 0 - η_star)).trans hcomp_init.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  have hr := hrate n
  linarith

end AdaptiveTwoStageFiniteDimGalerkinND

end MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
