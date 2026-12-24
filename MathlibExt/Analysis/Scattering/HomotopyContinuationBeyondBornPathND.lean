/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-!
# Constructive Compact-Path Homotopy Continuation & Beyond-Born Predictor–Corrector DBIM

Track A Central Spine **Step 31**: proves that ANY arbitrarily strong non-resonant scatterer
`η_* = γ(1)` connected to a known starting contrast `γ(0)` (in particular, **literal vacuum
`γ(0) = 0`**!) by a continuous non-resonant left-invertible path `γ : [0, 1] → E` can be
reconstructed by **finite-stage predictor–corrector Distorted-Born homotopy continuation**
(`homotopyDbimChain`) walking straight past the Born convergence wall `‖S.G‖ * ‖η‖ = 1` — with
**ZERO error accumulation across all `M` stages** on noisy data and **doubly-exponential**
final convergence on clean data!

## Main Results

1. **Uniform-Norm-Bound Quadratic DBIM & Tube Perturbation Transfer (`Section 1`):**
   - `uniform_dbim_quadratic_and_noisy_of_norm_bounds`: certifies clean doubly-exponential
     `O((1/2)^{2^n - 1})` and noisy optimal linear `O(κ_db δ)` DBIM convergence on the explicit
     uniform radius `explicitUniformGalerkinRadius κ_db M_bnd G_bnd U_bnd`.
   - `exists_beyondBorn_dbim_tube_transfer`: around ANY non-resonant strong point `η_*` with
     left-invertible `distortedBornDeriv S η_*`, constructs a fixed tube radius `r_t > 0`
     (`4 r_t ≤ R_t`) such that EVERY background `η_bg` within `r_t` of `η_*` is non-resonant,
     left-invertible (`‖K_bg‖ ≤ 2 κ_*`), and recovers EVERY target `η_target` within `R_t / 2`!
2. **Heine–Borel Compact-Path DBIM Tube & Zero-Accumulation Homotopy Chaining (`Section 2`):**
   - `exists_compact_nonResonant_path_dbim_tube`: via `IsCompact.elim_finite_subcover_image` and
     Heine–Cantor uniform continuity (`IsCompact.uniformContinuousOn_of_continuous`) on `[0, 1]`,
     constructs uniform `(κ_path, r_path)`, explicit stage count `M ≥ 1`, and a noise-independent
     left-inverse selector `K_sel : E → (F →L[𝕜] E)` covering the entire path tube.
   - `homotopyDbimChain` & `homotopyDbimFinalRefine`: predictor–corrector continuation chain that
     re-centers at the PREVIOUS noisy estimate `η_hat_j` at every stage `j → j + 1`.
   - `homotopyDbimChain_noisy_zero_accumulation`: with just `m_stage ≥ 2` DBIM iterations per stage,
     maintains `‖η_hat_j - γ(j / M)‖ ≤ r_path` and `IsUnit (1 - S.G (η_hat_j))` across ALL
     `0 ≤ j ≤ M` and locks onto `γ(1)` at **`≤ 10 * κ_path * δ`** — **ZERO error accumulation in
     `M` and ZERO Born smallness bound**!
   - `homotopyDbimChain_clean_doubly_exponential`: with just `m_stage = 1` DBIM step per stage on
     clean data, tracks all `M` stages and converges doubly-exponentially `O((1/2)^{2^m - 1})`!
3. **Constructive Vacuum-to-`B` Homotopy Witness (`∀ B > 0`) & Beyond-Born Trajectory Tracking
   (`Section 3`):**
   - `exists_vacuum_to_beyondBorn_homotopy_witness_gt`: for EVERY `B > 0`, starting from literal
     vacuum `η₀ = 0` on `scalarStrongContrastSystem`, `homotopyDbimChain` walks past `|η| = 1`
     all the way to `γ(1) = B + 1 > B` with doubly-exponential clean convergence and
     zero-accumulation linear noisy floor!
   - `beyondBorn_trajectory_tracking_of_tendsto`: for ANY dynamical trajectory `η_traj : ℝ → E`
     converging to an arbitrarily strong non-resonant equilibrium `η_eq`, certifies eventual
     non-resonance, left-invertibility, and full beyond-Born DBIM tracking!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

open Filter Topology Metric Set
open scoped NNReal

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-!
## Section 1: Uniform-Norm-Bound Quadratic DBIM & Tube Perturbation Transfer
-/

section UniformDBIMAndTransfer

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Uniform-Norm-Bound Quadratic & Noisy DBIM Theorem:**
for ANY non-resonant background `η_bg` (`IsUnit (1 - S.G η_bg)`), left inverse `K_db` of
`distortedBornDeriv S η_bg`, and norm upper bounds `‖K_db‖ ≤ κ_db`, `‖S_db.M‖ ≤ M_bnd`,
`‖S_db.G‖ ≤ G_bnd`, `‖u_res(η_bg)‖ ≤ U_bnd`, on `R_u := explicitUniformGalerkinRadius ...`:
1. Every `η` with `‖η - η_bg‖ ≤ R_u` is non-resonant (`IsUnit (1 - S.G η)`);
2. On clean data, `dbimIter` converges doubly-exponentially (`≤ ‖η_target - η_bg‖ * (1/2)^{2^n-1}`)
   for EVERY `η_target` with `‖η_target - η_bg‖ ≤ R_u / 2`;
3. On noisy data (`‖ϕ - Φ_res(η_target)‖ ≤ δ`, `4 κ_db δ ≤ R_u / 2`), `dbimIter` satisfies
   `‖dbimIter ... n - η_target‖ ≤ (1/2)^n * ‖η_target - η_bg‖ + 4 * κ_db * δ`! -/
theorem uniform_dbim_quadratic_and_noisy_of_norm_bounds [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (hunit : IsUnit (1 - S.G η_bg))
    (K_db : F →L[𝕜] E) (hleft : ∀ x : E, K_db (distortedBornDeriv S η_bg x) = x)
    {κ_db M_bnd G_bnd U_bnd : ℝ} (hK_le : ‖K_db‖ ≤ κ_db)
    (hM_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd)
    (hG_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd)
    (hU_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd) :
    let R_u := explicitUniformGalerkinRadius κ_db M_bnd G_bnd U_bnd
    0 < R_u ∧
      (∀ η : E, ‖η - η_bg‖ ≤ R_u → IsUnit (1 - S.G η)) ∧
      (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_u / 2 →
        (∀ n : ℕ,
          ‖dbimIter S η_bg K_db (resolventForwardMap S η_target) η_bg n - η_target‖ ≤
            ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (dbimIter S η_bg K_db (resolventForwardMap S η_target) η_bg) atTop (𝓝 η_target)) ∧
      (∀ (η_target : E) (ϕ_δ : F) (δ : ℝ),
        ‖η_target - η_bg‖ ≤ R_u / 2 → 0 ≤ δ → 4 * κ_db * δ ≤ R_u / 2 →
        ‖ϕ_δ - resolventForwardMap S η_target‖ ≤ δ →
        ∀ n : ℕ, ‖dbimIter S η_bg K_db ϕ_δ η_bg n - η_target‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ + 4 * κ_db * δ) := by
  intro R_u
  let S_db := distortedBornSystem S η_bg
  have hleft_db : ∀ x : E, K_db (S_db.firstBorn x) = x := fun x => by
    rw [distortedBornSystem_firstBorn]; exact hleft x
  have hκ_nn : 0 ≤ κ_db := (norm_nonneg K_db).trans hK_le
  have hM_nn : 0 ≤ M_bnd := (norm_nonneg S_db.M).trans hM_le
  have hG_nn : 0 ≤ G_bnd := (norm_nonneg S_db.G).trans hG_le
  have hU_nn : 0 ≤ U_bnd := (norm_nonneg S_db.u₀).trans hU_le
  have hRu_pos : 0 < R_u := explicitUniformGalerkinRadius_pos hκ_nn hM_nn hG_nn hU_nn
  let C_bnd : ℝ := κ_db * M_bnd * G_bnd * U_bnd
  let C_sys : ℝ := ‖K_db‖ * ‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖
  let D : ℝ := 4 * (G_bnd + 1) + 64 * (C_bnd + 1)
  have hCbnd_nn : 0 ≤ C_bnd := by dsimp only [C_bnd]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have hC_le : C_sys ≤ C_bnd := by
    dsimp only [C_sys, C_bnd]
    have h1 : ‖K_db‖ * ‖S_db.M‖ ≤ κ_db * M_bnd :=
      mul_le_mul hK_le hM_le (norm_nonneg S_db.M) hκ_nn
    have h2 : ‖K_db‖ * ‖S_db.M‖ * ‖S_db.G‖ ≤ κ_db * M_bnd * G_bnd :=
      mul_le_mul h1 hG_le (norm_nonneg S_db.G) (mul_nonneg hκ_nn hM_nn)
    exact mul_le_mul h2 hU_le (norm_nonneg S_db.u₀) (mul_nonneg (mul_nonneg hκ_nn hM_nn) hG_nn)
  have hG_Ru : ‖S_db.G‖ * R_u ≤ 1 / 4 := by
    calc ‖S_db.G‖ * R_u ≤ G_bnd * D⁻¹ := mul_le_mul_of_nonneg_right hG_le hRu_pos.le
      _ = G_bnd / D := (div_eq_mul_inv G_bnd D).symm
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 4)]
          dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have hCRu : C_sys * R_u ≤ 1 / 64 := by
    calc C_sys * R_u ≤ C_bnd * D⁻¹ := mul_le_mul_of_nonneg_right hC_le hRu_pos.le
      _ = C_bnd / D := (div_eq_mul_inv C_bnd D).symm
      _ ≤ 1 / 64 := by
          rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 64)]
          dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have hθ : ‖S_db.G‖ * R_u < 1 := by linarith only [hG_Ru]
  let θ_b := ‖S_db.G‖ * R_u
  have h1θ : (3 / 4 : ℝ) ≤ 1 - θ_b := by dsimp only [θ_b]; linarith only [hG_Ru]
  have hsq : (1 / 2 : ℝ) ≤ (1 - θ_b) ^ 2 := by nlinarith only [h1θ]
  have hcube : (1 / 4 : ℝ) ≤ (1 - θ_b) ^ 3 := by nlinarith only [h1θ, hsq]
  let β_b := ‖K_db‖ * (‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖ * R_u * 2 / (1 - θ_b) ^ 2)
  have hβ4 : β_b ≤ 1 / 4 := by
    have heq : β_b = (2 * (C_sys * R_u)) / (1 - θ_b) ^ 2 := by
      dsimp only [β_b, C_sys]; ring
    rw [heq, div_le_iff₀ (by linarith only [hsq])]
    nlinarith only [hCRu, hsq]
  have hβ : β_b < 1 := by linarith only [hβ4]
  let L_inv := ‖K_db‖ / (1 - β_b)
  let Q := L_inv * (‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖ / (1 - θ_b) ^ 3)
  have h1β : (3 / 4 : ℝ) ≤ 1 - β_b := by linarith only [hβ4]
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, L_inv]; positivity
  have hQR : Q * R_u ≤ 1 / 2 := by
    have heq : Q * R_u = (C_sys * R_u) / ((1 - β_b) * (1 - θ_b) ^ 3) := by
      dsimp only [Q, L_inv, C_sys]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      congr 1; ring
    have hden_ge : (3 / 16 : ℝ) ≤ (1 - β_b) * (1 - θ_b) ^ 3 := by nlinarith only [h1β, hcube]
    rw [heq, div_le_iff₀ (by linarith only [hden_ge])]
    linarith only [hCRu, hden_ge]
  have hL_le : 2 * L_inv ≤ 4 * κ_db := by
    have hinv : L_inv ≤ 2 * ‖K_db‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ (by linarith only [h1β])]
      nlinarith only [h1β, norm_nonneg K_db]
    linarith only [hinv, hK_le]
  refine ⟨hRu_pos, ?_, ?_, ?_⟩
  · intro η hη
    have hh : ‖S_db.G‖ * ‖η - η_bg‖ < 1 :=
      (mul_le_mul_of_nonneg_left hη (norm_nonneg S_db.G)).trans_lt hθ
    have hrew : η_bg + (η - η_bg) = η := by abel
    have hu := isUnit_one_sub_G_add_of_distortedBorn S hunit hh
    rwa [hrew] at hu
  · intro η_target hη
    let h_t : E := η_target - η_bg
    have hrew : η_bg + h_t = η_target := by dsimp only [h_t]; abel
    have hGt : ‖S_db.G‖ * ‖h_t‖ < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hη, hRu_pos]) (norm_nonneg S_db.G)).trans_lt hθ
    have hfm : S_db.forwardMap h_t =
        resolventForwardMap S η_target - resolventForwardMap S η_bg := by
      have h1 := distortedBornSystem_forwardMap_eq S hunit hGt
      rwa [hrew] at h1
    have h0sub : ‖(0 : E) - h_t‖ = ‖h_t‖ := by rw [zero_sub, norm_neg]
    have hball : ‖h_t‖ + ‖(0 : E) - h_t‖ ≤ R_u := by rw [h0sub]; linarith only [hη]
    have hq_le : Q * ‖(0 : E) - h_t‖ ≤ 1 / 2 := by
      rw [h0sub]
      calc Q * ‖h_t‖
          ≤ Q * R_u := mul_le_mul_of_nonneg_left (by linarith only [hη, hRu_pos]) hQ_nn
        _ ≤ 1 / 2 := hQR
    have hq : Q * ‖(0 : E) - h_t‖ < 1 := by linarith only [hq_le]
    have hiter_eq : ∀ n : ℕ,
        dbimIter S η_bg K_db (resolventForwardMap S η_target) η_bg n =
          η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_t) 0 n := fun n => by
      unfold dbimIter
      rw [hfm, sub_self]
    refine ⟨fun n => ?_, ?_⟩
    · rw [hiter_eq n]
      have hsub_eq : η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_t) 0 n - η_target =
          lsGaussNewtonIter S_db K_db (S_db.forwardMap h_t) 0 n - h_t := by
        dsimp only [h_t]; abel
      rw [hsub_eq]
      have hclean :=
        (norm_lsGaussNewtonIter_clean_quadratic_le S_db K_db hleft_db hθ hβ hball hq n).1
      have hpow : (Q * ‖(0 : E) - h_t‖) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
        pow_le_pow_left₀ (mul_nonneg hQ_nn (norm_nonneg _)) hq_le _
      rw [h0sub] at hclean hpow
      exact hclean.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
    · have ht := tendsto_lsGaussNewtonIter_clean S_db K_db hleft_db hθ hβ hball hq
      have ht2 : Tendsto (fun n => η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_t) 0 n)
          atTop (𝓝 (η_bg + h_t)) := tendsto_const_nhds.add ht
      rw [hrew] at ht2
      exact ht2.congr (fun n => (hiter_eq n).symm)
  · intro η_target ϕ_δ δ hη hδ hδ_bas hnoise n
    let h_t : E := η_target - η_bg
    have hrew : η_bg + h_t = η_target := by dsimp only [h_t]; abel
    have hGt : ‖S_db.G‖ * ‖h_t‖ < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hη, hRu_pos]) (norm_nonneg S_db.G)).trans_lt hθ
    have hfm : S_db.forwardMap h_t =
        resolventForwardMap S η_target - resolventForwardMap S η_bg := by
      have h1 := distortedBornSystem_forwardMap_eq S hunit hGt
      rwa [hrew] at h1
    have hnoise_db : ‖(ϕ_δ - resolventForwardMap S η_bg) - S_db.forwardMap h_t‖ ≤ δ := by
      rw [hfm]
      have hsub : (ϕ_δ - resolventForwardMap S η_bg) -
          (resolventForwardMap S η_target - resolventForwardMap S η_bg) =
          ϕ_δ - resolventForwardMap S η_target := by abel
      rwa [hsub]
    have h0sub : ‖(0 : E) - h_t‖ = ‖h_t‖ := by rw [zero_sub, norm_neg]
    have hQρ : Q * (R_u / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hRu_pos] : R_u / 2 ≤ R_u) hQ_nn).trans hQR
    have hnb : 2 * L_inv * δ ≤ R_u / 2 :=
      (mul_le_mul_of_nonneg_right hL_le hδ).trans hδ_bas
    have hnoisy := (norm_lsGaussNewtonIter_noisy_le S_db K_db hleft_db hθ hβ hδ
      (by linarith only [hη] : ‖h_t‖ + R_u / 2 ≤ R_u)
      (by rw [h0sub]; exact hη) hQρ hnb hnoise_db n).1
    rw [h0sub] at hnoisy
    have hsub_eq : dbimIter S η_bg K_db ϕ_δ η_bg n - η_target =
        lsGaussNewtonIter S_db K_db (ϕ_δ - resolventForwardMap S η_bg) 0 n - h_t := by
      unfold dbimIter
      rw [sub_self]
      dsimp only [h_t]
      abel
    rw [hsub_eq]
    exact hnoisy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL_le hδ))

/-- **Local Beyond-Born DBIM Tube Transfer Theorem:**
around ANY non-resonant strong point `η_*` with left-invertible `distortedBornDeriv S η_*`
(`‖K_*‖ ≤ κ_*`), constructs `r_t > 0` and `R_t > 0` (`4 * r_t ≤ R_t`) such that EVERY background
`η_bg` within `‖η_bg - η_*‖ ≤ r_t` is automatically non-resonant, left-invertible
(`‖K_bg‖ ≤ 2 κ_*`), and recovers **EVERY** nearby target `η_target` within
`‖η_target - η_bg‖ ≤ R_t / 2` via `dbimIter`! -/
theorem exists_beyondBorn_dbim_tube_transfer [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_star : E) (hunit : IsUnit (1 - S.G η_star))
    (K_star : F →L[𝕜] E) (hleft : ∀ x : E, K_star (distortedBornDeriv S η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    ∃ (r_t R_t : ℝ), 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (η_bg : E), ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
        IsUnit (1 - S.G η_bg) ∧
          (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η : E, ‖η - η_bg‖ ≤ R_t → IsUnit (1 - S.G η)) ∧
          (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (η_target : E) (ϕ_δ : F) (δ : ℝ),
            ‖η_target - η_bg‖ ≤ R_t / 2 → 0 ≤ δ → 8 * κ_star * δ ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap S η_target‖ ≤ δ →
            ∀ n : ℕ, ‖dbimIter S η_bg K_bg ϕ_δ η_bg n - η_target‖ ≤
              (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ + 8 * κ_star * δ) := by
  let S_star := distortedBornSystem S η_star
  have hleft_star : ∀ x : E, K_star (S_star.firstBorn x) = x := fun x => by
    rw [distortedBornSystem_firstBorn]; exact hleft x
  have hκ_nn : 0 ≤ κ_star := (norm_nonneg K_star).trans hK_le
  let G_bnd : ℝ := 2 * ‖lsResolvent S η_star‖ * ‖S.G‖
  let U_bnd : ℝ := 2 * ‖resolventTotalField S η_star‖
  let M_bnd : ℝ := ‖S.M‖ + ‖S.M‖ * (‖η_star‖ + 1) * G_bnd
  have hG_nn : 0 ≤ G_bnd := by dsimp only [G_bnd]; positivity
  have hU_nn : 0 ≤ U_bnd := by dsimp only [U_bnd]; positivity
  have hM_nn : 0 ≤ M_bnd := by dsimp only [M_bnd]; positivity
  let R_t : ℝ := explicitUniformGalerkinRadius (2 * κ_star) M_bnd G_bnd U_bnd
  have hRt_pos : 0 < R_t :=
    explicitUniformGalerkinRadius_pos (by linarith only [hκ_nn]) hM_nn hG_nn hU_nn
  obtain ⟨r_gn, hrgn_pos, hθ_gn, hβ_gn, _⟩ := exists_gaussNewton_basin_radius S_star K_star
  let r_t : ℝ := min (min r_gn 1) (R_t / 4)
  have hrt_pos : 0 < r_t :=
    lt_min (lt_min hrgn_pos zero_lt_one) (by linarith only [hRt_pos])
  have hrt_le_gn : r_t ≤ r_gn := (min_le_left _ _).trans (min_le_left _ _)
  have hrt_le_one : r_t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrt_le_q : r_t ≤ R_t / 4 := min_le_right _ _
  refine ⟨r_t, R_t, hrt_pos, hRt_pos, by linarith only [hrt_le_q], fun η_bg hbg => ?_⟩
  let h : E := η_bg - η_star
  have hrew : η_star + h = η_bg := by dsimp only [h]; abel
  have hh_gn : ‖h‖ ≤ r_gn := hbg.trans hrt_le_gn
  have hh_one : ‖h‖ ≤ 1 := hbg.trans hrt_le_one
  have hGh_le : ‖S_star.G‖ * ‖h‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hh_gn (norm_nonneg S_star.G)).trans hθ_gn
  have hGh_lt1 : ‖S_star.G‖ * ‖h‖ < 1 := by linarith only [hGh_le]
  have hunit_bg : IsUnit (1 - S.G η_bg) := by
    have hu := isUnit_one_sub_G_add_of_distortedBorn S hunit hGh_lt1
    rwa [hrew] at hu
  have hpert_le : ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ ≤ 1 / 2 :=
    (norm_K_mul_forwardMapDeriv_sub_firstBorn_le_of_ball S_star K_star
      (by linarith only [hθ_gn]) hh_gn).trans hβ_gn
  have hpert_lt1 : ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ < 1 := by
    linarith only [hpert_le]
  let K_bg := forwardMapDerivLeftInv S_star K_star h
  have hKbg_left : ∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x := fun x => by
    have hd_eq : distortedBornDeriv S η_bg = forwardMapDeriv S_star h := by
      rw [← hrew]
      exact distortedBornDeriv_add_eq_forwardMapDeriv S hunit hGh_lt1
    rw [hd_eq]
    exact forwardMapDerivLeftInv_apply_forwardMapDeriv S_star K_star hleft_star hpert_lt1 x
  have hKbg_norm : ‖K_bg‖ ≤ 2 * κ_star := by
    have h1 := norm_forwardMapDerivLeftInv_le S_star K_star hpert_lt1
    have h12 : (1 / 2 : ℝ) ≤ 1 - ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ := by
      linarith only [hpert_le]
    have h2 : ‖K_star‖ / (1 - ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖) ≤
        2 * ‖K_star‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg K_star]
    linarith only [h1, h2, hK_le]
  have hres_bg : ‖lsResolvent S η_bg‖ ≤ 2 * ‖lsResolvent S η_star‖ := by
    have heq : lsResolvent S η_bg = lsResolvent S_star h * lsResolvent S η_star := by
      rw [← hrew]
      exact lsResolvent_add_eq_distortedBorn S hunit hGh_lt1
    rw [heq]
    have hRstar_h : ‖lsResolvent S_star h‖ ≤ 2 := by
      have h1 := norm_lsResolvent_le S_star hGh_lt1
      have h12 : (1 / 2 : ℝ) ≤ 1 - ‖S_star.G‖ * ‖h‖ := by linarith only [hGh_le]
      have h2 : (1 - ‖S_star.G‖ * ‖h‖)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [h12])]
        linarith only [h12]
      exact h1.trans h2
    calc ‖lsResolvent S_star h * lsResolvent S η_star‖
        ≤ ‖lsResolvent S_star h‖ * ‖lsResolvent S η_star‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ‖lsResolvent S η_star‖ :=
          mul_le_mul_of_nonneg_right hRstar_h (norm_nonneg _)
  have hGbg_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hG_nn fun x => ?_
    calc ‖(distortedBornSystem S η_bg).G x‖
        = ‖(lsResolvent S η_bg).comp (S.G x)‖ := rfl
      _ ≤ ‖lsResolvent S η_bg‖ * ‖S.G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * ‖lsResolvent S η_star‖) * (‖S.G‖ * ‖x‖) :=
          mul_le_mul hres_bg (S.G.le_opNorm x) (norm_nonneg _) (by positivity)
      _ = G_bnd * ‖x‖ := by dsimp only [G_bnd]; ring
  have hUbg_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd := by
    have hu_eq : resolventTotalField S η_bg = S_star.totalField h := by
      rw [← hrew]
      exact (distortedBornSystem_totalField_eq S hunit hGh_lt1).symm
    rw [hu_eq]
    have h1 := S_star.norm_totalField_le hGh_lt1
    have h12 : (1 / 2 : ℝ) ≤ 1 - ‖S_star.G‖ * ‖h‖ := by linarith only [hGh_le]
    have h2 : ‖S_star.u₀‖ / (1 - ‖S_star.G‖ * ‖h‖) ≤ 2 * ‖S_star.u₀‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg S_star.u₀]
    exact h1.trans h2
  have hηbg_norm : ‖η_bg‖ ≤ ‖η_star‖ + 1 := by
    have htri : ‖η_bg‖ ≤ ‖η_star‖ + ‖h‖ := by
      rw [← hrew]; exact norm_add_le _ _
    linarith only [htri, hh_one]
  have hMbg_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg x)) fun u => ?_
    change ‖S.M x u + S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤ M_bnd * ‖x‖ * ‖u‖
    have h1 : ‖S.M x u‖ ≤ ‖S.M‖ * ‖x‖ * ‖u‖ :=
      ((S.M x).le_opNorm u).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm x) (norm_nonneg u))
    have h2 : ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤
        ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      have ha : ‖S.M η_bg‖ ≤ ‖S.M‖ * (‖η_star‖ + 1) :=
        (S.M.le_opNorm η_bg).trans (mul_le_mul_of_nonneg_left hηbg_norm (norm_nonneg S.M))
      have hb : ‖(distortedBornSystem S η_bg).G x u‖ ≤ G_bnd * ‖x‖ * ‖u‖ :=
        (((distortedBornSystem S η_bg).G x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (((distortedBornSystem S η_bg).G.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right hGbg_le (norm_nonneg x))) (norm_nonneg u))
      calc ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖
          ≤ ‖S.M η_bg‖ * ‖(distortedBornSystem S η_bg).G x u‖ := (S.M η_bg).le_opNorm _
        _ ≤ (‖S.M‖ * (‖η_star‖ + 1)) * (G_bnd * ‖x‖ * ‖u‖) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by ring
    have htri := norm_add_le (S.M x u) (S.M η_bg ((distortedBornSystem S η_bg).G x u))
    have heq : M_bnd * ‖x‖ * ‖u‖ =
        ‖S.M‖ * ‖x‖ * ‖u‖ + ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      dsimp only [M_bnd]; ring
    linarith only [htri, h1, h2, heq]
  obtain ⟨_, hnonres, hclean, hnoisy⟩ :=
    uniform_dbim_quadratic_and_noisy_of_norm_bounds S η_bg hunit_bg K_bg hKbg_left
      hKbg_norm hMbg_le hGbg_le hUbg_le
  refine ⟨hunit_bg, hKbg_left, hKbg_norm, hnonres, hclean, ?_⟩
  intro η_target ϕ_δ δ hη hδ hδ_bas hnoise n
  have h1 := hnoisy η_target ϕ_δ δ hη hδ (by linarith only [hδ_bas]) hnoise n
  linarith only [h1]

end UniformDBIMAndTransfer

/-!
## Section 2: Heine–Borel Compact-Path DBIM Tube & Zero-Accumulation Homotopy Chaining
-/

section CompactPathHomotopyContinuation

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Predictor–Corrector Distorted-Born Homotopy Continuation Chain:**
starting from `η₀`, at each continuation step `j → j + 1`, re-centers the distorted-Born system
at the PREVIOUS computed iterate `η_prev` and runs `m_stage` DBIM iterations against `ϕ_seq (j+1)`.
Uses ZERO knowledge of the true intermediate contrasts `γ(j / M)`! -/
def homotopyDbimChain (S : LippmannSchwingerSystem 𝕜 E U F) (K_sel : E → (F →L[𝕜] E))
    (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) : ℕ → E
  | 0 => η₀
  | j + 1 =>
    let η_prev := homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j
    dbimIter S η_prev (K_sel η_prev) (ϕ_seq (j + 1)) η_prev m_stage

@[simp] theorem homotopyDbimChain_zero (S : LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) :
    homotopyDbimChain S K_sel ϕ_seq m_stage η₀ 0 = η₀ := rfl

@[simp] theorem homotopyDbimChain_succ (S : LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) (j : ℕ) :
    homotopyDbimChain S K_sel ϕ_seq m_stage η₀ (j + 1) =
      dbimIter S (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j)
        (K_sel (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j))
        (ϕ_seq (j + 1)) (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j) m_stage := rfl

/-- **Final-Stage Homotopy DBIM Refinement:**
takes the `(M - 1)`-th continuation iterate `η_{M-1}` and runs `m_final` DBIM iterations against
the terminal measurement `ϕ_seq M`. -/
def homotopyDbimFinalRefine (S : LippmannSchwingerSystem 𝕜 E U F) (K_sel : E → (F →L[𝕜] E))
    (ϕ_seq : ℕ → F) (m_stage M m_final : ℕ) (η₀ : E) : E :=
  let η_prev := homotopyDbimChain S K_sel ϕ_seq m_stage η₀ (M - 1)
  dbimIter S η_prev (K_sel η_prev) (ϕ_seq M) η_prev m_final

/-- Uniform DBIM contraction predicate for a background point `η_bg` with uniform tube parameters
`(κ_path, r_path)`. -/
def IsUniformDbimTubePoint (S : LippmannSchwingerSystem 𝕜 E U F)
    (κ_path r_path : ℝ) (η_bg : E) (K_bg : F →L[𝕜] E) : Prop :=
  IsUnit (1 - S.G η_bg) ∧
    (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
    ‖K_bg‖ ≤ 2 * κ_path ∧
    (∀ η_target : E, ‖η_target - η_bg‖ ≤ 2 * r_path →
      (∀ m : ℕ,
        ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg m - η_target‖ ≤
          ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ m - 1)) ∧
      Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
        atTop (𝓝 η_target)) ∧
    (∀ (η_target : E) (ϕ : F) (δ : ℝ),
      ‖η_target - η_bg‖ ≤ 2 * r_path → 0 ≤ δ → 8 * κ_path * δ ≤ 2 * r_path →
      ‖ϕ - resolventForwardMap S η_target‖ ≤ δ →
      ∀ m : ℕ, ‖dbimIter S η_bg K_bg ϕ η_bg m - η_target‖ ≤
        (1 / 2 : ℝ) ^ m * ‖η_target - η_bg‖ + 8 * κ_path * δ)

/-- **HEINE–BOREL COMPACT NON-RESONANT PATH UNIFORM DBIM TUBE THEOREM:**
for ANY continuous path `γ : ℝ → E` on `[0, 1]` that is pointwise non-resonant and left-invertible
(`IsUnit (1 - S.G (γ t))` and `∃ K_t, K_t ∘ distortedBornDeriv S (γ t) = id` for all `t ∈ [0, 1]`,
with **ZERO Born smallness bound** and **ZERO a priori uniform condition bound**!), constructs:
1. Uniform condition bound `κ_path > 0`, uniform tube radius `r_path > 0`, and explicit uniform
   partition size `M ≥ 1`;
2. Uniform grid step bound `‖γ((j+1)/M) - γ(j/M)‖ ≤ r_path` for every `j < M`;
3. A noise-independent selector `K_sel : E → (F →L[𝕜] E)` certifying `IsUniformDbimTubePoint` at
   EVERY `η_bg` within `r_path` of ANY point `γ t` (`t ∈ [0, 1]`)! -/
theorem exists_compact_nonResonant_path_dbim_tube [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hγ_good : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - S.G (γ t)) ∧
        ∃ K_t : F →L[𝕜] E, ∀ x : E, K_t (distortedBornDeriv S (γ t) x) = x) :
    ∃ (κ_path r_path : ℝ) (M : ℕ) (K_sel : E → (F →L[𝕜] E)),
      0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      (∀ j : ℕ, j < M →
        ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
        IsUniformDbimTubePoint S κ_path r_path η_bg (K_sel η_bg)) := by
  classical
  -- Step 1: At each `t ∈ [0, 1]`, extract local transfer data `(κ_t, r_t, R_t, K_t)`.
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ (κ_t r_t R_t : ℝ) (K_t : F →L[𝕜] E),
        0 < κ_t ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
        ∀ η_bg : E, ‖η_bg - γ t.1‖ ≤ r_t →
          let K_bg := forwardMapDerivLeftInv (distortedBornSystem S (γ t.1)) K_t (η_bg - γ t.1)
          IsUnit (1 - S.G η_bg) ∧
            (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
            ‖K_bg‖ ≤ 2 * κ_t ∧
            (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_t / 2 →
              (∀ m : ℕ,
                ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg m - η_target‖ ≤
                  ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ m - 1)) ∧
              Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
                atTop (𝓝 η_target)) ∧
            (∀ (η_target : E) (ϕ : F) (δ : ℝ),
              ‖η_target - η_bg‖ ≤ R_t / 2 → 0 ≤ δ → 8 * κ_t * δ ≤ R_t / 2 →
              ‖ϕ - resolventForwardMap S η_target‖ ≤ δ →
              ∀ m : ℕ, ‖dbimIter S η_bg K_bg ϕ η_bg m - η_target‖ ≤
                (1 / 2 : ℝ) ^ m * ‖η_target - η_bg‖ + 8 * κ_t * δ) := by
    intro t
    obtain ⟨hunit_t, K_t, hleft_t⟩ := hγ_good t.1 t.2
    let κ_t : ℝ := ‖K_t‖ + 1
    have hκ_pos : 0 < κ_t := by dsimp only [κ_t]; positivity
    have hK_le : ‖K_t‖ ≤ κ_t := by dsimp only [κ_t]; linarith
    obtain ⟨r_t, R_t, hrt_pos, hRt_pos, h4rt, htr⟩ :=
      exists_beyondBorn_dbim_tube_transfer S (γ t.1) hunit_t K_t hleft_t hK_le
    refine ⟨κ_t, r_t, R_t, K_t, hκ_pos, hrt_pos, hRt_pos, h4rt, fun η_bg hbg => ?_⟩
    obtain ⟨hu, hl, hn, _, hc, hno⟩ := htr η_bg hbg
    exact ⟨hu, hl, hn, hc, hno⟩
  choose κ_fn r_fn R_fn K_fn hκ_pos hr_pos hR_pos h4r htr using hloc
  -- Step 2: Cover the compact image `γ '' [0, 1]` by open balls `ball (γ t) (r_fn t / 2)`.
  have hcomp_img : IsCompact (γ '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hγ_cont
  have hcov : γ '' Set.Icc (0 : ℝ) 1 ⊆
      ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball (γ t.1) (r_fn t / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨t, ht⟩))⟩
  obtain ⟨s_fin, hs_cov⟩ := hcomp_img.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball (γ t.1) (r_fn t / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have h0_mem : γ 0 ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩
  have hs_ne : s_fin.Nonempty := by
    have hmem := hs_cov h0_mem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, _⟩ := hmem
    exact ⟨t, ht⟩
  let κ_path : ℝ := (s_fin.image κ_fn).max' (hs_ne.image κ_fn)
  let r_path : ℝ := (s_fin.image (fun t => r_fn t / 2)).min' (hs_ne.image _)
  have hκ_path_pos : 0 < κ_path := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    exact lt_of_lt_of_le (hκ_pos t₀)
      (Finset.le_max' (s_fin.image κ_fn) (κ_fn t₀) (Finset.mem_image_of_mem κ_fn ht₀))
  have hr_path_pos : 0 < r_path := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact half_pos (hr_pos t)
  -- Step 3: Uniform continuity of `γ` on `[0, 1]` yields explicit grid count `M ≥ 1`.
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_u, hδu_pos, hδu⟩ := huc r_path hr_path_pos
  let M : ℕ := Nat.floor (1 / δ_u) + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinvM_lt : 1 / (M : ℝ) < δ_u := by
    have hlt : 1 / δ_u < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (1 / δ_u)
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδu_pos).mp hlt
    linarith only [h1]
  have hgrid : ∀ j : ℕ, j < M →
      ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path := by
    intro j hj
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.le
    have ht1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj1_le⟩
    have ht0 : (j : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj_le⟩
    have hdist : dist (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ((j : ℝ) / (M : ℝ)) < δ_u := by
      rw [Real.dist_eq]
      have hsub : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hM_pos.ne']; ring
      rw [hsub, abs_of_pos (div_pos one_pos hM_pos)]
      exact hinvM_lt
    have hres := hδu _ ht1 _ ht0 hdist
    rw [dist_eq_norm] at hres
    exact hres.le
  -- Step 4: Build canonical noise-independent left-inverse selector `K_sel : E → (F →L[𝕜] E)`.
  have hex_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      ∃ K_bg : F →L[𝕜] E, IsUniformDbimTubePoint S κ_path r_path η_bg K_bg := by
    intro t ht η_bg hbg
    have hmem : γ t ∈ ⋃ i ∈ s_fin, Metric.ball (γ i.1) (r_fn i / 2) := hs_cov ⟨t, ht, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi_s, hi_ball⟩ := hmem
    rw [Metric.mem_ball, dist_eq_norm] at hi_ball
    have hr_le_i : r_path ≤ r_fn i / 2 :=
      Finset.min'_le (s_fin.image (fun x => r_fn x / 2)) (r_fn i / 2)
        (Finset.mem_image_of_mem _ hi_s)
    have hκ_i_le : κ_fn i ≤ κ_path :=
      Finset.le_max' (s_fin.image κ_fn) (κ_fn i) (Finset.mem_image_of_mem κ_fn hi_s)
    have hbg_i : ‖η_bg - γ i.1‖ ≤ r_fn i := by
      have htri : ‖η_bg - γ i.1‖ ≤ ‖η_bg - γ t‖ + ‖γ t - γ i.1‖ := by
        have heq : η_bg - γ i.1 = (η_bg - γ t) + (γ t - γ i.1) := by abel
        rw [heq]; exact norm_add_le _ _
      linarith only [htri, hbg, hi_ball, hr_le_i]
    obtain ⟨hunit_bg, hleft_bg, hnorm_bg, hclean_bg, hnoisy_bg⟩ := htr i η_bg hbg_i
    have h2r_le : 2 * r_path ≤ R_fn i / 2 := by
      have h4 := h4r i
      linarith only [hr_le_i, h4, hr_pos i]
    refine ⟨forwardMapDerivLeftInv (distortedBornSystem S (γ i.1)) (K_fn i) (η_bg - γ i.1),
      hunit_bg, hleft_bg, by linarith only [hnorm_bg, hκ_i_le], ?_, ?_⟩
    · intro η_target htarget
      exact hclean_bg η_target (htarget.trans h2r_le)
    · intro η_target ϕ δ htarget hδ hδ_bas hnoise m
      have hδ_i : 8 * κ_fn i * δ ≤ R_fn i / 2 := by
        have h1 : 8 * κ_fn i * δ ≤ 8 * κ_path * δ :=
          mul_le_mul_of_nonneg_right (by linarith only [hκ_i_le]) hδ
        linarith only [h1, hδ_bas, h2r_le]
      have hstep := hnoisy_bg η_target ϕ δ (htarget.trans h2r_le) hδ hδ_i hnoise m
      have h2 : 8 * κ_fn i * δ ≤ 8 * κ_path * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ_i_le]) hδ
      linarith only [hstep, h2]
  let K_sel : E → (F →L[𝕜] E) := fun η_bg =>
    if h : ∃ K_bg : F →L[𝕜] E, IsUniformDbimTubePoint S κ_path r_path η_bg K_bg then
      Classical.choose h
    else
      0
  refine ⟨κ_path, r_path, M, K_sel, hκ_path_pos, hr_path_pos, hM_ge1, hgrid, ?_⟩
  intro t ht η_bg hbg
  have hex := hex_tube t ht η_bg hbg
  dsimp only [K_sel]
  simp only [hex, dite_true]
  exact Classical.choose_spec hex

/-- **ZERO-ERROR-ACCUMULATION NOISY PREDICTOR–CORRECTOR HOMOTOPY DBIM THEOREM:**
given ANY compact non-resonant left-invertible path `γ : [0, 1] → E` (ZERO Born smallness!),
ANY starting guess `η₀` with `‖η₀ - γ 0‖ ≤ r_path` (e.g., **vacuum `η₀ = 0`** when `γ 0 = 0`!),
noisy stage measurements `‖ϕ_seq j - resolventForwardMap S (γ (j / M))‖ ≤ δ` (`1 ≤ j ≤ M`) with
`8 * κ_path * δ ≤ r_path / 2`, and just **`m_stage ≥ 2` DBIM iterations per stage**:
1. **Uniform Tube & Non-Resonance Invariant (`∀ j ≤ M`):**
   `‖homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j - γ (j / M)‖ ≤ r_path` AND
   `IsUnit (1 - S.G (η_hat j))`;
2. **ZERO ERROR ACCUMULATION at `γ 1`:** for EVERY `m_final : ℕ`,
   `‖homotopyDbimFinalRefine S K_sel ϕ_seq m_stage M m_final η₀ - γ 1‖ ≤`
   `(1 / 2) ^ m_final * (2 * r_path) + 8 * κ_path * δ`, and for
   `m_final ≥ ⌈log₂((2 * r_path) / (2 * κ_path * δ))⌉` (when `0 < δ`), **`≤ 10 * κ_path * δ`**
   — completely independent of `M`! -/
theorem homotopyDbimChain_noisy_zero_accumulation
    (S : LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    {κ_path r_path : ℝ} {M : ℕ} {K_sel : E → (F →L[𝕜] E)}
    (hκ_pos : 0 < κ_path) (hr_pos : 0 < r_path) (hM : 1 ≤ M)
    (hgrid : ∀ j : ℕ, j < M →
      ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path)
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      IsUniformDbimTubePoint S κ_path r_path η_bg (K_sel η_bg))
    {η₀ : E} (hη₀ : ‖η₀ - γ 0‖ ≤ r_path)
    {ϕ_seq : ℕ → F} {δ : ℝ} (hδ : 0 ≤ δ) (hδ_small : 8 * κ_path * δ ≤ r_path / 2)
    (hnoise : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      ‖ϕ_seq j - resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)))‖ ≤ δ)
    {m_stage : ℕ} (hm : 2 ≤ m_stage) :
    (∀ j : ℕ, j ≤ M →
      ‖homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
        IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j))) ∧
    (∀ m_final : ℕ,
      ‖homotopyDbimFinalRefine S K_sel ϕ_seq m_stage M m_final η₀ - γ 1‖ ≤
        (1 / 2 : ℝ) ^ m_final * (2 * r_path) + 8 * κ_path * δ) ∧
    (0 < δ → ∀ m_final : ℕ,
      Nat.ceil (Real.log ((2 * r_path) / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
      ‖homotopyDbimFinalRefine S K_sel ϕ_seq m_stage M m_final η₀ - γ 1‖ ≤
        10 * κ_path * δ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_j : ∀ j : ℕ, j ≤ M →
      ‖homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
        IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
      rw [homotopyDbimChain_zero, h0]
      exact ⟨hη₀, (htube 0 ⟨le_refl 0, zero_le_one⟩ η₀ hη₀).1⟩
    | succ k ih =>
      intro hkM
      have hk_lt : k < M := Nat.lt_of_succ_le hkM
      obtain ⟨ih_err, _⟩ := ih hk_lt.le
      let η_k := homotopyDbimChain S K_sel ϕ_seq m_stage η₀ k
      have htk_mem : (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hM_pos.le,
          (div_le_one hM_pos).mpr (by exact_mod_cast hk_lt.le)⟩
      have htk1_mem : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
          (div_le_one hM_pos).mpr (by exact_mod_cast hkM)⟩
      have htarget_dist : ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤ 2 * r_path := by
        have htri : ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤
            ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((k : ℝ) / (M : ℝ))‖ +
              ‖γ ((k : ℝ) / (M : ℝ)) - η_k‖ := by
          have heq : γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k =
              (γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((k : ℝ) / (M : ℝ))) +
                (γ ((k : ℝ) / (M : ℝ)) - η_k) := by abel
          rw [heq]; exact norm_add_le _ _
        have hstep_k := hgrid k hk_lt
        have hsym : ‖γ ((k : ℝ) / (M : ℝ)) - η_k‖ = ‖η_k - γ ((k : ℝ) / (M : ℝ))‖ :=
          norm_sub_rev _ _
        linarith only [htri, hstep_k, ih_err, hsym]
      have hnoisy_k := (htube ((k : ℝ) / (M : ℝ)) htk_mem η_k ih_err).2.2.2.2
        (γ (((k + 1 : ℕ) : ℝ) / (M : ℝ))) (ϕ_seq (k + 1)) δ htarget_dist hδ
        (by linarith only [hδ_small, hr_pos]) (hnoise (k + 1) (Nat.succ_pos k) hkM) m_stage
      have hpow_le : (1 / 2 : ℝ) ^ m_stage ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ m_stage ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          _ = 1 / 4 := by norm_num
      have hterm1 : (1 / 2 : ℝ) ^ m_stage * ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤
          r_path / 2 := by
        have h1 : (1 / 2 : ℝ) ^ m_stage * ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤
            (1 / 4 : ℝ) * (2 * r_path) :=
          mul_le_mul hpow_le htarget_dist (norm_nonneg _) (by norm_num)
        linarith only [h1]
      have herr_succ :
          ‖homotopyDbimChain S K_sel ϕ_seq m_stage η₀ (k + 1) -
            γ (((k + 1 : ℕ) : ℝ) / (M : ℝ))‖ ≤ r_path := by
        rw [homotopyDbimChain_succ]
        linarith only [hnoisy_k, hterm1, hδ_small]
      exact ⟨herr_succ, (htube _ htk1_mem _ herr_succ).1⟩
  have hfinal_rate : ∀ m_final : ℕ,
      ‖homotopyDbimFinalRefine S K_sel ϕ_seq m_stage M m_final η₀ - γ 1‖ ≤
        (1 / 2 : ℝ) ^ m_final * (2 * r_path) + 8 * κ_path * δ := by
    intro m_final
    have hM1_lt : M - 1 < M := Nat.sub_lt (by omega) zero_lt_one
    have hM1_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
    have hM_div : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hM_pos.ne'
    obtain ⟨hprev_err, _⟩ := hinv_j (M - 1) hM1_lt.le
    let η_prev := homotopyDbimChain S K_sel ϕ_seq m_stage η₀ (M - 1)
    have htprev_mem : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
        (div_le_one hM_pos).mpr (by exact_mod_cast hM1_lt.le)⟩
    have hstep_last : ‖γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ ≤ r_path := by
      have h1 := hgrid (M - 1) hM1_lt
      rwa [hM1_succ, hM_div] at h1
    have htarget_dist : ‖γ 1 - η_prev‖ ≤ 2 * r_path := by
      have htri : ‖γ 1 - η_prev‖ ≤
          ‖γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ +
            ‖γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev‖ := by
        have heq : γ 1 - η_prev =
            (γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))) +
              (γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev) := by abel
        rw [heq]; exact norm_add_le _ _
      have hsym : ‖γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev‖ =
          ‖η_prev - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ := norm_sub_rev _ _
      linarith only [htri, hstep_last, hprev_err, hsym]
    have hnoise_M : ‖ϕ_seq M - resolventForwardMap S (γ 1)‖ ≤ δ := by
      have h1 := hnoise M hM (le_refl M)
      rwa [hM_div] at h1
    have hnoisy_fin := (htube _ htprev_mem η_prev hprev_err).2.2.2.2
      (γ 1) (ϕ_seq M) δ htarget_dist hδ (by linarith only [hδ_small, hr_pos]) hnoise_M m_final
    have h1 : (1 / 2 : ℝ) ^ m_final * ‖γ 1 - η_prev‖ ≤ (1 / 2 : ℝ) ^ m_final * (2 * r_path) :=
      mul_le_mul_of_nonneg_left htarget_dist (by positivity)
    exact hnoisy_fin.trans (add_le_add h1 le_rfl)
  refine ⟨hinv_j, hfinal_rate, fun hδ_pos m_final hm_fin => ?_⟩
  have hhalf := half_pow_mul_le_of_ceil_log2 (by linarith only [hr_pos] : 0 ≤ 2 * r_path)
    (by positivity : 0 < 2 * κ_path * δ) hm_fin
  have hr := hfinal_rate m_final
  linarith only [hhalf, hr]

/-- **CLEAN DOUBLY-EXPONENTIAL HOMOTOPY DBIM CONTINUATION THEOREM (`m_stage = 1`):**
on clean homotopy data (`ϕ_seq j = resolventForwardMap S (γ (j / M))`), just **ONE** DBIM step per
continuation stage (`m_stage ≥ 1`) preserves the tube invariant across ALL `M` stages, and the final
refinement converges **doubly-exponentially** (`≤ 2 * r_path * (1 / 2) ^ (2 ^ m_final - 1) → 0`)
to the arbitrarily strong scatterer `γ 1`! -/
theorem homotopyDbimChain_clean_doubly_exponential
    (S : LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    {κ_path r_path : ℝ} {M : ℕ} {K_sel : E → (F →L[𝕜] E)}
    (hr_pos : 0 < r_path) (hM : 1 ≤ M)
    (hgrid : ∀ j : ℕ, j < M →
      ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path)
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      IsUniformDbimTubePoint S κ_path r_path η_bg (K_sel η_bg))
    {η₀ : E} (hη₀ : ‖η₀ - γ 0‖ ≤ r_path)
    {m_stage : ℕ} (hm : 1 ≤ m_stage) :
    let ϕ_clean : ℕ → F := fun j => resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)))
    (∀ j : ℕ, j ≤ M →
      ‖homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
        IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j))) ∧
    (∀ m_final : ℕ,
      ‖homotopyDbimFinalRefine S K_sel ϕ_clean m_stage M m_final η₀ - γ 1‖ ≤
        (2 * r_path) * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
    Tendsto (fun m_final => homotopyDbimFinalRefine S K_sel ϕ_clean m_stage M m_final η₀)
      atTop (𝓝 (γ 1)) := by
  intro ϕ_clean
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_j : ∀ j : ℕ, j ≤ M →
      ‖homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
        IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
      rw [homotopyDbimChain_zero, h0]
      exact ⟨hη₀, (htube 0 ⟨le_refl 0, zero_le_one⟩ η₀ hη₀).1⟩
    | succ k ih =>
      intro hkM
      have hk_lt : k < M := Nat.lt_of_succ_le hkM
      obtain ⟨ih_err, _⟩ := ih hk_lt.le
      let η_k := homotopyDbimChain S K_sel ϕ_clean m_stage η₀ k
      have htk_mem : (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hM_pos.le,
          (div_le_one hM_pos).mpr (by exact_mod_cast hk_lt.le)⟩
      have htk1_mem : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
          (div_le_one hM_pos).mpr (by exact_mod_cast hkM)⟩
      have htarget_dist : ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤ 2 * r_path := by
        have htri : ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ ≤
            ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((k : ℝ) / (M : ℝ))‖ +
              ‖γ ((k : ℝ) / (M : ℝ)) - η_k‖ := by
          have heq : γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k =
              (γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((k : ℝ) / (M : ℝ))) +
                (γ ((k : ℝ) / (M : ℝ)) - η_k) := by abel
          rw [heq]; exact norm_add_le _ _
        have hsym : ‖γ ((k : ℝ) / (M : ℝ)) - η_k‖ = ‖η_k - γ ((k : ℝ) / (M : ℝ))‖ :=
          norm_sub_rev _ _
        linarith only [htri, hgrid k hk_lt, ih_err, hsym]
      have hclean_k := ((htube _ htk_mem η_k ih_err).2.2.2.1
        (γ (((k + 1 : ℕ) : ℝ) / (M : ℝ))) htarget_dist).1 m_stage
      have hexp_ge1 : 1 ≤ 2 ^ m_stage - 1 := by
        have h2m : 2 ≤ 2 ^ m_stage := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ m_stage := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hpow_le : (1 / 2 : ℝ) ^ (2 ^ m_stage - 1) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (2 ^ m_stage - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge1
          _ = 1 / 2 := pow_one _
      have herr_succ :
          ‖homotopyDbimChain S K_sel ϕ_clean m_stage η₀ (k + 1) -
            γ (((k + 1 : ℕ) : ℝ) / (M : ℝ))‖ ≤ r_path := by
        rw [homotopyDbimChain_succ]
        have h1 : ‖γ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - η_k‖ *
            (1 / 2 : ℝ) ^ (2 ^ m_stage - 1) ≤ (2 * r_path) * (1 / 2 : ℝ) :=
          mul_le_mul htarget_dist hpow_le (by positivity) (by linarith only [hr_pos])
        dsimp only [ϕ_clean] at hclean_k ⊢
        linarith only [hclean_k, h1]
      exact ⟨herr_succ, (htube _ htk1_mem _ herr_succ).1⟩
  have hM1_lt : M - 1 < M := Nat.sub_lt (by omega) zero_lt_one
  have hM1_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hM_div : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hM_pos.ne'
  obtain ⟨hprev_err, _⟩ := hinv_j (M - 1) hM1_lt.le
  let η_prev := homotopyDbimChain S K_sel ϕ_clean m_stage η₀ (M - 1)
  have htprev_mem : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_le_one hM_pos).mpr (by exact_mod_cast hM1_lt.le)⟩
  have hstep_last : ‖γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ ≤ r_path := by
    have h1 := hgrid (M - 1) hM1_lt
    rwa [hM1_succ, hM_div] at h1
  have htarget_dist : ‖γ 1 - η_prev‖ ≤ 2 * r_path := by
    have htri : ‖γ 1 - η_prev‖ ≤
        ‖γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ +
          ‖γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev‖ := by
      have heq : γ 1 - η_prev =
          (γ 1 - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))) +
            (γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev) := by abel
      rw [heq]; exact norm_add_le _ _
    have hsym : ‖γ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) - η_prev‖ =
        ‖η_prev - γ (((M - 1 : ℕ) : ℝ) / (M : ℝ))‖ := norm_sub_rev _ _
    linarith only [htri, hstep_last, hprev_err, hsym]
  obtain ⟨hfin_quad, hfin_tend⟩ := (htube _ htprev_mem η_prev hprev_err).2.2.2.1 (γ 1) htarget_dist
  have hϕM : ϕ_clean M = resolventForwardMap S (γ 1) := by
    dsimp only [ϕ_clean]; rw [hM_div]
  refine ⟨hinv_j, fun m_final => ?_, ?_⟩
  · unfold homotopyDbimFinalRefine
    rw [hϕM]
    exact (hfin_quad m_final).trans
      (mul_le_mul_of_nonneg_right htarget_dist (by positivity))
  · refine hfin_tend.congr fun m_final => ?_
    unfold homotopyDbimFinalRefine
    rw [hϕM]

end CompactPathHomotopyContinuation

/-!
## Section 3: Constructive Vacuum-to-`B` Homotopy Witness (`∀ B > 0`) & Beyond-Born Tracking
-/

section ConstructiveHomotopyWitnessAndTracking

/-- **CONSTRUCTIVE VACUUM-TO-ARBITRARY-`B` HOMOTOPY CONTINUATION WITNESS (`∀ B > 0`):**
on `scalarStrongContrastSystem` (`‖G‖ = 1`, where the Born series diverges for all `|η| ≥ 1`),
along the straight-line homotopy `γ(t) := (B + 1) * t` from **literal vacuum `γ(0) = 0`** to
**`γ(1) = B + 1`** (`B < ‖S.G‖ * ‖γ 1‖`, arbitrarily far past Born's convergence wall!):
starting from literal vacuum `η₀ = 0`, finite-stage predictor–corrector `homotopyDbimChain` walks
straight through the Born wall `|η| = 1` all the way to `γ 1` with:
1. Doubly-exponential clean accuracy `≤ (2 * r_path) * (1/2)^{2^m - 1} → 0` (using `m_stage = 1`);
2. Zero-accumulation noisy accuracy `≤ 10 * κ_path * δ` (using `m_stage = 2`,
   independent of `M`)! -/
theorem exists_vacuum_to_beyondBorn_homotopy_witness_gt {B : ℝ} (hB : 0 < B) :
    let S := scalarStrongContrastSystem
    let γ : ℝ → ℂ := fun t => (((B + 1) * t : ℝ) : ℂ)
    γ 0 = 0 ∧ B < ‖S.G‖ * ‖γ 1‖ ∧
      ∃ (κ_path r_path : ℝ) (M : ℕ) (K_sel : ℂ → (ℂ →L[ℂ] ℂ)),
        0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        (let ϕ_clean : ℕ → ℂ := fun j => resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)));
          (∀ m_final : ℕ,
            ‖homotopyDbimFinalRefine S K_sel ϕ_clean 1 M m_final 0 - γ 1‖ ≤
              (2 * r_path) * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
          Tendsto (fun m_final => homotopyDbimFinalRefine S K_sel ϕ_clean 1 M m_final 0)
            atTop (𝓝 (γ 1))) ∧
        (∀ (ϕ_seq : ℕ → ℂ) (δ : ℝ), 0 < δ → 8 * κ_path * δ ≤ r_path / 2 →
          (∀ j : ℕ, 1 ≤ j → j ≤ M →
            ‖ϕ_seq j - resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)))‖ ≤ δ) →
          ∀ m_final : ℕ,
            Nat.ceil (Real.log ((2 * r_path) / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
            ‖homotopyDbimFinalRefine S K_sel ϕ_seq 2 M m_final 0 - γ 1‖ ≤
              10 * κ_path * δ) := by
  intro S γ
  have hγ0 : γ 0 = 0 := by dsimp only [γ]; simp
  have hB1_pos : 0 < B + 1 := by linarith only [hB]
  have hB_lt : B < ‖S.G‖ * ‖γ 1‖ := by
    rw [scalarStrongContrastSystem_G_norm, one_mul]
    dsimp only [γ]
    rw [mul_one, Complex.norm_real, Real.norm_of_nonneg hB1_pos.le]
    linarith only [hB]
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
  have hγ_good : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - S.G (γ t)) ∧
        ∃ K_t : ℂ →L[ℂ] ℂ, ∀ x : ℂ, K_t (distortedBornDeriv S (γ t) x) = x := by
    intro t ht
    have hbt_nn : 0 ≤ (B + 1) * t := mul_nonneg hB1_pos.le ht.1
    have hct_pos : 0 < 1 + (B + 1) * t := by linarith only [hbt_nn]
    let c : ℂ := ((1 + (B + 1) * t : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hct_pos.ne'
    have h1mG : (1 : ℂ →L[ℂ] ℂ) - S.G (γ t) = c • (1 : ℂ →L[ℂ] ℂ) := by
      apply ContinuousLinearMap.ext; intro u
      change u - (-(γ t * u)) = c * u
      dsimp only [γ, c]; push_cast; ring
    have hunit_t : IsUnit (1 - S.G (γ t)) := by
      rw [h1mG]
      refine ⟨⟨c • (1 : ℂ →L[ℂ] ℂ), c⁻¹ • (1 : ℂ →L[ℂ] ℂ), ?_, ?_⟩, rfl⟩
      · apply ContinuousLinearMap.ext; intro u
        change c * (c⁻¹ * u) = u
        rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      · apply ContinuousLinearMap.ext; intro u
        change c⁻¹ * (c * u) = u
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hres_t : lsResolvent S (γ t) = c⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
      refine hunit_t.mul_left_cancel ?_
      have h1 : (1 - S.G (γ t)) * lsResolvent S (γ t) = 1 := Ring.mul_inverse_cancel _ hunit_t
      have h2 : (1 - S.G (γ t)) * (c⁻¹ • (1 : ℂ →L[ℂ] ℂ)) = 1 := by
        rw [h1mG]
        apply ContinuousLinearMap.ext; intro u
        change c * (c⁻¹ * u) = u
        rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      exact h1.trans h2.symm
    have hu_t : resolventTotalField S (γ t) = c⁻¹ := by
      unfold resolventTotalField; rw [hres_t]
      change c⁻¹ * 1 = c⁻¹; rw [mul_one]
    refine ⟨hunit_t, (c ^ 2) • (1 : ℂ →L[ℂ] ℂ), fun h => ?_⟩
    rw [distortedBornDeriv_apply, hu_t, hres_t]
    change c ^ 2 * (h * c⁻¹ + γ t * (c⁻¹ * (-(h * c⁻¹)))) = h
    have hγ_eq : γ t = c - 1 := by dsimp only [γ, c]; push_cast; ring
    rw [hγ_eq]; field_simp [hc_ne]; ring
  obtain ⟨κ_path, r_path, M, K_sel, hκ_pos, hr_pos, hM, hgrid, htube⟩ :=
    exists_compact_nonResonant_path_dbim_tube S γ hγ_cont hγ_good
  have hη₀ : ‖(0 : ℂ) - γ 0‖ ≤ r_path := by rw [hγ0, sub_self, norm_zero]; exact hr_pos.le
  obtain ⟨_, hclean_rate, hclean_tend⟩ :=
    homotopyDbimChain_clean_doubly_exponential S γ hr_pos hM hgrid htube hη₀ (le_refl 1)
  refine ⟨hγ0, hB_lt, κ_path, r_path, M, K_sel, hκ_pos, hr_pos, hM,
    ⟨hclean_rate, hclean_tend⟩, fun ϕ_seq δ hδ_pos hδ_sm hnoise => ?_⟩
  exact (homotopyDbimChain_noisy_zero_accumulation S γ hκ_pos hr_pos hM hgrid htube hη₀
    hδ_pos.le hδ_sm hnoise (le_refl 2)).2.2 hδ_pos

/-- **BEYOND-BORN ASYMPTOTIC TRAJECTORY TRACKING THEOREM (ZERO BORN SMALLNESS!):**
for ANY Banach `LippmannSchwingerSystem 𝕜 E U F` and ANY dynamical trajectory `η_traj : ℝ → E`
converging (`Tendsto η_traj atTop (𝓝 η_eq)`) to an **ARBITRARILY STRONG** non-resonant
left-invertible equilibrium `η_eq` (`IsUnit (1 - S.G η_eq)` and `K_eq ∘ DΦ_res(η_eq) = id`,
with `‖S.G‖ * ‖η_eq‖` completely unrestricted!), eventually for all `t` along the trajectory:
1. `η_traj t` is non-resonant (`IsUnit (1 - S.G (η_traj t))`);
2. `dbimIter` centered at `η_eq` recovers `η_traj t` **doubly-exponentially** on clean data AND to
   **optimal linear accuracy `≤ (1/2)^n * ‖η_traj t - η_eq‖ + 4 * κ_eq * δ`** on noisy data! -/
theorem beyondBorn_trajectory_tracking_of_tendsto {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_eq : E} (hunit_eq : IsUnit (1 - S.G η_eq))
    (K_eq : F →L[𝕜] E) (hleft_eq : ∀ x : E, K_eq (distortedBornDeriv S η_eq x) = x)
    {κ_eq : ℝ} (hK_le : ‖K_eq‖ ≤ κ_eq)
    {η_traj : ℝ → E} (htend : Tendsto η_traj atTop (𝓝 η_eq)) :
    ∃ R_db : ℝ, 0 < R_db ∧
      ∀ᶠ t : ℝ in atTop,
        IsUnit (1 - S.G (η_traj t)) ∧
        (∀ n : ℕ,
          ‖dbimIter S η_eq K_eq (resolventForwardMap S (η_traj t)) η_eq n - η_traj t‖ ≤
            ‖η_traj t - η_eq‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (dbimIter S η_eq K_eq (resolventForwardMap S (η_traj t)) η_eq)
          atTop (𝓝 (η_traj t)) ∧
        (∀ (ϕ_δ : F) (δ : ℝ), 0 ≤ δ → 4 * κ_eq * δ ≤ R_db / 2 →
          ‖ϕ_δ - resolventForwardMap S (η_traj t)‖ ≤ δ →
          ∀ n : ℕ, ‖dbimIter S η_eq K_eq ϕ_δ η_eq n - η_traj t‖ ≤
            (1 / 2 : ℝ) ^ n * ‖η_traj t - η_eq‖ + 4 * κ_eq * δ) := by
  obtain ⟨R_db, hRdb_pos, hnonres, hclean, hnoisy⟩ :=
    exists_beyondBorn_dbim_quadratic_basin S η_eq hunit_eq K_eq hleft_eq hK_le
  refine ⟨R_db, hRdb_pos, ?_⟩
  have hev : ∀ᶠ t : ℝ in atTop, ‖η_traj t - η_eq‖ < R_db / 2 := by
    have hsub : Tendsto (fun t : ℝ => ‖η_traj t - η_eq‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (htend.sub (tendsto_const_nhds (x := η_eq))).norm
    exact hsub.eventually (gt_mem_nhds (half_pos hRdb_pos))
  filter_upwards [hev] with t ht
  obtain ⟨hc1, hc2⟩ := hclean (η_traj t) ht.le
  exact ⟨hnonres (η_traj t) (by linarith only [ht, hRdb_pos]), hc1, hc2,
    fun ϕ_δ δ hδ hδ_bas hnoise n => hnoisy (η_traj t) ϕ_δ δ ht.le hδ hδ_bas hnoise n⟩

end ConstructiveHomotopyWitnessAndTracking

end MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
