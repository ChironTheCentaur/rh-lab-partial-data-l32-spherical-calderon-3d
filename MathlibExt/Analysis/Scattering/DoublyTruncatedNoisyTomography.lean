/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# Doubly-Truncated Noisy-Data Closed-Form Nonlinear Diffraction Tomography & Optimal Linear Rate

Bridge 4, Rung 7 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. Eliminates BOTH infinite-series idealizations (the infinite Papoulis–
Gerchberg Neumann series `K_SR` AND the infinite Inverse Born Series `∑' n, η_n`) while admitting
arbitrary additive measurement noise `ϕ_δ = Φ(η) + ε` (`‖ε‖ ≤ δ`):

1. **Perturbed-Preconditioner & Perturbed-Data Stability of the Closed-Form Inverse Born Series
   (`invBornPartialSum`, `invBorn_uniform_majorant_of_le`, `norm_invBornSum_sub_invBornSum_le`,
   `norm_doublyTruncated_noisy_sub_le`):**
   - Proves a uniform majorant bound for the closed-form Inverse Born Series under ANY family of
     preconditioners `‖K‖ ≤ κ` and datasets `‖K ϕ‖ ≤ a` with `‖S.G‖ · a < sharpDataRadius r_κ`.
   - Proves exact perturbed-preconditioner + noisy-data fixed-point stability
     `‖S.invBornSum K₁ ϕ₁ - S.invBornSum K₂ ϕ₂‖ ≤
        (1 - L)⁻¹ · (κ · ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ · ‖ϕ₂ - S.nonlinearPart η₂‖)`.
   - Deduces the **three-term doubly-truncated noisy-data error law** for the purely finite
     `O(N²)` estimator `η_{N,M}(ϕ_δ) = ∑_{n < N} S.invBornTerm K_M ϕ_δ n`:
     `‖η_{N,M}(ϕ_δ) - η‖ ≤ C_noise · δ + C_PG · ‖K_M - K‖ + C_IBS · ρ^{N+1}`.
2. **Finite-`M` Truncated Papoulis–Gerchberg Preconditioners (Single-View & Multi-Angle)
   (`papoulisGerchbergTruncCLM`, `norm_papoulisGerchbergTruncCLM_le`,
   `norm_papoulisGerchbergCLM_sub_trunc_le`, `multiAnglePapoulisGerchbergTruncCLM`,
   `norm_multiAnglePapoulisGerchbergCLM_sub_trunc_le`):**
   - Defines the purely finite `M`-iteration Papoulis–Gerchberg operator
     `K_SR^(M) = (∑_{m < M} (P_X P_Y)^m) P_X : L²(ℝᵈ) →L[ℂ] SupportedL2 X hX` and its multi-angle
     fused counterpart `K_multi^(M) = K_SR^(M) ∘ spectralFusionCLM Y`.
   - Proves uniform norm bounds `‖K_SR^(M)‖ ≤ (1 - α)⁻¹`, `‖K_multi^(M)‖ ≤ √|ι| (1 - α)⁻¹` and
     geometric operator convergence `‖K_SR - K_SR^(M)‖ ≤ α^M / (1 - α)`,
     `‖K_multi - K_multi^(M)‖ ≤ √|ι| α^M / (1 - α)`.
3. **Logarithmic-Depth Optimal Truncation Schedule & Optimal `O(δ)` Linear Convergence Rate
   (`optimalTruncOrder`, `exists_uniform_doublyTruncated_error_law`,
   `exists_optimal_linear_rate_doublyTruncated_schedule`):**
   - Proves uniform `(δ, M, N)`-independent constants `(C_noise, C_PG, C_IBS)` for the exact
     three-term error decomposition `C_noise · δ + C_PG · α^M + C_IBS · ρ^{N+1}`.
   - Choosing the explicit logarithmic depths `M(δ) = ⌈log δ / log α⌉` and
     `N(δ) = ⌈log δ / log ρ⌉` achieves **optimal linear-in-noise convergence**
     `‖η_{N(δ), M(δ)}(ϕ_δ) - η‖ ≤ C_opt · δ` for all `0 < δ < δ₀` with only `O(log(1/δ))`
     iterations in both loops.
4. **Concrete Single-View & Multi-Angle 3D Outgoing Helmholtz Doubly-Truncated Noisy Recovery
   (`helmholtz3D_doublyTruncated_noisy_optimal_rate`,
   `multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate`,
   `multiAngle_helmholtz3D_fup_doublyTruncated_noisy`):**
   - Instantiates the optimal-rate doubly-truncated noisy-data recovery theorem directly onto
     single-view `helmholtz3DSystem`, multi-angle `multiAngleHelmholtz3DSystem`, and Pillar #6B
     Cohen FUP super-resolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-! ### Section 1: Uniform majorants & perturbed-preconditioner stability for Inverse Born Series -/

section PerturbedInverseBorn

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Purely finite `N`-term closed-form Inverse Born partial sum `∑_{n < N} η_n(ϕ)`. -/
def invBornPartialSum (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (ϕ : F) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N, S.invBornTerm K ϕ n

private lemma sum_range_cauchy_eq_filter' {α : Type*} [AddCommMonoid α]
    (f : ℕ → ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), f j (n - j) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), f p.1 p.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨n₁, j₁⟩ hs₁ ⟨n₂, j₂⟩ hs₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
    have h1 : j₁ = j₂ := congrArg Prod.fst heq
    have h2 : n₁ - j₁ = n₂ - j₂ := congrArg Prod.snd heq
    have h0 : n₁ = n₂ := by omega
    exact Sigma.ext h0 (heq_of_eq h1)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨i + j, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · exact Prod.ext rfl (by dsimp only; omega)
  · intro _ _; rfl

/-- Partial-sum majorant bound valid uniformly for any preconditioner `‖K‖ ≤ κ` and data
satisfying `‖K ϕ‖ ≤ a`. -/
theorem invBorn_partial_sum_le_of_le (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (ϕ : F) {κ a w B : ℝ} (hκ : 0 ≤ κ) (hK : ‖K‖ ≤ κ) (hϕa : ‖K ϕ‖ ≤ a)
    (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hBeq : B = ‖S.u₀‖ + ‖S.G‖ * w * B)
    (hweq : w = a + κ * ‖S.M‖ * w * (B - ‖S.u₀‖)) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), ‖S.invBornField K ϕ n‖ ≤ B) ∧
      (∑ n ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ n‖ ≤ w) := by
  intro N
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, invBornField_zero, invBornTerm_zero]
    have hBU : ‖S.u₀‖ ≤ B := by
      have hnn : 0 ≤ ‖S.G‖ * w * B := by positivity
      linarith
    have hwA : a ≤ w := by
      have : 0 ≤ κ * ‖S.M‖ * w * (B - ‖S.u₀‖) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hBU)
      linarith
    exact ⟨hBU, hϕa.trans hwA⟩
  | succ N ih =>
    obtain ⟨hB_prev, hw_prev⟩ := ih
    have hB_next : ∑ n ∈ Finset.range (N + 2), ‖S.invBornField K ϕ n‖ ≤ B := by
      rw [Finset.sum_range_succ', invBornField_zero]
      have htail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K ϕ (k + 1)‖ ≤
          ‖S.G‖ * w * B := by
        calc ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K ϕ (k + 1)‖
            ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
                ‖S.G‖ * ‖S.invBornTerm K ϕ j‖ * ‖S.invBornField K ϕ (k - j)‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [invBornField_succ]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              exact (S.G.le_opNorm₂ _ _).trans (le_of_eq (by ring))
          _ = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                (fun p => p.1 + p.2 < N + 1),
                ‖S.G‖ * ‖S.invBornTerm K ϕ p.1‖ * ‖S.invBornField K ϕ p.2‖ :=
              sum_range_cauchy_eq_filter'
                (fun i j => ‖S.G‖ * ‖S.invBornTerm K ϕ i‖ * ‖S.invBornField K ϕ j‖) (N + 1)
          _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
                ‖S.G‖ * ‖S.invBornTerm K ϕ p.1‖ * ‖S.invBornField K ϕ p.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                positivity
          _ = ‖S.G‖ * (∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ i‖) *
                (∑ j ∈ Finset.range (N + 1), ‖S.invBornField K ϕ j‖) := by
              rw [Finset.sum_product]
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ ‖S.G‖ * w * B := by
              have hnn1 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ i‖ :=
                Finset.sum_nonneg fun _ _ => norm_nonneg _
              gcongr
      linarith
    refine ⟨hB_next, ?_⟩
    rw [Finset.sum_range_succ', invBornTerm_zero]
    have hB_tail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K ϕ (k + 1)‖ ≤ B - ‖S.u₀‖ := by
      have hsplit := Finset.sum_range_succ' (fun n => ‖S.invBornField K ϕ n‖) (N + 1)
      rw [invBornField_zero] at hsplit
      linarith
    have hw_tail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ (k + 1)‖ ≤
        κ * ‖S.M‖ * w * (B - ‖S.u₀‖) := by
      calc ∑ k ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ (k + 1)‖
          ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
              κ * ‖S.M‖ * ‖S.invBornTerm K ϕ j‖ * ‖S.invBornField K ϕ (k - j + 1)‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [invBornTerm_succ, norm_neg]
            refine (K.le_opNorm _).trans ?_
            calc ‖K‖ * ‖∑ j ∈ Finset.range (k + 1),
                    S.M (S.invBornTerm K ϕ j) (S.invBornField K ϕ (k + 1 - j))‖
                ≤ κ * ∑ j ∈ Finset.range (k + 1),
                    ‖S.M (S.invBornTerm K ϕ j) (S.invBornField K ϕ (k + 1 - j))‖ :=
                  mul_le_mul hK (norm_sum_le _ _) (norm_nonneg _) hκ
              _ = ∑ j ∈ Finset.range (k + 1),
                    κ * ‖S.M (S.invBornTerm K ϕ j) (S.invBornField K ϕ (k + 1 - j))‖ :=
                  Finset.mul_sum _ _ _
              _ ≤ ∑ j ∈ Finset.range (k + 1),
                    κ * ‖S.M‖ * ‖S.invBornTerm K ϕ j‖ * ‖S.invBornField K ϕ (k - j + 1)‖ := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hidx : k + 1 - j = k - j + 1 := by
                    have := Finset.mem_range.mp hj; omega
                  rw [hidx]
                  have hM := S.M.le_opNorm₂ (S.invBornTerm K ϕ j) (S.invBornField K ϕ (k - j + 1))
                  calc κ * ‖S.M (S.invBornTerm K ϕ j) (S.invBornField K ϕ (k - j + 1))‖
                      ≤ κ * (‖S.M‖ * ‖S.invBornTerm K ϕ j‖ *
                          ‖S.invBornField K ϕ (k - j + 1)‖) := by gcongr
                    _ = κ * ‖S.M‖ * ‖S.invBornTerm K ϕ j‖ *
                          ‖S.invBornField K ϕ (k - j + 1)‖ := by ring
        _ = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p => p.1 + p.2 < N + 1),
              κ * ‖S.M‖ * ‖S.invBornTerm K ϕ p.1‖ * ‖S.invBornField K ϕ (p.2 + 1)‖ :=
            sum_range_cauchy_eq_filter'
              (fun i j => κ * ‖S.M‖ * ‖S.invBornTerm K ϕ i‖ *
                ‖S.invBornField K ϕ (j + 1)‖) (N + 1)
        _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
              κ * ‖S.M‖ * ‖S.invBornTerm K ϕ p.1‖ * ‖S.invBornField K ϕ (p.2 + 1)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              positivity
        _ = κ * ‖S.M‖ *
              (∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ i‖) *
              (∑ j ∈ Finset.range (N + 1), ‖S.invBornField K ϕ (j + 1)‖) := by
            rw [Finset.sum_product]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ κ * ‖S.M‖ * w * (B - ‖S.u₀‖) := by
            have hnn1 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K ϕ i‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            have hnn2 : 0 ≤ ∑ j ∈ Finset.range (N + 1), ‖S.invBornField K ϕ (j + 1)‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            gcongr
    linarith

/-- **Uniform Majorant Theorem for the Closed-Form Inverse Born Series:**
For ANY `κ ≥ 0` and ANY uniform data bound `a ≥ 0` satisfying
`‖S.G‖ * a < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)`, there exists a single constant `w_max ≥ 0`
(depending ONLY on `S, κ, a`) with `‖S.G‖ * w_max < sharpContrastRadius (κ * ‖S.M‖ * ‖S.u₀‖)`
such that for EVERY preconditioner `‖K‖ ≤ κ` and EVERY dataset `ϕ` with `‖K ϕ‖ ≤ a`, the Inverse
Born Series converges absolutely with `∑' n, ‖S.invBornTerm K ϕ n‖ ≤ w_max` and
`‖S.invBornSum K ϕ‖ ≤ w_max`. -/
theorem invBorn_uniform_majorant_of_le (S : LippmannSchwingerSystem 𝕜 E U F) {κ a : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hsharp : ‖S.G‖ * a < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    ∃ w_max : ℝ, 0 ≤ w_max ∧
      ‖S.G‖ * w_max < sharpContrastRadius (κ * ‖S.M‖ * ‖S.u₀‖) ∧
      ∀ (K : F →L[𝕜] E) (ϕ : F), ‖K‖ ≤ κ → ‖K ϕ‖ ≤ a →
        Summable (fun n => ‖S.invBornTerm K ϕ n‖) ∧
        (∑' n : ℕ, ‖S.invBornTerm K ϕ n‖ ≤ w_max) ∧
        ‖S.invBornSum K ϕ‖ ≤ w_max := by
  have hm : 0 ≤ κ * ‖S.M‖ := by positivity
  obtain ⟨w, B, hw, hB, hgw_crit, _, hBeq, hweq, _⟩ :=
    exists_majorant_root (norm_nonneg S.G) hm (norm_nonneg S.u₀) ha hsharp
  refine ⟨w, hw, hgw_crit, fun K ϕ hK hϕa => ?_⟩
  have hpart := invBorn_partial_sum_le_of_le S K ϕ hκ hK hϕa hw hB hBeq hweq
  have hsum_abs : Summable fun n => ‖S.invBornTerm K ϕ n‖ := by
    refine summable_of_sum_range_le (c := w) (fun _ => norm_nonneg _) fun N => ?_
    cases N with
    | zero => simpa using hw
    | succ N => exact (hpart N).2
  have htsum_le : ∑' n : ℕ, ‖S.invBornTerm K ϕ n‖ ≤ w :=
    hsum_abs.tsum_le_of_sum_range_le fun N => by
      cases N with
      | zero => simpa using hw
      | succ N => exact (hpart N).2
  exact ⟨hsum_abs, htsum_le, (norm_tsum_le_tsum_norm hsum_abs).trans htsum_le⟩

theorem invBornSum_norm_lt_sharpContrastRadius_of_le (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) {κ : ℝ} (hκ : 0 ≤ κ) (hK : ‖K‖ ≤ κ) {ϕ : F}
    (hϕ : ‖S.G‖ * ‖K ϕ‖ < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    ‖S.G‖ * ‖S.invBornSum K ϕ‖ < sharpContrastRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
  obtain ⟨w_max, _, hgw_crit, hbound⟩ :=
    invBorn_uniform_majorant_of_le S hκ (norm_nonneg (K ϕ)) hϕ
  have hle := (hbound K ϕ hK le_rfl).2.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (norm_nonneg S.G)) hgw_crit

/-- **General Perturbed-Preconditioner + Perturbed-Data Stability for the Inverse Born Series:**
For ANY two bounded preconditioners `‖K₁‖ ≤ κ`, `‖K₂‖ ≤ κ` and ANY two datasets `ϕ₁, ϕ₂` inside
the `κ`-controlled sharp data ball `‖S.G‖ · ‖Kᵢ ϕᵢ‖ < sharpDataRadius (κ · ‖S.M‖ · ‖S.u₀‖)`,
the closed-form reconstructions `η₁ = S.invBornSum K₁ ϕ₁` and `η₂ = S.invBornSum K₂ ϕ₂` satisfy
`L < 1` and
`‖η₁ - η₂‖ ≤ (1 - L)⁻¹ · (κ · ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ · ‖ϕ₂ - S.nonlinearPart η₂‖)`. -/
theorem norm_invBornSum_sub_invBornSum_le [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {κ : ℝ} (hκ : 0 ≤ κ)
    (K₁ K₂ : F →L[𝕜] E) (hK₁ : ‖K₁‖ ≤ κ) (hK₂ : ‖K₂‖ ≤ κ) {ϕ₁ ϕ₂ : F}
    (h₁ : ‖S.G‖ * ‖K₁ ϕ₁‖ < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖))
    (h₂ : ‖S.G‖ * ‖K₂ ϕ₂‖ < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    let η₁ := S.invBornSum K₁ ϕ₁
    let η₂ := S.invBornSum K₂ ϕ₂
    let R := max ‖η₁‖ ‖η₂‖
    let L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    L < 1 ∧ ‖η₁ - η₂‖ ≤
      (1 - L)⁻¹ * (κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖) := by
  dsimp only
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrκ : 0 ≤ rκ := by positivity
  have h₁' : ‖S.G‖ * ‖K₁ ϕ₁‖ < sharpDataRadius (‖K₁‖ * ‖S.M‖ * ‖S.u₀‖) := by
    have hr1 : ‖K₁‖ * ‖S.M‖ * ‖S.u₀‖ ≤ rκ := by
      dsimp only [rκ]; gcongr
    exact h₁.trans_le (sharpDataRadius_anti (by positivity) hr1)
  have h₂' : ‖S.G‖ * ‖K₂ ϕ₂‖ < sharpDataRadius (‖K₂‖ * ‖S.M‖ * ‖S.u₀‖) := by
    have hr2 : ‖K₂‖ * ‖S.M‖ * ‖S.u₀‖ ≤ rκ := by
      dsimp only [rκ]; gcongr
    exact h₂.trans_le (sharpDataRadius_anti (by positivity) hr2)
  have hfp₁ := (S.invBorn_converges_and_fixedPoint K₁ h₁').2.2.2.2
  have hfp₂ := (S.invBorn_converges_and_fixedPoint K₂ h₂').2.2.2.2
  set η₁ := S.invBornSum K₁ ϕ₁
  set η₂ := S.invBornSum K₂ ϕ₂
  set R := max ‖η₁‖ ‖η₂‖
  set L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hη₁_crit := invBornSum_norm_lt_sharpContrastRadius_of_le S K₁ hκ hK₁ h₁
  have hη₂_crit := invBornSum_norm_lt_sharpContrastRadius_of_le S K₂ hκ hK₂ h₂
  have hgR_crit : ‖S.G‖ * R < sharpContrastRadius rκ := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg S.G)]
    exact max_lt hη₁_crit hη₂_crit
  have hgR1 : ‖S.G‖ * R < 1 := hgR_crit.trans_le (sharpContrastRadius_le_one rκ)
  have h1m_pos : 0 < 1 - ‖S.G‖ * R := sub_pos.mpr hgR1
  have hL_lt : L < 1 := by
    dsimp only [L]
    rw [div_lt_one (sq_pos_of_pos h1m_pos)]
    have hgt : Real.sqrt (rκ / (1 + rκ)) < 1 - ‖S.G‖ * R := by
      rw [sharpContrastRadius] at hgR_crit; linarith
    have hsq : rκ / (1 + rκ) < (1 - ‖S.G‖ * R) ^ 2 := by
      calc rκ / (1 + rκ) = Real.sqrt (rκ / (1 + rκ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (1 - ‖S.G‖ * R) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hmul : rκ < (1 - ‖S.G‖ * R) ^ 2 * (1 + rκ) := (div_lt_iff₀ (by linarith)).mp hsq
    have hlhs : κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) =
        rκ * (‖S.G‖ * R) * (2 - ‖S.G‖ * R) := by dsimp only [rκ]; ring
    rw [hlhs]; nlinarith
  refine ⟨hL_lt, ?_⟩
  have hdiff_eq : η₁ - η₂ =
      K₁ (ϕ₁ - ϕ₂) + (K₁ - K₂) (ϕ₂ - S.nonlinearPart η₂) -
        K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂) := by
    simp only [map_sub, sub_apply]
    nth_rw 1 [hfp₁, hfp₂]
    abel
  have hstep : ‖η₁ - η₂‖ ≤
      κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖ + L * ‖η₁ - η₂‖ := by
    have hlip := S.norm_nonlinearPart_sub_le hR_nn hgR1 (le_max_left _ _) (le_max_right _ _)
    have h1 : ‖K₁ (ϕ₁ - ϕ₂)‖ ≤ κ * ‖ϕ₁ - ϕ₂‖ :=
      (K₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))
    have h2 : ‖(K₁ - K₂) (ϕ₂ - S.nonlinearPart η₂)‖ ≤
        ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖ :=
      (K₁ - K₂).le_opNorm _
    have h3 : ‖K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ ≤ L * ‖η₁ - η₂‖ := by
      calc ‖K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖
          ≤ κ * ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖ :=
            (K₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))
        _ ≤ κ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
              (1 - ‖S.G‖ * R) ^ 2 * ‖η₁ - η₂‖) := by gcongr
        _ = L * ‖η₁ - η₂‖ := by dsimp only [L]; ring
    calc ‖η₁ - η₂‖
        = ‖K₁ (ϕ₁ - ϕ₂) + (K₁ - K₂) (ϕ₂ - S.nonlinearPart η₂) -
            K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ := congrArg norm hdiff_eq
      _ ≤ ‖K₁ (ϕ₁ - ϕ₂) + (K₁ - K₂) (ϕ₂ - S.nonlinearPart η₂)‖ +
            ‖K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ := norm_sub_le _ _
      _ ≤ (‖K₁ (ϕ₁ - ϕ₂)‖ + ‖(K₁ - K₂) (ϕ₂ - S.nonlinearPart η₂)‖) +
            ‖K₁ (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖ + L * ‖η₁ - η₂‖ := by linarith
  have h1mL_pos : 0 < 1 - L := sub_pos.mpr hL_lt
  have hmul_le : (1 - L) * ‖η₁ - η₂‖ ≤
      κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖ := by linarith
  calc ‖η₁ - η₂‖
      ≤ (κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖) / (1 - L) :=
        (le_div_iff₀' h1mL_pos).mpr hmul_le
    _ = (1 - L)⁻¹ * (κ * ‖ϕ₁ - ϕ₂‖ + ‖K₁ - K₂‖ * ‖ϕ₂ - S.nonlinearPart η₂‖) := by ring

/-- Helper: contrast-ball bound `‖S.G‖ * ‖η‖ < c * sharpDataRadius r_κ` (`c ≤ 1 / 2`) implies
exact-data bound `‖S.G‖ * ‖K (S.forwardMap η)‖ < 2 * c * sharpDataRadius r_κ`. -/
theorem norm_leftInv_forwardMap_lt_of_contrast_bound [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ c : ℝ} (hκ : 0 ≤ κ) (hK : ‖K‖ ≤ κ)
    (hc : c ≤ 1 / 2) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < c * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    ‖S.G‖ * ‖K (S.forwardMap η)‖ < 2 * c * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
  set r := κ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  set q := ‖S.G‖ * ‖η‖
  have hq0 : 0 ≤ q := by positivity
  have hx_pos : 0 < sharpDataRadius r := sharpDataRadius_pos hr
  have hx_le : sharpDataRadius r ≤ 1 := sharpDataRadius_le_one hr
  have hq_lt_half_x : q < sharpDataRadius r / 2 := by
    have hmul : c * sharpDataRadius r ≤ (1 / 2) * sharpDataRadius r :=
      mul_le_mul_of_nonneg_right hc hx_pos.le
    linarith
  have hq1 : q < 1 := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hK_le : ‖K (S.forwardMap η)‖ ≤
      ‖η‖ + κ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q) := by
    rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, map_add, hleft η]
    calc ‖η + K (S.nonlinearPart η)‖
        ≤ ‖η‖ + ‖K (S.nonlinearPart η)‖ := norm_add_le _ _
      _ ≤ ‖η‖ + κ * ‖S.nonlinearPart η‖ := by
          gcongr; exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
      _ ≤ ‖η‖ + κ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q)) := by
          gcongr
          have := S.norm_forwardMap_sub_firstBorn_le hq1
          rwa [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, add_sub_cancel_left] at this
      _ = ‖η‖ + κ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q) := by ring
  have hmul_le : ‖S.G‖ * ‖K (S.forwardMap η)‖ ≤ q + r * q ^ 2 / (1 - q) := by
    calc ‖S.G‖ * ‖K (S.forwardMap η)‖
        ≤ ‖S.G‖ * (‖η‖ + κ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q)) := by gcongr
      _ = q + r * q ^ 2 / (1 - q) := by dsimp only [q, r]; ring
  have hx_inv : (1 + 2 * r) * sharpDataRadius r ≤ 1 := by
    rw [sharpDataRadius]
    have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hprod : (Real.sqrt (1 + r) - Real.sqrt r) * (Real.sqrt (1 + r) + Real.sqrt r) = 1 := by
      nlinarith
    have hsq : (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 *
        (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 = 1 := by
      linear_combination (Real.sqrt (1 + r) - Real.sqrt r) *
        (Real.sqrt (1 + r) + Real.sqrt r) * hprod + hprod
    have hge : 1 + 2 * r ≤ (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (1 + r) * Real.sqrt r :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hnn_sq : 0 ≤ (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 := sq_nonneg _
    nlinarith
  have hrq_lt : r * q < 1 - q := by nlinarith
  have hrq_div : r * q ^ 2 / (1 - q) ≤ q := by
    rw [div_le_iff₀ h1mq_pos]
    nlinarith
  linarith

/-- **Three-Term Doubly-Truncated Noisy-Data Error Decomposition Theorem:**
For any true contrast `η` in the `κ`-controlled contrast ball, exact left inverse `K`, approximate
preconditioner `K_M` (`‖K‖, ‖K_M‖ ≤ κ`), and noisy data `ϕ_δ` (`‖ϕ_δ - S.forwardMap η‖ ≤ δ`,
`‖S.G‖ · ‖K_M ϕ_δ‖ < ρ · sharpDataRadius (κ · ‖S.M‖ · ‖S.u₀‖)` with `0 < ρ < 1`), the purely finite
`N`-term closed-form reconstruction `invBornPartialSum S K_M ϕ_δ N` obeys:
`‖η_{N,M}(ϕ_δ) - η‖ ≤
  (1 - L)⁻¹ · κ · δ + (1 - L)⁻¹ · ‖S.M‖ · ‖S.u₀‖ · ‖η‖ · ‖K_M - K‖ +
  ρ^{N+1} · ∑' n, ‖S.invBornTerm K_M (ρ⁻¹ • ϕ_δ) n‖`. -/
theorem norm_doublyTruncated_noisy_sub_le [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (K K_M : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x)
    (hK : ‖K‖ ≤ κ) (hKM : ‖K_M‖ ≤ κ) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) / 2)
    {ϕ_δ : F} (hnoise : ‖ϕ_δ - S.forwardMap η‖ ≤ δ)
    (hϕδ : ‖S.G‖ * ‖K_M ϕ_δ‖ < ρ * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) (N : ℕ) :
    let R := max ‖S.invBornSum K_M ϕ_δ‖ ‖η‖
    let L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    L < 1 ∧ ‖invBornPartialSum S K_M ϕ_δ N - η‖ ≤
      (1 - L)⁻¹ * κ * δ +
      (1 - L)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * ‖K_M - K‖ +
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K_M (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ := by
  dsimp only
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrκ : 0 ≤ rκ := by positivity
  have hrad_pos : 0 < sharpDataRadius rκ := sharpDataRadius_pos hrκ
  have hη_rec : S.invBornSum K (S.forwardMap η) = η := by
    have hrK : ‖K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ rκ := by dsimp only [rκ]; gcongr
    have hη' : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
      hη.trans_le
        (div_le_div_of_nonneg_right (sharpDataRadius_anti (by positivity) hrK) zero_le_two)
    exact (S.inverseBornSeries_recovers_of_contrast_bound K hleft hη').tsum_eq
  have hKϕ_lt : ‖S.G‖ * ‖K (S.forwardMap η)‖ < sharpDataRadius rκ := by
    have h := norm_leftInv_forwardMap_lt_of_contrast_bound S K hleft hκ hK (c := 1 / 2) le_rfl
      (η := η) (by linarith)
    linarith
  have hKMϕ_lt : ‖S.G‖ * ‖K_M ϕ_δ‖ < sharpDataRadius rκ := by nlinarith
  obtain ⟨hL_lt, hstab⟩ :=
    norm_invBornSum_sub_invBornSum_le S hκ K_M K hKM hK hKMϕ_lt hKϕ_lt
  rw [hη_rec] at hL_lt hstab
  refine ⟨hL_lt, ?_⟩
  set L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * max ‖S.invBornSum K_M ϕ_δ‖ ‖η‖ *
      (2 - ‖S.G‖ * max ‖S.invBornSum K_M ϕ_δ‖ ‖η‖) /
      (1 - ‖S.G‖ * max ‖S.invBornSum K_M ϕ_δ‖ ‖η‖) ^ 2
  have h1mL_pos : 0 < 1 - L := sub_pos.mpr hL_lt
  have hη1 : ‖S.G‖ * ‖η‖ < 1 := by
    have hle1 : sharpDataRadius rκ ≤ 1 := sharpDataRadius_le_one hrκ
    linarith
  have hfirst_eq : S.forwardMap η - S.nonlinearPart η = S.firstBorn η := by
    rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hη1, add_sub_cancel_right]
  have hfirst_norm : ‖S.forwardMap η - S.nonlinearPart η‖ ≤ ‖S.M‖ * ‖S.u₀‖ * ‖η‖ := by
    rw [hfirst_eq, firstBorn_apply]
    calc ‖S.M η S.u₀‖ ≤ ‖S.M‖ * ‖η‖ * ‖S.u₀‖ := S.M.le_opNorm₂ η S.u₀
      _ = ‖S.M‖ * ‖S.u₀‖ * ‖η‖ := by ring
  have hKMϕ_rho : ‖S.G‖ * ‖K_M ϕ_δ‖ < ρ * sharpDataRadius (‖K_M‖ * ‖S.M‖ * ‖S.u₀‖) := by
    have hrKM : ‖K_M‖ * ‖S.M‖ * ‖S.u₀‖ ≤ rκ := by dsimp only [rκ]; gcongr
    exact hϕδ.trans_le (mul_le_mul_of_nonneg_left
      (sharpDataRadius_anti (by positivity) hrKM) hρ0.le)
  have htrunc := S.norm_invBornSum_sub_partial_le K_M hρ0 hρ1 hKMϕ_rho N
  have htrunc' : ‖invBornPartialSum S K_M ϕ_δ N - S.invBornSum K_M ϕ_δ‖ ≤
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K_M (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ := by
    rw [norm_sub_rev]
    exact htrunc
  have hstab' : ‖S.invBornSum K_M ϕ_δ - η‖ ≤
      (1 - L)⁻¹ * κ * δ + (1 - L)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * ‖K_M - K‖ := by
    have hinner : κ * ‖ϕ_δ - S.forwardMap η‖ + ‖K_M - K‖ * ‖S.forwardMap η - S.nonlinearPart η‖ ≤
        κ * δ + ‖K_M - K‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hnoise hκ)
        (mul_le_mul_of_nonneg_left hfirst_norm (norm_nonneg _))
    calc ‖S.invBornSum K_M ϕ_δ - η‖
        ≤ (1 - L)⁻¹ * (κ * ‖ϕ_δ - S.forwardMap η‖ +
            ‖K_M - K‖ * ‖S.forwardMap η - S.nonlinearPart η‖) := hstab
      _ ≤ (1 - L)⁻¹ * (κ * δ + ‖K_M - K‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖)) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr h1mL_pos.le)
      _ = (1 - L)⁻¹ * κ * δ + (1 - L)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * ‖K_M - K‖ := by ring
  have htri : ‖invBornPartialSum S K_M ϕ_δ N - η‖ ≤
      ‖S.invBornSum K_M ϕ_δ - η‖ +
        ‖invBornPartialSum S K_M ϕ_δ N - S.invBornSum K_M ϕ_δ‖ := by
    simpa [add_comm, sub_add_sub_cancel] using
      norm_add_le (invBornPartialSum S K_M ϕ_δ N - S.invBornSum K_M ϕ_δ)
        (S.invBornSum K_M ϕ_δ - η)
  exact htri.trans (add_le_add hstab' htrunc')

end PerturbedInverseBorn

/-! ### Section 2: Finite-`M` truncated Papoulis–Gerchberg preconditioners -/

section TruncatedPapoulisGerchberg

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

theorem pow_spatial_spectral_mem_supportedL2 (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (m : ℕ) (ψ : L2R d) :
    ((spatialProj X hX * spectralProj Y hY) ^ m * spatialProj X hX) ψ ∈ SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  set P := spatialProj X hX
  set Q := spectralProj Y hY
  have hPP : P * P = P := spatialProj_mul_self X hX
  cases m with
  | zero =>
    have h := congrArg (fun A : L2R d →L[ℂ] L2R d => A ψ) hPP
    simpa [pow_zero, one_mul, mul_apply_eq_comp] using h
  | succ m =>
    have hpow : P * ((P * Q) ^ (m + 1) * P) = (P * Q) ^ (m + 1) * P := by
      rw [pow_succ']
      calc P * (P * Q * (P * Q) ^ m * P)
          = (P * P) * Q * (P * Q) ^ m * P := by simp only [mul_assoc]
        _ = P * Q * (P * Q) ^ m * P := by rw [hPP]
    have h := congrArg (fun A : L2R d →L[ℂ] L2R d => A ψ) hpow
    simpa [mul_apply_eq_comp] using h

theorem sum_pow_spatial_spectral_mem_supportedL2 (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (M : ℕ) (ψ : L2R d) :
    ((∑ m ∈ Finset.range M, (spatialProj X hX * spectralProj Y hY) ^ m) * spatialProj X hX) ψ ∈
      SupportedL2 X hX := by
  rw [Finset.sum_mul, FunLike.coe_sum, Finset.sum_apply]
  exact Submodule.sum_mem (SupportedL2 X hX) fun m _ =>
    pow_spatial_spectral_mem_supportedL2 X Y hX hY m ψ

/-- **Purely Finite `M`-Term Truncated Papoulis–Gerchberg Super-Resolution Preconditioner:**
`K_SR^(M)(ψ) = ∑_{m < M} (P_X P_Y)^m (P_X ψ) ∈ SupportedL2 X hX`. -/
def papoulisGerchbergTruncCLM (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (M : ℕ) : L2R d →L[ℂ] SupportedL2 X hX :=
  ((∑ m ∈ Finset.range M, (spatialProj X hX * spectralProj Y hY) ^ m) *
      spatialProj X hX).codRestrict
    (SupportedL2 X hX) fun ψ =>
      sum_pow_spatial_spectral_mem_supportedL2 X Y hX hY M ψ

/-- Uniform operator-norm bound `‖papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹`
for all `M`. -/
theorem norm_papoulisGerchbergTruncCLM_le (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα : α < 1) (M : ℕ) :
    ‖papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹ := by
  set T := spatialProj X hX * spectralProj Y hY
  have hα_nn : 0 ≤ α := (norm_nonneg T).trans hnorm
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsum_le : ‖∑ m ∈ Finset.range M, T ^ m‖ ≤ (1 - α)⁻¹ := by
    have hgeom : Summable fun m : ℕ => α ^ m := summable_geometric_of_lt_one hα_nn hα
    calc ‖∑ m ∈ Finset.range M, T ^ m‖
        ≤ ∑ m ∈ Finset.range M, ‖T ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range M, α ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          cases m with
          | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
          | succ m =>
            exact (norm_pow_le' T (Nat.succ_pos m)).trans
              (pow_le_pow_left₀ (norm_nonneg T) hnorm (m + 1))
      _ ≤ ∑' m : ℕ, α ^ m := hgeom.sum_le_tsum (Finset.range M) fun _ _ => pow_nonneg hα_nn _
      _ = (1 - α)⁻¹ := tsum_geometric_of_lt_one hα_nn hα
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1α.le) fun ψ => ?_
  change ‖((∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX) ψ‖ ≤ (1 - α)⁻¹ * ‖ψ‖
  calc ‖((∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX) ψ‖
      ≤ ‖(∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX‖ * ‖ψ‖ :=
        ContinuousLinearMap.le_opNorm _ ψ
    _ ≤ (‖∑ m ∈ Finset.range M, T ^ m‖ * ‖spatialProj X hX‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg ψ)
    _ ≤ ((1 - α)⁻¹ * 1) * ‖ψ‖ := by
        gcongr; exact norm_spatialProj_le_one X hX
    _ = (1 - α)⁻¹ * ‖ψ‖ := by rw [mul_one]

/-- **Geometric Operator Convergence of Truncated Papoulis–Gerchberg Preconditioner:**
`‖papoulisGerchbergCLM - papoulisGerchbergTruncCLM M‖ ≤ α^M / (1 - α)`. -/
theorem norm_papoulisGerchbergCLM_sub_trunc_le (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα : α < 1) (M : ℕ) :
    ‖papoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hα) -
        papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ α ^ M / (1 - α) := by
  set T := spatialProj X hX * spectralProj Y hY
  have hT : ‖T‖ < 1 := hnorm.trans_lt hα
  have hα_nn : 0 ≤ α := (norm_nonneg T).trans hnorm
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  have hsub_val :
      ((papoulisGerchbergCLM X Y hX hY hT - papoulisGerchbergTruncCLM X Y hX hY M) ψ : L2R d) =
      ((neumannInverse T - ∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX) ψ := by
    change (neumannInverse T * spatialProj X hX) ψ -
        ((∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX) ψ = _
    rw [sub_mul, sub_apply]
  change ‖((papoulisGerchbergCLM X Y hX hY hT - papoulisGerchbergTruncCLM X Y hX hY M) ψ :
      L2R d)‖ ≤ α ^ M / (1 - α) * ‖ψ‖
  rw [hsub_val]
  have htrunc := norm_neumannInverse_sub_partial_le hT M
  have hratio : ‖T‖ ^ M / (1 - ‖T‖) ≤ α ^ M / (1 - α) := by
    have hnum : ‖T‖ ^ M ≤ α ^ M := pow_le_pow_left₀ (norm_nonneg T) hnorm M
    have hden : 1 - α ≤ 1 - ‖T‖ := by linarith
    exact div_le_div₀ (pow_nonneg hα_nn M) hnum h1α hden
  calc ‖((neumannInverse T - ∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX) ψ‖
      ≤ ‖(neumannInverse T - ∑ m ∈ Finset.range M, T ^ m) * spatialProj X hX‖ * ‖ψ‖ :=
        ContinuousLinearMap.le_opNorm _ ψ
    _ ≤ (‖neumannInverse T - ∑ m ∈ Finset.range M, T ^ m‖ * ‖spatialProj X hX‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg ψ)
    _ ≤ ((α ^ M / (1 - α)) * 1) * ‖ψ‖ := by
        gcongr
        · exact htrunc.trans hratio
        · exact norm_spatialProj_le_one X hX
    _ = α ^ M / (1 - α) * ‖ψ‖ := by rw [mul_one]

/-- **Purely Finite `M`-Term Truncated Multi-Angle Fused Papoulis–Gerchberg Preconditioner:**
`K_multi^(M) = papoulisGerchbergTruncCLM X (⋂ j, Y j) M ∘ spectralFusionCLM Y`. -/
def multiAnglePapoulisGerchbergTruncCLM {ι : Type*} [Fintype ι] {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) (M : ℕ) :
    (ι → L2R 3) →L[ℂ] SupportedL2 X hX :=
  (papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M).comp
    (spectralFusionCLM Y hY)

theorem norm_multiAnglePapoulisGerchbergTruncCLM_le {ι : Type*} [Fintype ι] {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) (M : ℕ) :
    ‖multiAnglePapoulisGerchbergTruncCLM hX Y hY M‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  calc ‖multiAnglePapoulisGerchbergTruncCLM hX Y hY M‖
      ≤ ‖papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M‖ *
          ‖spectralFusionCLM Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - α)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul
          (norm_papoulisGerchbergTruncCLM_le X (jointMask Y) hX (measurableSet_jointMask Y hY)
            hnorm hα M)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (inv_nonneg.mpr h1α.le)
    _ = Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := mul_comm _ _

theorem norm_multiAnglePapoulisGerchbergCLM_sub_trunc_le {ι : Type*} [Fintype ι] {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) (M : ℕ) :
    ‖multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα) -
        multiAnglePapoulisGerchbergTruncCLM hX Y hY M‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ * α ^ M := by
  have hT := hnorm.trans_lt hα
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hnorm
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsub : multiAnglePapoulisGerchbergCLM hX Y hY hT -
      multiAnglePapoulisGerchbergTruncCLM hX Y hY M =
      (papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT -
        papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M).comp
        (spectralFusionCLM Y hY) := by
    ext1 ϕ; simp [multiAnglePapoulisGerchbergCLM, multiAnglePapoulisGerchbergTruncCLM]
  rw [hsub]
  calc ‖(papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT -
          papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M).comp
          (spectralFusionCLM Y hY)‖
      ≤ ‖papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT -
          papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M‖ *
        ‖spectralFusionCLM Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (α ^ M / (1 - α)) * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul
          (norm_papoulisGerchbergCLM_sub_trunc_le X (jointMask Y) hX (measurableSet_jointMask Y hY)
            hnorm hα M)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (by positivity)
    _ = Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ * α ^ M := by ring

end TruncatedPapoulisGerchberg

/-! ### Section 3: Logarithmic-depth optimal truncation schedule & `O(δ)` linear convergence -/

section OptimalSchedule

/-- Explicit logarithmic truncation depth `⌈log δ / log q⌉` achieving `q ^ (optimalTruncOrder q δ)
≤ δ` for any contraction factor `q ∈ (0, 1)` and noise level `δ ∈ (0, 1]`. -/
def optimalTruncOrder (q δ : ℝ) : ℕ :=
  Nat.ceil (Real.log δ / Real.log q)

theorem pow_optimalTruncOrder_le {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    q ^ optimalTruncOrder q δ ≤ δ := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hceil : Real.log δ / Real.log q ≤ (optimalTruncOrder q δ : ℝ) := Nat.le_ceil _
  have hmul : (optimalTruncOrder q δ : ℝ) * Real.log q ≤ Real.log δ := by
    have h1 := mul_le_mul_of_nonpos_right hceil hlogq.le
    rwa [div_mul_cancel₀ _ hlogq.ne] at h1
  have hexp : Real.exp (Real.log q * (optimalTruncOrder q δ : ℝ)) ≤ Real.exp (Real.log δ) := by
    rw [mul_comm]; exact Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hδ0, ← Real.rpow_def_of_pos hq0, Real.rpow_natCast] at hexp
  exact hexp

theorem pow_optimalTruncOrder_succ_le {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    q ^ (optimalTruncOrder q δ + 1) ≤ δ := by
  rw [pow_succ]
  calc q ^ optimalTruncOrder q δ * q
      ≤ δ * 1 := mul_le_mul (pow_optimalTruncOrder_le hq0 hq1 hδ0 hδ1) hq1.le hq0.le hδ0.le
    _ = δ := mul_one δ

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Uniform Doubly-Truncated Noisy-Data Three-Term Error Law (`(δ, M, N)`-Independent):**
For any Lippmann–Schwinger system `S`, exact left inverse `K`, geometric preconditioner family
`K_trunc : ℕ → F →L[𝕜] E` with `‖K‖, ‖K_trunc M‖ ≤ κ` and `‖K_trunc M - K‖ ≤ C_K · α^M`, and any
contrast `η` with `‖S.G‖ · ‖η‖ < (ρ / 4) · sharpDataRadius (κ · ‖S.M‖ · ‖S.u₀‖)` (`0 < ρ < 1`):
there exist **uniform nonnegative constants `C_noise, C_PG, C_IBS`** (independent of `δ, M, N, ϕ_δ`)
such that for EVERY `(δ, M, N)` satisfying the admission margin
`‖S.G‖ · (κ · δ + C_K · α^M · ‖S.forwardMap η‖) ≤ (ρ / 4) · sharpDataRadius (κ · ‖S.M‖ · ‖S.u₀‖)`
and EVERY noisy dataset `ϕ_δ` with `‖ϕ_δ - S.forwardMap η‖ ≤ δ` and `N ≥ 1`:
`‖invBornPartialSum S (K_trunc M) ϕ_δ N - η‖ ≤ C_noise · δ + C_PG · α^M + C_IBS · ρ^{N+1}`. -/
theorem exists_uniform_doublyTruncated_error_law (S : LippmannSchwingerSystem 𝕜 E U F)
    {κ α C_K ρ : ℝ} (hκ : 0 ≤ κ) (_hα0 : 0 ≤ α) (hCK : 0 ≤ C_K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (K : F →L[𝕜] E) (K_trunc : ℕ → F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x)
    (hK : ‖K‖ ≤ κ) (hKM : ∀ M, ‖K_trunc M‖ ≤ κ)
    (hKerr : ∀ M, ‖K_trunc M - K‖ ≤ C_K * α ^ M) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    ∃ (C_noise C_PG C_IBS : ℝ), 0 ≤ C_noise ∧ 0 ≤ C_PG ∧ 0 ≤ C_IBS ∧
      ∀ (δ : ℝ) (M N : ℕ) (ϕ_δ : F),
        0 ≤ δ → 1 ≤ N → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖S.G‖ * (κ * δ + C_K * α ^ M * ‖S.forwardMap η‖) ≤
          (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) →
        ‖invBornPartialSum S (K_trunc M) ϕ_δ N - η‖ ≤
          C_noise * δ + C_PG * α ^ M + C_IBS * ρ ^ (N + 1) := by
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrκ : 0 ≤ rκ := by positivity
  have hrad_pos : 0 < sharpDataRadius rκ := sharpDataRadius_pos hrκ
  by_cases hG0 : ‖S.G‖ = 0
  · have hGzero : S.G = 0 := by
      ext1 x; ext1 u
      have hle : ‖S.G x u‖ ≤ 0 := by
        calc ‖S.G x u‖ ≤ ‖S.G x‖ * ‖u‖ := (S.G x).le_opNorm u
          _ ≤ (‖S.G‖ * ‖x‖) * ‖u‖ := mul_le_mul_of_nonneg_right (S.G.le_opNorm x) (norm_nonneg u)
          _ = 0 := by rw [hG0, zero_mul, zero_mul]
      exact norm_le_zero_iff.mp hle
    refine ⟨κ, C_K * ‖S.forwardMap η‖, 0, hκ, by positivity, le_rfl,
      fun δ M N ϕ_δ hδ hN hnoise _ => ?_⟩
    have hη_eq : K (S.forwardMap η) = η := by
      have h1 : ‖S.G‖ * ‖η‖ < 1 := by rw [hG0, zero_mul]; norm_num
      have hfwd : S.forwardMap η = S.firstBorn η := by
        rw [S.forwardMap_eq_firstBorn_add_nonlinearPart h1, nonlinearPart, hGzero]
        simp
      rw [hfwd, hleft η]
    have hterm_zero : ∀ n : ℕ, 1 ≤ n → S.invBornTerm (K_trunc M) ϕ_δ n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hfield_zero : ∀ k : ℕ, 1 ≤ k → S.invBornField (K_trunc M) ϕ_δ k = 0 := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [S.invBornField_succ, hGzero]
        simp
      rw [S.invBornTerm_succ]
      have hsum0 : ∑ j ∈ Finset.range (m + 1),
          S.M (S.invBornTerm (K_trunc M) ϕ_δ j)
            (S.invBornField (K_trunc M) ϕ_δ (m + 1 - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < m + 1 := Finset.mem_range.mp hj
        rw [hfield_zero (m + 1 - j) (by omega), map_zero]
      rw [hsum0, map_zero, neg_zero]
    have hpart_eq : invBornPartialSum S (K_trunc M) ϕ_δ N = K_trunc M ϕ_δ := by
      unfold invBornPartialSum
      have hsplit := Finset.sum_range_add_sum_Ico (S.invBornTerm (K_trunc M) ϕ_δ) hN
      have htail0 : ∑ k ∈ Finset.Ico 1 N, S.invBornTerm (K_trunc M) ϕ_δ k = 0 :=
        Finset.sum_eq_zero fun k hk => hterm_zero k (Finset.mem_Ico.mp hk).1
      rw [Finset.sum_range_one, invBornTerm_zero, htail0, add_zero] at hsplit
      exact hsplit.symm
    rw [hpart_eq, zero_mul, add_zero]
    have hdiff : K_trunc M ϕ_δ - η =
        K_trunc M (ϕ_δ - S.forwardMap η) + (K_trunc M - K) (S.forwardMap η) := by
      rw [map_sub, sub_apply]
      calc K_trunc M ϕ_δ - η
          = K_trunc M ϕ_δ - K (S.forwardMap η) := by rw [hη_eq]
        _ = K_trunc M ϕ_δ - K_trunc M (S.forwardMap η) +
              (K_trunc M (S.forwardMap η) - K (S.forwardMap η)) := by abel
    calc ‖K_trunc M ϕ_δ - η‖
        = ‖K_trunc M (ϕ_δ - S.forwardMap η) + (K_trunc M - K) (S.forwardMap η)‖ :=
          congrArg norm hdiff
      _ ≤ ‖K_trunc M (ϕ_δ - S.forwardMap η)‖ + ‖(K_trunc M - K) (S.forwardMap η)‖ :=
          norm_add_le _ _
      _ ≤ κ * δ + (C_K * α ^ M) * ‖S.forwardMap η‖ := by
          have h1 : ‖K_trunc M (ϕ_δ - S.forwardMap η)‖ ≤ κ * δ :=
            ((K_trunc M).le_opNorm _).trans (mul_le_mul (hKM M) hnoise (norm_nonneg _) hκ)
          have h2 : ‖(K_trunc M - K) (S.forwardMap η)‖ ≤ (C_K * α ^ M) * ‖S.forwardMap η‖ :=
            ((K_trunc M - K).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hKerr M) (norm_nonneg _))
          linarith
      _ = κ * δ + C_K * ‖S.forwardMap η‖ * α ^ M := by ring
  · have hG_pos : 0 < ‖S.G‖ := lt_of_le_of_ne (norm_nonneg S.G) (Ne.symm hG0)
    set a_unif : ℝ := ((3 / 4 : ℝ) * sharpDataRadius rκ) / ‖S.G‖
    have ha_nn : 0 ≤ a_unif := by positivity
    have ha_sharp : ‖S.G‖ * a_unif < sharpDataRadius rκ := by
      dsimp only [a_unif]
      rw [mul_div_cancel₀ _ hG_pos.ne']
      linarith
    obtain ⟨W_unif, hW_nn, hGW_crit, hW_bound⟩ :=
      invBorn_uniform_majorant_of_le S hκ ha_nn ha_sharp
    have hη_half : ‖S.G‖ * ‖η‖ < sharpDataRadius rκ / 2 := by nlinarith
    have hη_crit : ‖S.G‖ * ‖η‖ < sharpContrastRadius rκ :=
      (by linarith : ‖S.G‖ * ‖η‖ < sharpDataRadius rκ).trans_le
        (sharpDataRadius_le_sharpContrastRadius hrκ)
    set R_unif := max W_unif ‖η‖
    have hR_nn : 0 ≤ R_unif := le_trans hW_nn (le_max_left _ _)
    have hgR_crit : ‖S.G‖ * R_unif < sharpContrastRadius rκ := by
      rw [mul_max_of_nonneg _ _ hG_pos.le]
      exact max_lt hGW_crit hη_crit
    have hgR1 : ‖S.G‖ * R_unif < 1 := hgR_crit.trans_le (sharpContrastRadius_le_one rκ)
    have h1mR_pos : 0 < 1 - ‖S.G‖ * R_unif := sub_pos.mpr hgR1
    set L_unif := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_unif * (2 - ‖S.G‖ * R_unif) /
      (1 - ‖S.G‖ * R_unif) ^ 2
    have hL_unif_lt : L_unif < 1 := by
      dsimp only [L_unif]
      rw [div_lt_one (sq_pos_of_pos h1mR_pos)]
      have hgt : Real.sqrt (rκ / (1 + rκ)) < 1 - ‖S.G‖ * R_unif := by
        rw [sharpContrastRadius] at hgR_crit; linarith
      have hsq : rκ / (1 + rκ) < (1 - ‖S.G‖ * R_unif) ^ 2 := by
        calc rκ / (1 + rκ) = Real.sqrt (rκ / (1 + rκ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < (1 - ‖S.G‖ * R_unif) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      have hmul : rκ < (1 - ‖S.G‖ * R_unif) ^ 2 * (1 + rκ) := (div_lt_iff₀ (by linarith)).mp hsq
      have hlhs : κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_unif * (2 - ‖S.G‖ * R_unif) =
          rκ * (‖S.G‖ * R_unif) * (2 - ‖S.G‖ * R_unif) := by dsimp only [rκ]; ring
      rw [hlhs]; nlinarith
    have h1mLu_pos : 0 < 1 - L_unif := sub_pos.mpr hL_unif_lt
    refine ⟨(1 - L_unif)⁻¹ * κ, (1 - L_unif)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * C_K, W_unif,
      by positivity, by positivity, hW_nn, fun δ M N ϕ_δ hδ _ hnoise hmargin => ?_⟩
    have hKϕ_lt : ‖S.G‖ * ‖K (S.forwardMap η)‖ < (ρ / 2) * sharpDataRadius rκ := by
      have h := norm_leftInv_forwardMap_lt_of_contrast_bound S K hleft hκ hK
        (by linarith : ρ / 4 ≤ 1 / 2) hη
      linarith
    have hKMϕ_diff : ‖K_trunc M ϕ_δ‖ ≤
        ‖K (S.forwardMap η)‖ + (κ * δ + C_K * α ^ M * ‖S.forwardMap η‖) := by
      have hsplit : K_trunc M ϕ_δ =
          K (S.forwardMap η) + K_trunc M (ϕ_δ - S.forwardMap η) +
            (K_trunc M - K) (S.forwardMap η) := by
        simp only [map_sub, sub_apply]; abel
      have h1 : ‖K_trunc M (ϕ_δ - S.forwardMap η)‖ ≤ κ * δ :=
        ((K_trunc M).le_opNorm _).trans (mul_le_mul (hKM M) hnoise (norm_nonneg _) hκ)
      have h2 : ‖(K_trunc M - K) (S.forwardMap η)‖ ≤ C_K * α ^ M * ‖S.forwardMap η‖ :=
        ((K_trunc M - K).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hKerr M) (norm_nonneg _))
      calc ‖K_trunc M ϕ_δ‖
          = ‖K (S.forwardMap η) + K_trunc M (ϕ_δ - S.forwardMap η) +
              (K_trunc M - K) (S.forwardMap η)‖ := congrArg norm hsplit
        _ ≤ ‖K (S.forwardMap η) + K_trunc M (ϕ_δ - S.forwardMap η)‖ +
              ‖(K_trunc M - K) (S.forwardMap η)‖ := norm_add_le _ _
        _ ≤ (‖K (S.forwardMap η)‖ + ‖K_trunc M (ϕ_δ - S.forwardMap η)‖) +
              ‖(K_trunc M - K) (S.forwardMap η)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖K (S.forwardMap η)‖ + (κ * δ + C_K * α ^ M * ‖S.forwardMap η‖) := by linarith
    have hKMϕ_34 : ‖S.G‖ * ‖K_trunc M ϕ_δ‖ < (3 / 4 : ℝ) * ρ * sharpDataRadius rκ := by
      have hmul := mul_le_mul_of_nonneg_left hKMϕ_diff hG_pos.le
      rw [mul_add] at hmul
      linarith
    have hKMϕ_rho : ‖S.G‖ * ‖K_trunc M ϕ_δ‖ < ρ * sharpDataRadius rκ := by nlinarith
    have hKMϕ_a : ‖K_trunc M ϕ_δ‖ ≤ a_unif := by
      dsimp only [a_unif]
      rw [le_div_iff₀' hG_pos]
      nlinarith
    have hKMϕ_scaled_a : ‖K_trunc M (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ)‖ ≤ a_unif := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hρ0)]
      dsimp only [a_unif]
      rw [le_div_iff₀' hG_pos]
      have h1 : ‖S.G‖ * (ρ⁻¹ * ‖K_trunc M ϕ_δ‖) = (‖S.G‖ * ‖K_trunc M ϕ_δ‖) / ρ := by ring
      rw [h1, div_le_iff₀ hρ0]
      linarith
    have hW_scaled := (hW_bound (K_trunc M) (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) (hKM M) hKMϕ_scaled_a).2.1
    have hW_sum := (hW_bound (K_trunc M) ϕ_δ (hKM M) hKMϕ_a).2.2
    obtain ⟨_, hdt⟩ := norm_doublyTruncated_noisy_sub_le S hκ hρ0 hρ1 K (K_trunc M) hleft
      hK (hKM M) hη_half hnoise hKMϕ_rho N
    set R := max ‖S.invBornSum (K_trunc M) ϕ_δ‖ ‖η‖
    set L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    have hR_le : R ≤ R_unif := max_le_max hW_sum le_rfl
    have hL_le_Lu : L ≤ L_unif := by
      have hqR_le : ‖S.G‖ * R ≤ ‖S.G‖ * R_unif := mul_le_mul_of_nonneg_left hR_le hG_pos.le
      have hqR1 : ‖S.G‖ * R < 1 := lt_of_le_of_lt hqR_le hgR1
      have hnum_le : ‖S.G‖ * R * (2 - ‖S.G‖ * R) ≤ ‖S.G‖ * R_unif * (2 - ‖S.G‖ * R_unif) := by
        have hfac : ‖S.G‖ * R_unif * (2 - ‖S.G‖ * R_unif) - ‖S.G‖ * R * (2 - ‖S.G‖ * R) =
            (‖S.G‖ * R_unif - ‖S.G‖ * R) * (2 - ‖S.G‖ * R_unif - ‖S.G‖ * R) := by ring
        have hnn : 0 ≤ (‖S.G‖ * R_unif - ‖S.G‖ * R) * (2 - ‖S.G‖ * R_unif - ‖S.G‖ * R) :=
          mul_nonneg (sub_nonneg.mpr hqR_le) (by linarith)
        linarith
      have hnum_nn : 0 ≤ ‖S.G‖ * R_unif * (2 - ‖S.G‖ * R_unif) :=
        mul_nonneg (mul_nonneg hG_pos.le hR_nn) (by linarith)
      have hden_le : (1 - ‖S.G‖ * R_unif) ^ 2 ≤ (1 - ‖S.G‖ * R) ^ 2 :=
        pow_le_pow_left₀ h1mR_pos.le (by linarith) 2
      have hL_eq : L = rκ * (‖S.G‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2) := by
        dsimp only [L, rκ]; ring
      have hLu_eq : L_unif = rκ * (‖S.G‖ * R_unif * (2 - ‖S.G‖ * R_unif) /
          (1 - ‖S.G‖ * R_unif) ^ 2) := by
        dsimp only [L_unif, rκ]; ring
      rw [hL_eq, hLu_eq]
      refine mul_le_mul_of_nonneg_left ?_ hrκ
      exact div_le_div₀ hnum_nn hnum_le (sq_pos_of_pos h1mR_pos) hden_le
    have hinv_le : (1 - L)⁻¹ ≤ (1 - L_unif)⁻¹ := inv_anti₀ h1mLu_pos (sub_le_sub_left hL_le_Lu 1)
    have hterm1 : (1 - L)⁻¹ * κ * δ ≤ (1 - L_unif)⁻¹ * κ * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hκ) hδ
    have hterm2 : (1 - L)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * ‖K_trunc M - K‖ ≤
        (1 - L_unif)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) * C_K * α ^ M := by
      have h1 : (1 - L)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) ≤
          (1 - L_unif)⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
      have h2 := mul_le_mul h1 (hKerr M) (norm_nonneg _) (by positivity)
      exact h2.trans (le_of_eq (by ring))
    have hterm3 : ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm (K_trunc M)
        (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ ≤ W_unif * ρ ^ (N + 1) := by
      rw [mul_comm W_unif]
      exact mul_le_mul_of_nonneg_left hW_scaled (pow_nonneg hρ0.le _)
    exact hdt.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)

/-- **Optimal Logarithmic-Depth Linear-Rate Doubly-Truncated Noisy-Data Recovery Theorem:**
Under the hypotheses of `exists_uniform_doublyTruncated_error_law` with `0 < α < 1`, there exist an
explicit noise tolerance `δ₀ ∈ (0, 1]` and an optimal constant `C_opt ≥ 0` such that for EVERY
noise level `δ ∈ (0, δ₀)` and EVERY noisy dataset `ϕ_δ` with `‖ϕ_δ - S.forwardMap η‖ ≤ δ`, running
the purely finite closed-form algorithm with **logarithmic iteration depths**
`M(δ) = optimalTruncOrder α δ = ⌈log δ / log α⌉` and
`N(δ) = max 1 (optimalTruncOrder ρ δ) = max 1 ⌈log δ / log ρ⌉`
achieves the **optimal linear-in-noise convergence rate**:
`‖invBornPartialSum S (K_trunc (M δ)) ϕ_δ (N δ) - η‖ ≤ C_opt * δ`! -/
theorem exists_optimal_linear_rate_doublyTruncated_schedule (S : LippmannSchwingerSystem 𝕜 E U F)
    {κ α C_K ρ : ℝ} (hκ : 0 ≤ κ) (hα0 : 0 < α) (hα1 : α < 1) (hCK : 0 ≤ C_K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (K : F →L[𝕜] E) (K_trunc : ℕ → F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x)
    (hK : ‖K‖ ≤ κ) (hKM : ∀ M, ‖K_trunc M‖ ≤ κ)
    (hKerr : ∀ M, ‖K_trunc M - K‖ ≤ C_K * α ^ M) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : F), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S (K_trunc (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  obtain ⟨C_noise, C_PG, C_IBS, hCn, hCp, hCi, hlaw⟩ :=
    exists_uniform_doublyTruncated_error_law S hκ hα0.le hCK hρ0 hρ1 K K_trunc hleft hK hKM
      hKerr hη
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrad_pos : 0 < sharpDataRadius rκ := sharpDataRadius_pos (by positivity)
  set A := ‖S.G‖ * (κ + C_K * ‖S.forwardMap η‖) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ₀ := min 1 (((ρ / 4) * sharpDataRadius rκ) / A)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos (by positivity) hA_pos)
  refine ⟨δ₀, C_noise + C_PG + C_IBS, hδ₀_pos, min_le_left _ _, by positivity,
    fun δ ϕ_δ hδ0 hδlt hnoise => ?_⟩
  have hδ1 : δ ≤ 1 := hδlt.le.trans (min_le_left _ _)
  have hαM : α ^ optimalTruncOrder α δ ≤ δ := pow_optimalTruncOrder_le hα0 hα1 hδ0 hδ1
  have hρN : ρ ^ (max 1 (optimalTruncOrder ρ δ) + 1) ≤ δ := by
    have hpow := pow_optimalTruncOrder_succ_le hρ0 hρ1 hδ0 hδ1
    exact (pow_le_pow_of_le_one hρ0.le hρ1.le
      (Nat.add_le_add_right (le_max_right 1 _) 1)).trans hpow
  have hmargin : ‖S.G‖ * (κ * δ + C_K * α ^ optimalTruncOrder α δ * ‖S.forwardMap η‖) ≤
      (ρ / 4) * sharpDataRadius rκ := by
    have h1 : κ * δ + C_K * α ^ optimalTruncOrder α δ * ‖S.forwardMap η‖ ≤
        (κ + C_K * ‖S.forwardMap η‖) * δ := by
      have : C_K * α ^ optimalTruncOrder α δ * ‖S.forwardMap η‖ ≤
          C_K * δ * ‖S.forwardMap η‖ := by gcongr
      linarith
    have h2 : ‖S.G‖ * ((κ + C_K * ‖S.forwardMap η‖) * δ) ≤ A * δ := by
      dsimp only [A]
      nlinarith [norm_nonneg S.G, hδ0]
    have h3 : δ ≤ ((ρ / 4) * sharpDataRadius rκ) / A := hδlt.le.trans (min_le_right _ _)
    have h4 : A * δ ≤ (ρ / 4) * sharpDataRadius rκ := by
      calc A * δ ≤ A * (((ρ / 4) * sharpDataRadius rκ) / A) :=
            mul_le_mul_of_nonneg_left h3 hA_pos.le
        _ = (ρ / 4) * sharpDataRadius rκ := mul_div_cancel₀ _ hA_pos.ne'
    calc ‖S.G‖ * (κ * δ + C_K * α ^ optimalTruncOrder α δ * ‖S.forwardMap η‖)
        ≤ ‖S.G‖ * ((κ + C_K * ‖S.forwardMap η‖) * δ) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg S.G)
      _ ≤ A * δ := h2
      _ ≤ (ρ / 4) * sharpDataRadius rκ := h4
  have hbd := hlaw δ (optimalTruncOrder α δ) (max 1 (optimalTruncOrder ρ δ)) ϕ_δ
    hδ0.le (le_max_left 1 _) hnoise hmargin
  calc ‖invBornPartialSum S (K_trunc (optimalTruncOrder α δ)) ϕ_δ
          (max 1 (optimalTruncOrder ρ δ)) - η‖
      ≤ C_noise * δ + C_PG * α ^ optimalTruncOrder α δ +
          C_IBS * ρ ^ (max 1 (optimalTruncOrder ρ δ) + 1) := hbd
    _ ≤ C_noise * δ + C_PG * δ + C_IBS * δ := by gcongr
    _ = (C_noise + C_PG + C_IBS) * δ := by ring

end OptimalSchedule

/-! ### Section 4: Concrete 3D outgoing Helmholtz doubly-truncated noisy super-resolution -/

section ConcreteHelmholtz3DNoisy

/-- **Concrete Single-View 3D Outgoing Helmholtz Doubly-Truncated Noisy Optimal-Rate Recovery:**
Given any bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), any frequency mask `Y`
satisfying `‖P_X P_Y‖ ≤ α` (`0 < α < 1`), and any contrast `η ∈ SupportedL2 X hX` below the
explicit physical threshold
`k² √(R / (2π)) ‖η‖₂ < (ρ / 4) · sharpDataRadius ((1 - α)⁻¹)` (`0 < ρ < 1`),
the purely finite closed-form algorithm using `M(δ) = ⌈log δ / log α⌉` Papoulis–Gerchberg
iterations inside `N(δ) = max 1 ⌈log δ / log ρ⌉` Inverse Born terms achieves **optimal `O(δ)`
linear-in-noise convergence** on ALL noisy 3D Helmholtz datasets `‖ϕ_δ - S.forwardMap η‖ ≤ δ`! -/
theorem helmholtz3D_doublyTruncated_noisy_optimal_rate (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius ((1 - α)⁻¹)) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S (papoulisGerchbergTruncCLM X Y hX hY (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  dsimp only
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have hT := hnorm.trans_lt hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set K := papoulisGerchbergCLM X Y hX hY hT
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x := fun x => by
    change papoulisGerchbergCLM X Y hX hY hT
      (helmholtzMaskedMeasBilin k θ hX hY x (incidentPlaneWave k θ X)) = x
    rw [helmholtzMaskedMeasBilin_incidentPlaneWave]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT x
  have hK : ‖K‖ ≤ (1 - α)⁻¹ := norm_papoulisGerchbergCLM_le X Y hX hY hnorm hα1
  have hKM : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹ :=
    norm_papoulisGerchbergTruncCLM_le X Y hX hY hnorm hα1
  have hKerr : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M - K‖ ≤ (1 - α)⁻¹ * α ^ M := fun M => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
    rw [sub_apply, norm_sub_rev, ← sub_apply]
    have hsub : ‖K - papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹ * α ^ M :=
      (norm_papoulisGerchbergCLM_sub_trunc_le X Y hX hY hnorm hα1 M).trans (le_of_eq (by ring))
    exact ((K - papoulisGerchbergTruncCLM X Y hX hY M).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hsub (norm_nonneg ψ))
  have hG_le : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hr_le : (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ = (1 - α)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ (1 - α)⁻¹ * 1 := mul_le_mul_of_nonneg_left hMu (inv_nonneg.mpr h1α.le)
      _ = (1 - α)⁻¹ := mul_one _
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius ((1 - α)⁻¹) := hη
      _ ≤ (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  exact exists_optimal_linear_rate_doublyTruncated_schedule S (inv_nonneg.mpr h1α.le) hα0 hα1
    (inv_nonneg.mpr h1α.le) hρ0 hρ1 K (papoulisGerchbergTruncCLM X Y hX hY) hleft hK hKM hKerr
    hη_sys

/-- **Concrete Multi-Angle / Multi-Frequency 3D Outgoing Helmholtz Doubly-Truncated Noisy
Optimal-Rate Recovery:**
Instantiates the optimal `O(δ)` linear-in-noise logarithmic-depth doubly-truncated recovery theorem
directly onto `multiAngleHelmholtz3DSystem` with `multiAnglePapoulisGerchbergTruncCLM`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹)) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  dsimp only
  set S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  have hT := hnorm.trans_lt hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹
  have hκ : 0 ≤ κ := by positivity
  set K := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLM_leftInverse k θ hX Y hY hR hXsub hT
  have hK : ‖K‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1
  have hKM : ∀ M, ‖multiAnglePapoulisGerchbergTruncCLM hX Y hY M‖ ≤ κ :=
    norm_multiAnglePapoulisGerchbergTruncCLM_le hX Y hY hnorm hα1
  have hKerr : ∀ M, ‖multiAnglePapoulisGerchbergTruncCLM hX Y hY M - K‖ ≤ κ * α ^ M := fun M => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
    rw [sub_apply, norm_sub_rev, ← sub_apply]
    exact ((K - multiAnglePapoulisGerchbergTruncCLM hX Y hY M).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right
        (norm_multiAnglePapoulisGerchbergCLM_sub_trunc_le hX Y hY hnorm hα1 M) (norm_nonneg ψ))
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_multiAngleVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k θ hX Y hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k θ X
  have hr_le : κ * ‖S.M‖ * ‖S.u₀‖ ≤ κ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc κ * ‖S.M‖ * ‖S.u₀‖ = κ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hMu hκ
      _ = κ := mul_one _
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius κ := hη
      _ ≤ (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  exact exists_optimal_linear_rate_doublyTruncated_schedule S hκ hα0 hα1 hκ hρ0 hρ1 K
    (multiAnglePapoulisGerchbergTruncCLM hX Y hY) hleft hK hKM hKerr hη_sys

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **Zero-Abstract-Hypothesis Pillar #6B Cohen FUP + Multi-Angle 3D Helmholtz Doubly-Truncated
Noisy Optimal-Rate Theorem:**
Composes Pillar #6B Cohen FUP on the joint mask `⋂ j, Y j` directly into the logarithmic-depth
doubly-truncated noisy-data optimal `O(δ)` recovery algorithm. -/
theorem multiAngle_helmholtz3D_fup_doublyTruncated_noisy (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ {ι : Type*} [Fintype ι] (h : ℝ) (X : Set R3) (Y : ι → Set R3)
        (hX : MeasurableSet X) (hY : ∀ j, MeasurableSet (Y j)),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        0 < C * h ^ β ∧ C * h ^ β < 1 ∧
        ∀ (k : ι → ℝ) (θ : ι → R3) {ρ : ℝ}, 0 < ρ → ρ < 1 →
          ∀ (η : SupportedL2 X hX),
            maxWavenumber k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖η‖ <
              (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - C * h ^ β)⁻¹) →
            let S := multiAngleHelmholtz3DSystem k θ hX Y hY (Real.sqrt_pos.mpr (by norm_num))
              (cube_subset_closedBall_sqrt3 hXcube)
            ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
              ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
                ‖invBornPartialSum S
                    (multiAnglePapoulisGerchbergTruncCLM hX Y hY
                      (optimalTruncOrder (C * h ^ β) δ))
                    ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun {ι} _ h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh hXcube hXpor hYcube hYpor
  have hCh_pos : 0 < C * h ^ β := mul_pos hC (Real.rpow_pos_of_pos hh.1 β)
  refine ⟨hCh_pos, hCh_lt, fun k θ {ρ} hρ0 hρ1 η hη => ?_⟩
  exact multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX Y hY
    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
    hnorm hCh_pos hCh_lt hρ0 hρ1 hη

end ConcreteHelmholtz3DNoisy

end MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
