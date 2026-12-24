/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HormanderDbar
public import MathlibExt.Analysis.Complex.HormanderPaleyWiener
public import MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Higher-dimensional analytic Beurling–Malliavin theorem (`A-BM`) and line-porous damping

This module proves Theorem 1.4 (`A-BM`) and Proposition 1.7 (damping functions for line-porous
sets) of A. Cohen, *Fractal uncertainty in higher dimensions*, Ann. of Math. 202(1) (2025),
265–307 (Cohen §5), combining:
- `FractalUncertaintyPSHBM.exists_psh_bm` (`PSH-BM`),
- `HormanderDbar.exists_holomorphic_sub_l2_bound` (Hörmander `L²` `∂̄` on `ℂᵈ`),
- `HormanderPaleyWiener` (`C²` PSH Levi positivity, normal-family compactness, `csincProd`,
  and Paley–Wiener inversion),
- `FractalUncertaintyWeight.exists_bmWeight_of_porousOnLines_pos`.

Main results:
1. `isBMWeight_const_mul`: positive rescaling of Kohn–Nirenberg Beurling–Malliavin weights.
2. `exists_entire_bm_of_psh`: Hörmander `L²` `∂̄` construction of an entire function `F : ℂᵈ → ℂ`
   with `F 0 = 1` and explicit exponential/polynomial growth controlled by a `PSH-BM` potential `u`.
3. `exists_analytic_bm_of_radius`: higher-dimensional analytic Beurling–Malliavin theorem (`A-BM`,
   Cohen Theorem 1.4) producing a compactly supported continuous function `ψ : ℝᵈ → ℂ` with
   `tsupport ψ ⊆ closedBall 0 r`, `𝓕 ψ 0 = 1`, `‖𝓕 ψ x‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹`, and
   `‖𝓕 ψ x‖ ≤ K * exp (λ * ω x)` with constants depending only on `d, C_reg, C_gr, r`.
4. `exists_damping_of_porousOnLines` (Cohen Proposition 1.7): for every `d ≥ 1`, `ν > 0`, `μ > 1`,
   `r > 0`, and every `ν`-line-porous `Y ⊆ [-3 h⁻¹, 3 h⁻¹]^d`, constructs `ψ` supported in
   `closedBall 0 r` with `𝓕 ψ 0 = 1`, `‖𝓕 ψ x‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹` on `ℝᵈ`, and
   `‖𝓕 ψ x‖ ≤ K * exp (-c * ‖x‖ / (log (2 + ‖x‖))^α)` on `Y`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyABM

open MeasureTheory Metric Real Set Topology Filter FourierTransform
open MathlibExt.Analysis.Complex.HormanderBochner
open MathlibExt.Analysis.Complex.HormanderMollifier
open MathlibExt.Analysis.Complex.HormanderDbar
open MathlibExt.Analysis.Complex.HormanderPaleyWiener
open MathlibExt.Analysis.Complex.Plurisubharmonic
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.FractalUncertaintyWeight
open MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM
open scoped ComplexConjugate ENNReal Pointwise

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Positive scaling of `IsBMWeight` -/

lemma weightRadialAvg_const_mul {c : ℝ} (hc : 0 ≤ c) (ω : ℝᵈ → ℝ) (x : ℝᵈ) :
    weightRadialAvg (fun y ↦ c * ω y) x = c * weightRadialAvg ω x := by
  unfold weightRadialAvg
  have hrew : (fun s : ℝ ↦ |c * ω (s • x)|) = fun s ↦ c * |ω (s • x)| := by
    ext s; rw [abs_mul, abs_of_nonneg hc]
  rw [hrew, intervalIntegral.integral_const_mul]

lemma weightRadialSup_const_mul {c : ℝ} (hc : 0 ≤ c) (ω : ℝᵈ → ℝ) (r : ℝ) :
    weightRadialSup (fun y ↦ c * ω y) r = c * weightRadialSup ω r := by
  unfold weightRadialSup
  have himg : (weightRadialAvg (fun y ↦ c * ω y)) '' sphere (0 : ℝᵈ) r =
      c • ((weightRadialAvg ω) '' sphere (0 : ℝᵈ) r) := by
    ext t
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨weightRadialAvg ω x, ⟨x, hx, rfl⟩, (weightRadialAvg_const_mul hc ω x).symm⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, weightRadialAvg_const_mul hc ω x⟩
  rw [himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Positive scalar multiples preserve `IsBMWeight`, scaling both `C_reg` and `C_gr` linearly. -/
theorem isBMWeight_const_mul {c C_reg C_gr : ℝ} (hc : 0 < c) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) :
    IsBMWeight (c * C_reg) (c * C_gr) (fun x ↦ c * ω x) where
  nonpos x := mul_nonpos_of_nonneg_of_nonpos hc.le (hω.nonpos x)
  smooth := contDiff_const.mul hω.smooth
  zero_on_ball x hx := by rw [hω.zero_on_ball x hx, mul_zero]
  deriv_bound a ha x := by
    have hsmul : (fun y : ℝᵈ ↦ c * ω y) = c • ω := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply (hω.smooth.of_le (by simp)).contDiffAt, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hω.deriv_bound a ha x) hc.le
  radialSup_integrable := by
    have heq : (fun r : ℝ ↦ weightRadialSup (fun y ↦ c * ω y) r / (1 + r ^ 2)) =
        fun r ↦ c * (weightRadialSup ω r / (1 + r ^ 2)) := by
      ext r; rw [weightRadialSup_const_mul hc.le, mul_div_assoc]
    rw [heq]
    exact hω.radialSup_integrable.const_mul c
  growth_bound := by
    have heq : (fun r : ℝ ↦ weightRadialSup (fun y ↦ c * ω y) r / (1 + r ^ 2)) =
        fun r ↦ c * (weightRadialSup ω r / (1 + r ^ 2)) := by
      ext r; rw [weightRadialSup_const_mul hc.le, mul_div_assoc]
    rw [heq, MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hω.growth_bound hc.le

/-! ### 2. Hörmander `L²` `∂̄` construction of an entire `A-BM` function with `F 0 = 1` -/

/-- Dyadic shell integral lower bound on `ℂᵈ`: for `d ≥ 1`, `r₀ > 0`, `ε > 0`, and `L : ℕ` with
`2^L * ε ≤ r₀`, the integral of `(‖z‖² + ε²)^{-d}` over `closedBall 0 r₀` is at least
`L * c_d`, where `c_d = 2^{-d} * (1 - 2^{-2d}) * volume.real (closedBall 0 1) > 0`. -/
private lemma dyadic_shell_integral_ge (hd : 1 ≤ d) {r₀ ε : ℝ} (hε : 0 < ε) (L : ℕ)
    (hL : (2 : ℝ) ^ L * ε ≤ r₀) :
    (L : ℝ) * ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) *
        volume.real (closedBall (0 : ℂᵈ) 1) ≤
      ∫ z in closedBall (0 : ℂᵈ) r₀, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ := by
  let V₁ : ℝ := volume.real (closedBall (0 : ℂᵈ) 1)
  have hvol_scale : ∀ s : ℝ, 0 ≤ s →
      volume (closedBall (0 : ℂᵈ) s) =
        ENNReal.ofReal (s ^ (2 * d)) * volume (closedBall (0 : ℂᵈ) 1) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have h2d : 2 * d ≠ 0 := by omega
      rw [zero_pow h2d, ENNReal.ofReal_zero, zero_mul, closedBall_zero]
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact measure_singleton (0 : ℂᵈ)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hsmul : closedBall (0 : ℂᵈ) s = s • closedBall (0 : ℂᵈ) 1 := by
        ext z
        simp only [mem_closedBall_zero_iff, Set.mem_smul_set]
        constructor
        · intro hz
          refine ⟨s⁻¹ • z, ?_, smul_inv_smul₀ hs_pos.ne' z⟩
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, inv_mul_le_iff₀ hs_pos,
            mul_one]
          exact hz
        · rintro ⟨w, hw, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          nlinarith
      rw [hsmul, Measure.addHaar_smul_of_nonneg volume hs, finrank_real_complex_euclideanSpace]
  have hvol_real_scale : ∀ s : ℝ, 0 ≤ s →
      volume.real (closedBall (0 : ℂᵈ) s) = s ^ (2 * d) * V₁ := by
    intro s hs
    dsimp only [V₁]
    rw [Measure.real, Measure.real, hvol_scale s hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  -- Define disjoint dyadic shells `S m = closedBall 0 (2^(m+1) ε) \ closedBall 0 (2^m ε)`
  let S : ℕ → Set ℂᵈ := fun m ↦
    closedBall (0 : ℂᵈ) ((2 : ℝ) ^ (m + 1) * ε) \ closedBall (0 : ℂᵈ) ((2 : ℝ) ^ m * ε)
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun m ↦
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hS_sub : ∀ m ∈ Finset.range L, S m ⊆ closedBall (0 : ℂᵈ) r₀ := by
    intro m hm z hz
    have hm_lt : m < L := Finset.mem_range.mp hm
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hz1 : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) * ε := mem_closedBall_zero_iff.mp hz.1
    rw [mem_closedBall_zero_iff]
    calc ‖z‖ ≤ (2 : ℝ) ^ (m + 1) * ε := hz1
      _ ≤ (2 : ℝ) ^ L * ε := mul_le_mul_of_nonneg_right hpow hε.le
      _ ≤ r₀ := hL
  have hS_disj : Set.PairwiseDisjoint (Finset.range L : Set ℕ) S := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    have hlt : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
    rcases hlt with h12 | h21
    · have h1 : ‖z‖ ≤ (2 : ℝ) ^ (m₁ + 1) * ε := mem_closedBall_zero_iff.mp hz1.1
      have h2 : (2 : ℝ) ^ m₂ * ε < ‖z‖ := by
        simpa [mem_closedBall_zero_iff] using hz2.2
      have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    · have h1 : ‖z‖ ≤ (2 : ℝ) ^ (m₂ + 1) * ε := mem_closedBall_zero_iff.mp hz2.1
      have h2 : (2 : ℝ) ^ m₁ * ε < ‖z‖ := by
        simpa [mem_closedBall_zero_iff] using hz1.2
      have hpow : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
  have hcont : Continuous (fun z : ℂᵈ ↦ ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹) :=
    Continuous.inv₀ (((continuous_norm.pow 2).add continuous_const).pow d)
      fun z ↦ pow_ne_zero d (by positivity)
  have hint_ball : IntegrableOn (fun z : ℂᵈ ↦ ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹)
      (closedBall (0 : ℂᵈ) r₀) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)
  have hshell_ge : ∀ m : ℕ,
      ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁ ≤
        ∫ z in S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ := by
    intro m
    let R := (2 : ℝ) ^ (m + 1) * ε
    have hR_pos : 0 < R := by positivity
    have hlow : ∀ z ∈ S m, ((2 * R ^ 2) ^ d)⁻¹ ≤ ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ := by
      intro z hz
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
      have hεR : ε ≤ R := by
        dsimp only [R]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum : ‖z‖ ^ 2 + ε ^ 2 ≤ 2 * R ^ 2 := by
        have h1 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
        have h2 : ε ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hε.le hεR 2
        linarith
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsum d)
    have hvol_S : volume.real (S m) = (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * R ^ (2 * d) * V₁ := by
      have hsub : closedBall (0 : ℂᵈ) ((2 : ℝ) ^ m * ε) ⊆ closedBall (0 : ℂᵈ) R :=
        closedBall_subset_closedBall (by
          dsimp only [R]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])
      rw [Measure.real, measure_sdiff hsub isClosed_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub)
        measure_closedBall_lt_top.ne]
      change volume.real (closedBall (0 : ℂᵈ) R) -
          volume.real (closedBall (0 : ℂᵈ) ((2 : ℝ) ^ m * ε)) = _
      rw [hvol_real_scale R hR_pos.le, hvol_real_scale ((2 : ℝ) ^ m * ε) (by positivity)]
      have hpow : ((2 : ℝ) ^ m * ε) ^ (2 * d) = ((2 : ℝ) ^ (2 * d))⁻¹ * R ^ (2 * d) := by
        dsimp only [R]
        rw [pow_succ, mul_pow, mul_pow, mul_pow]
        have hne : (2 : ℝ) ^ (2 * d) ≠ 0 := by positivity
        field_simp [hne]
      rw [hpow]; ring
    have hint_S : IntegrableOn (fun z : ℂᵈ ↦ ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹) (S m) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set sdiff_subset
    have hint_const : IntegrableOn (fun _ : ℂᵈ ↦ ((2 * R ^ 2) ^ d)⁻¹) (S m) volume :=
      integrableOn_const
        (hs := ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne)
    have hmono : (∫ _z in S m, ((2 * R ^ 2) ^ d)⁻¹) ≤
        ∫ z in S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ :=
      MeasureTheory.setIntegral_mono_on hint_const hint_S (hS_meas m) hlow
    rw [setIntegral_const, smul_eq_mul, hvol_S] at hmono
    refine le_trans ?_ hmono
    have hcancel : (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * R ^ (2 * d) * V₁ * ((2 * R ^ 2) ^ d)⁻¹ =
        ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁ := by
      have hpow2 : (2 * R ^ 2) ^ d = (2 : ℝ) ^ d * R ^ (2 * d) := by
        rw [mul_pow, ← pow_mul]
      rw [hpow2]
      have hRne : R ^ (2 * d) ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [hRne, h2ne]
    rw [hcancel]
  have hunion_sub : (⋃ m ∈ Finset.range L, S m) ⊆ closedBall (0 : ℂᵈ) r₀ :=
    Set.iUnion₂_subset hS_sub
  have hsum_eq : (∫ z in ⋃ m ∈ Finset.range L, S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹) =
      ∑ m ∈ Finset.range L, ∫ z in S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ :=
    MeasureTheory.integral_biUnion_finset (Finset.range L) (fun m _ ↦ hS_meas m) hS_disj
      fun m hm ↦ hint_ball.mono_set (hS_sub m hm)
  have hmono_u : (∫ z in ⋃ m ∈ Finset.range L, S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹) ≤
      ∫ z in closedBall (0 : ℂᵈ) r₀, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ :=
    MeasureTheory.setIntegral_mono_set hint_ball
      (Eventually.of_forall fun _ ↦ by positivity)
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hunion_sub, measure_empty]))
  have hsum_ge : (L : ℝ) * (((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁) ≤
      ∑ m ∈ Finset.range L, ∫ z in S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ := by
    calc (L : ℝ) * (((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁)
        = ∑ _m ∈ Finset.range L, ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁ := by
          simp
      _ ≤ ∑ m ∈ Finset.range L, ∫ z in S m, ((‖z‖ ^ 2 + ε ^ 2) ^ d)⁻¹ :=
          Finset.sum_le_sum fun m _ ↦ hshell_ge m
  rw [← hsum_eq] at hsum_ge
  have hassoc : (L : ℝ) * ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁ =
      (L : ℝ) * (((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁) := by ring
  linarith

/-- If a locally uniformly convergent subsequence `Fseq (ψ k) → F` satisfies uniform weighted `L²`
bounds against `χ = radBumpRaw` with singular weight
`exp (-2 u₁ z - d log(‖z‖² + ε_n²) - 2 log(‖z‖² + 1))` where `ε n = (n + 2)⁻¹`, then the
dyadic-shell singularity forces `F 0 = 1`. -/
private lemma entire_bm_limit_zero_eq_one (hd : 1 ≤ d) {M₀ : ℝ} {u₁ : ℂᵈ → ℝ}
    (hu₁_cont : Continuous u₁) {Fseq : ℕ → ℂᵈ → ℂ} {ψ : ℕ → ℕ} {F : ℂᵈ → ℂ}
    (hψ_mono : StrictMono ψ) (hF_cont : Continuous F)
    (hF_unif : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun k z ↦ Fseq (ψ k) z) F atTop (closedBall (0 : ℂᵈ) R))
    (hF_int : ∀ n : ℕ, Integrable (fun z : ℂᵈ ↦
      ‖Fseq n z - (radBumpRaw z : ℂ)‖ ^ 2 *
        Real.exp (-(2 * u₁ z + (d : ℝ) * Real.log (‖z‖ ^ 2 + (((n : ℝ) + 2)⁻¹) ^ 2) +
          2 * Real.log (‖z‖ ^ 2 + 1)))) volume)
    (hF_bd : ∀ n : ℕ, (∫ z : ℂᵈ,
      ‖Fseq n z - (radBumpRaw z : ℂ)‖ ^ 2 *
        Real.exp (-(2 * u₁ z + (d : ℝ) * Real.log (‖z‖ ^ 2 + (((n : ℝ) + 2)⁻¹) ^ 2) +
          2 * Real.log (‖z‖ ^ 2 + 1)))) ≤ M₀) :
    F 0 = 1 := by
  let V₁ : ℝ := volume.real (closedBall (0 : ℂᵈ) 1)
  have hV₁_pos : 0 < V₁ := by
    dsimp only [V₁]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  by_contra hne
  let δ : ℝ := ‖F 0 - 1‖ / 2
  have hδ_pos : 0 < δ := half_pos (norm_sub_pos_iff.mpr hne)
  have hF_cont0 : ContinuousAt F 0 := hF_cont.continuousAt
  rw [Metric.continuousAt_iff] at hF_cont0
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hF_cont0 (δ / 2) (half_pos hδ_pos)
  let r₀ : ℝ := min (1 / 2) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hr₁_pos)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos)
  have hunif_r0 := Metric.tendstoUniformlyOn_iff.mp (hF_unif r₀ hr₀_pos.le) (δ / 2)
    (half_pos hδ_pos)
  rw [Filter.eventually_atTop] at hunif_r0
  obtain ⟨N₀, hN₀⟩ := hunif_r0
  obtain ⟨Umax, hUmax⟩ := (isCompact_closedBall (0 : ℂᵈ) r₀).exists_bound_of_continuousOn
    hu₁_cont.continuousOn
  let U : ℝ := max 0 Umax
  have hU_ge : ∀ z ∈ closedBall (0 : ℂᵈ) r₀, u₁ z ≤ U := fun z hz ↦
    (le_abs_self _).trans
      ((by simpa [Real.norm_eq_abs] using hUmax z hz : |u₁ z| ≤ Umax).trans (le_max_right _ _))
  let c_d : ℝ := ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁
  have hcd_pos : 0 < c_d := by
    have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * d) := by
      have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (2 * d) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h1; linarith
    have hsub_pos : 0 < 1 - ((2 : ℝ) ^ (2 * d))⁻¹ := by
      have hinv : ((2 : ℝ) ^ (2 * d))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2d_gt
      linarith
    dsimp only [c_d]; positivity
  let coeff : ℝ := δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹ * c_d
  have hcoeff_pos : 0 < coeff := by dsimp [coeff]; positivity
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (M₀ / coeff)
  have hLM : M₀ < (L : ℝ) * coeff := (div_lt_iff₀ hcoeff_pos).mp hL_gt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 : ℝ) ^ L / r₀)
  let k : ℕ := max N₀ N₁
  have hk_N₀ : N₀ ≤ k := le_max_left _ _
  have hk_N₁ : N₁ ≤ k := le_max_right _ _
  have hψk_ge : k ≤ ψ k := hψ_mono.id_le k
  have h2Lε : (2 : ℝ) ^ L * ε (ψ k) ≤ r₀ := by
    dsimp only [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ L / r₀ < (N₁ : ℝ) := hN₁
    have h2 : (N₁ : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast (hk_N₁.trans hψk_ge)
    have h3 : (2 : ℝ) ^ L / r₀ < (ψ k : ℝ) + 2 := by linarith
    have h4 := (div_lt_iff₀ hr₀_pos).mp h3
    linarith
  let φk : ℂᵈ → ℝ := fun z ↦
    2 * u₁ z + (d : ℝ) * Real.log (‖z‖ ^ 2 + (ε (ψ k)) ^ 2) + 2 * Real.log (‖z‖ ^ 2 + 1)
  have hpt_low : ∀ z ∈ closedBall (0 : ℂᵈ) r₀,
      δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ ≤
        ‖Fseq (ψ k) z - (radBumpRaw z : ℂ)‖ ^ 2 * Real.exp (-φk z) := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz
    have hχ1 : (radBumpRaw z : ℂ) = 1 := by
      simp [radBumpRaw_eq_one_of_norm_le (hz_norm.trans hr₀_le_half)]
    have hdiff_ge : δ ≤ ‖Fseq (ψ k) z - (radBumpRaw z : ℂ)‖ := by
      rw [hχ1]
      have h1 : ‖F z - F 0‖ < δ / 2 := by
        have := hr₁ (by rw [dist_zero_right]; exact hz_norm.trans_lt hr₀_lt_r₁)
        rwa [dist_eq_norm] at this
      have h2 : ‖F z - Fseq (ψ k) z‖ < δ / 2 := by
        have := hN₀ k hk_N₀ z hz
        rwa [dist_eq_norm] at this
      have htri : ‖F 0 - 1‖ ≤ ‖F 0 - F z‖ + ‖F z - Fseq (ψ k) z‖ + ‖Fseq (ψ k) z - 1‖ := by
        calc ‖F 0 - 1‖
            = ‖(F 0 - F z) + (F z - Fseq (ψ k) z) + (Fseq (ψ k) z - 1)‖ := by congr 1; ring
          _ ≤ ‖(F 0 - F z) + (F z - Fseq (ψ k) z)‖ + ‖Fseq (ψ k) z - 1‖ := norm_add_le _ _
          _ ≤ ‖F 0 - F z‖ + ‖F z - Fseq (ψ k) z‖ + ‖Fseq (ψ k) z - 1‖ := by
              linarith [norm_add_le (F 0 - F z) (F z - Fseq (ψ k) z)]
      rw [norm_sub_rev (F 0) (F z)] at htri
      dsimp only [δ] at h1 h2 ⊢
      linarith
    have hsq_ge : δ ^ 2 ≤ ‖Fseq (ψ k) z - (radBumpRaw z : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ hδ_pos.le hdiff_ge 2
    have hexp_ge : Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ ≤
        Real.exp (-φk z) := by
      have hφ_eq : Real.exp (-φk z) =
          Real.exp (-2 * u₁ z) * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ * ((‖z‖ ^ 2 + 1) ^ 2)⁻¹ := by
        dsimp only [φk]
        have hneg : -(2 * u₁ z + (d : ℝ) * Real.log (‖z‖ ^ 2 + (ε (ψ k)) ^ 2) +
            2 * Real.log (‖z‖ ^ 2 + 1)) =
            (-2 * u₁ z) + (-((d : ℝ) * Real.log (‖z‖ ^ 2 + (ε (ψ k)) ^ 2))) +
              (-(2 * Real.log (‖z‖ ^ 2 + 1))) := by ring
        rw [hneg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          ← Real.log_pow, Real.exp_log (by positivity)]
        have h2c : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2c, ← Real.log_pow, Real.exp_log (by positivity)]
      rw [hφ_eq]
      have h1 : Real.exp (-2 * U) ≤ Real.exp (-2 * u₁ z) :=
        Real.exp_le_exp.mpr (by linarith [hU_ge z hz])
      have h2 : (4 : ℝ)⁻¹ ≤ ((‖z‖ ^ 2 + 1) ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have hz1 : ‖z‖ ≤ 1 := by linarith
        have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        nlinarith
      calc Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹
          = Real.exp (-2 * U) * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ * (4 : ℝ)⁻¹ := by ring
        _ ≤ Real.exp (-2 * u₁ z) * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ * ((‖z‖ ^ 2 + 1) ^ 2)⁻¹ := by
            gcongr
    have hnn1 : 0 ≤ Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ := by
      positivity
    calc δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹
        = δ ^ 2 * (Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹) := by ring
      _ ≤ ‖Fseq (ψ k) z - (radBumpRaw z : ℂ)‖ ^ 2 * Real.exp (-φk z) :=
          mul_le_mul hsq_ge hexp_ge hnn1 (sq_nonneg _)
  have hcont_inv : Continuous (fun z : ℂᵈ ↦ ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹) :=
    Continuous.inv₀ (((continuous_norm.pow 2).add continuous_const).pow d)
      fun z ↦ pow_ne_zero d (by positivity)
  have hint_low : IntegrableOn (fun z : ℂᵈ ↦
      δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹ * ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹)
      (closedBall (0 : ℂᵈ) r₀) volume :=
    (hcont_inv.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).const_mul _
  have hmono := MeasureTheory.setIntegral_mono_on hint_low (hF_int (ψ k)).integrableOn
    isClosed_closedBall.measurableSet hpt_low
  rw [MeasureTheory.integral_const_mul] at hmono
  have hshell := dyadic_shell_integral_ge hd (hε_pos (ψ k)) L h2Lε
  have hset_le : (∫ z in closedBall (0 : ℂᵈ) r₀,
        ‖Fseq (ψ k) z - (radBumpRaw z : ℂ)‖ ^ 2 * Real.exp (-φk z)) ≤ M₀ :=
    (MeasureTheory.setIntegral_le_integral (hF_int (ψ k))
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans
      (hF_bd (ψ k))
  have hprod_ge : (L : ℝ) * coeff ≤
      δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹ *
        ∫ z in closedBall (0 : ℂᵈ) r₀, ((‖z‖ ^ 2 + (ε (ψ k)) ^ 2) ^ d)⁻¹ := by
    have hrew : (L : ℝ) * coeff =
        (δ ^ 2 * Real.exp (-2 * U) * (4 : ℝ)⁻¹) *
          ((L : ℝ) * ((2 : ℝ) ^ d)⁻¹ * (1 - ((2 : ℝ) ^ (2 * d))⁻¹) * V₁) := by
      dsimp only [coeff, c_d]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hshell (by positivity)
  linarith

/-- **Hörmander entire function from a `PSH-BM` potential:** given `d ≥ 1`, there is a constant
`K₀ > 0` depending only on `d` such that for any `σ₀ > 0`, any `ω : ℝᵈ → ℝ` vanishing on
`closedBall 0 2`, and any continuous plurisubharmonic `u : ℂᵈ → ℝ` satisfying the `PSH-BM` bounds
with parameter `σ₀`, there exists an entire function `F : ℂᵈ → ℂ` with `F 0 = 1` and
`‖F z‖ ≤ K₀ * exp (3 * σ₀) * (1 + ‖z‖) ^ (d + 2) * exp (ω (reVec z) + σ₀ * ‖imVec z‖)`. -/
theorem exists_entire_bm_of_psh (hd : 1 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {σ₀ : ℝ}, 0 < σ₀ →
        ∀ {ω : ℝᵈ → ℝ} {u : ℂᵈ → ℝ},
          (∀ x : ℝᵈ, ω x ≤ 0) →
          (∀ x : ℝᵈ, ‖x‖ ≤ 2 → ω x = 0) →
          IsPlurisubharmonic u →
          (∀ x : ℝᵈ, u (ofRealVec x) ≤ ω x) →
          (∀ x : ℝᵈ, ‖x‖ ≤ 2 → u (ofRealVec x) = 0) →
          (∀ x₁ x₂ : ℝᵈ, |u (ofRealVec x₁) - u (ofRealVec x₂)| ≤ σ₀ * ‖x₁ - x₂‖) →
          (∀ x y : ℝᵈ, u (ofRealVec x) ≤ u (mkComplexVec x y) ∧
            u (mkComplexVec x y) ≤ u (ofRealVec x) + σ₀ * ‖y‖) →
          ∃ F : ℂᵈ → ℂ,
            Differentiable ℂ F ∧
            F 0 = 1 ∧
            ∀ z : ℂᵈ, ‖F z‖ ≤
              K₀ * Real.exp (3 * σ₀) * (1 + ‖z‖) ^ (d + 2) *
                Real.exp (ω (reVec z) + σ₀ * ‖imVec z‖) := by
  -- Define dimension-only cutoff `χ = radBumpRaw` and Hörmander RHS constant `M₀`
  let χ : ℂᵈ → ℂ := fun z ↦ (radBumpRaw z : ℂ)
  have hχ_c2 : ContDiff ℝ 2 χ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_radBumpRaw.of_le (by simp))
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hasCompactSupport_radBumpRaw.isCompact
      fun z hz ↦ by by_contra hnot; exact hz (by simp [χ, image_eq_zero_of_notMem_tsupport hnot])
  have hχ_van_dbar : ∀ (j : Fin d) (z : ℂᵈ), ‖z‖ < 1 / 2 ∨ 1 < ‖z‖ →
      wirtingerZBar j χ z = 0 := by
    intro j z hcase
    rcases hcase with hlt | hgt
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < 1 / 2 - ‖z‖))]
          with w hw
        have h1 : ‖w‖ ≤ 1 / 2 := by
          have := norm_add_le (w - z) z
          have hd := mem_ball_iff_norm.mp hw
          simpa using this.trans (by linarith)
        simp [χ, radBumpRaw_eq_one_of_norm_le h1]
      have hfd : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 1
      simp [wirtingerZBar, hfd]
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z‖ - 1))]
          with w hw
        have h1 : 1 ≤ ‖w‖ := by
          have htri := norm_sub_norm_le z w
          rw [norm_sub_rev z w] at htri
          have hd := mem_ball_iff_norm.mp hw
          linarith
        simp [χ, radBumpRaw_eq_zero_of_norm_ge h1]
      have hfd : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      simp [wirtingerZBar, hfd]
  have hχ_dbar_int : Integrable (fun z : ℂᵈ ↦ ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) volume := by
    have hcont : Continuous (fun z : ℂᵈ ↦ ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) :=
      continuous_finsetSum _ fun j _ ↦
        (continuous_wirtingerZBar (hχ_c2.of_le (by norm_num)) j).norm.pow 2
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz ↦ by
        rw [mem_closedBall_zero_iff]
        by_contra hlt
        have h0 : (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hχ_van_dbar j z (Or.inr (lt_of_not_ge hlt))]
        exact hz h0
    exact hcont.integrable_of_hasCompactSupport hcs
  let M₀ : ℝ := 2 * (4 : ℝ) ^ d * ∫ z : ℂᵈ, ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (by positivity)
    (MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let V₁ : ℝ := volume.real (closedBall (0 : ℂᵈ) 1)
  have hV₁_pos : 0 < V₁ := by
    dsimp only [V₁]
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩)
        (measure_mono ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  let K₀ : ℝ := Real.sqrt ((2 * V₁⁻¹ * M₀ + 2) * (2 : ℝ) ^ (d + 2))
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K₀, hK₀_pos, fun {σ₀} hσ₀ {ω u} hω_nonpos hω_ball hu_psh hu_le hu_zero hu_lip hu_im ↦ ?_⟩
  -- Smooth `u` to `u₁ := mollifyReal (1 / 2) u`
  let u₁ : ℂᵈ → ℝ := mollifyReal (1 / 2) u
  have hu₁_c2 : ContDiff ℝ 2 u₁ := (contDiff_mollifyReal (by norm_num) hu_psh.1).of_le (by simp)
  have hu₁_psh : IsPlurisubharmonic u₁ := isPlurisubharmonic_mollifyReal (by norm_num) hu_psh
  have hu₁_nonneg : ∀ z : ℂᵈ, ‖z‖ ≤ 1 → 0 ≤ u₁ z := by
    intro z hz
    dsimp only [u₁]
    rw [mollifyReal_eq_integral (by norm_num) hu_psh.1]
    refine MeasureTheory.integral_nonneg fun w ↦ ?_
    by_cases hw : ‖w‖ ≤ 1 / 2
    · refine mul_nonneg (radMoll_nonneg (by norm_num) w) ?_
      have hre : ‖reVec (z - w)‖ ≤ 2 := by
        have hle : ‖reVec (z - w)‖ ≤ ‖z - w‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          change ‖((z - w) i).re‖ ^ 2 ≤ ‖(z - w) i‖ ^ 2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        have htri := norm_sub_le z w
        linarith
      have h0 : u (ofRealVec (reVec (z - w))) = 0 := hu_zero _ hre
      have hge := (hu_im (reVec (z - w)) (imVec (z - w))).1
      rw [mkComplexVec_reVec_imVec, h0] at hge
      exact hge
    · dsimp only
      rw [radMoll_eq_zero_of_norm_ge (by norm_num) (le_of_not_ge hw), zero_mul]
      exact le_rfl
  have hu₁_upper : ∀ z₀ w : ℂᵈ, ‖w - z₀‖ ≤ 1 →
      u₁ w ≤ ω (reVec z₀) + 3 * σ₀ + σ₀ * ‖imVec z₀‖ := by
    intro z₀ w hw
    dsimp only [u₁]
    rw [mollifyReal_eq_integral (by norm_num) hu_psh.1]
    let B : ℝ := ω (reVec z₀) + 3 * σ₀ + σ₀ * ‖imVec z₀‖
    have hpt : ∀ v : ℂᵈ, radMoll (1 / 2) v * u (w - v) ≤ radMoll (1 / 2) v * B := by
      intro v
      by_cases hv : ‖v‖ ≤ 1 / 2
      · refine mul_le_mul_of_nonneg_left ?_ (radMoll_nonneg (by norm_num) v)
        have hre_le : ∀ x : ℂᵈ, ‖reVec x‖ ≤ ‖x‖ := fun x ↦ by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          change ‖(x i).re‖ ^ 2 ≤ ‖x i‖ ^ 2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        have him_le : ∀ x : ℂᵈ, ‖imVec x‖ ≤ ‖x‖ := fun x ↦ by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          change ‖(x i).im‖ ^ 2 ≤ ‖x i‖ ^ 2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        have h1 : u (w - v) ≤ u (ofRealVec (reVec (w - v))) + σ₀ * ‖imVec (w - v)‖ := by
          have := (hu_im (reVec (w - v)) (imVec (w - v))).2
          rwa [mkComplexVec_reVec_imVec] at this
        have h2 : u (ofRealVec (reVec (w - v))) ≤
            u (ofRealVec (reVec z₀)) + σ₀ * ‖reVec (w - v) - reVec z₀‖ := by
          have := (abs_le.mp (hu_lip (reVec (w - v)) (reVec z₀))).2
          linarith
        have hdx : ‖reVec (w - v) - reVec z₀‖ ≤ 3 / 2 := by
          have heq : reVec (w - v) - reVec z₀ = reVec ((w - z₀) - v) := by
            ext i; simp; ring
          rw [heq]
          calc ‖reVec ((w - z₀) - v)‖ ≤ ‖(w - z₀) - v‖ := hre_le _
            _ ≤ ‖w - z₀‖ + ‖v‖ := norm_sub_le _ _
            _ ≤ 3 / 2 := by linarith
        have hdy : ‖imVec (w - v)‖ ≤ ‖imVec z₀‖ + 3 / 2 := by
          have heq : imVec (w - v) = imVec z₀ + imVec ((w - z₀) - v) := by
            ext i; simp; ring
          rw [heq]
          calc ‖imVec z₀ + imVec ((w - z₀) - v)‖
              ≤ ‖imVec z₀‖ + ‖imVec ((w - z₀) - v)‖ := norm_add_le _ _
            _ ≤ ‖imVec z₀‖ + ‖(w - z₀) - v‖ := by linarith [him_le ((w - z₀) - v)]
            _ ≤ ‖imVec z₀‖ + (‖w - z₀‖ + ‖v‖) := by linarith [norm_sub_le (w - z₀) v]
            _ ≤ ‖imVec z₀‖ + 3 / 2 := by linarith
        have h3 : u (ofRealVec (reVec z₀)) ≤ ω (reVec z₀) := hu_le (reVec z₀)
        dsimp only [B]
        nlinarith
      · rw [radMoll_eq_zero_of_norm_ge (by norm_num) (le_of_not_ge hv), zero_mul, zero_mul]
    have hint_lhs : Integrable (fun v : ℂᵈ ↦ radMoll (1 / 2) v * u (w - v)) volume := by
      have hc : Continuous (fun v : ℂᵈ ↦ radMoll (1 / 2) v * u (w - v)) :=
        (contDiff_radMoll (1 / 2)).continuous.mul
          (hu_psh.1.comp (continuous_const.sub continuous_id))
      have hcs : HasCompactSupport (fun v : ℂᵈ ↦ radMoll (1 / 2) v * u (w - v)) :=
        HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_radMoll (ε := 1 / 2) (by norm_num)).isCompact
          fun v hv ↦ by
            by_contra hnot
            exact hv (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
      exact hc.integrable_of_hasCompactSupport hcs
    have hint_rhs : Integrable (fun v : ℂᵈ ↦ radMoll (1 / 2) v * B) volume :=
      (integrable_radMoll (by norm_num)).mul_const B
    calc ∫ v : ℂᵈ, radMoll (1 / 2) v * u (w - v)
        ≤ ∫ v : ℂᵈ, radMoll (1 / 2) v * B := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
      _ = (∫ v : ℂᵈ, radMoll (1 / 2) v) * B := MeasureTheory.integral_mul_const B _
      _ = B := by rw [integral_radMoll (by norm_num), one_mul]
  -- Solve Hörmander's `L²` `∂̄` problem at scales `ε n = (n + 2 : ℝ)⁻¹`
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 / 2 := fun n ↦ by
    dsimp [ε]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let φw : ℕ → ℂᵈ → ℝ := fun n z ↦
    2 * u₁ z + (d : ℝ) * Real.log (‖z‖ ^ 2 + (ε n) ^ 2) + 2 * Real.log (‖z‖ ^ 2 + 1)
  let c : ℂᵈ → ℝ := fun z ↦ 2 / (‖z‖ ^ 2 + 1) ^ 2
  have hc_cont : Continuous c :=
    continuous_const.div (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun z ↦ pow_ne_zero 2 (by positivity)
  have hc_pos : ∀ z : ℂᵈ, 0 < c z := fun z ↦ by dsimp [c]; positivity
  have hsolve : ∀ n : ℕ, ∃ F : ℂᵈ → ℂ,
      Differentiable ℂ F ∧
      Integrable (fun z : ℂᵈ ↦ ‖F z - χ z‖ ^ 2 * Real.exp (-φw n z)) volume ∧
      (∫ z : ℂᵈ, ‖F z - χ z‖ ^ 2 * Real.exp (-φw n z)) ≤ M₀ := by
    intro n
    have hφ_c2 : ContDiff ℝ 2 (φw n) :=
      ((contDiff_const.mul hu₁_c2).add
        (contDiff_const.mul ((contDiff_log_norm_sq_add (sq_pos_of_pos (hε_pos n))).of_le
          (by simp)))).add
        (contDiff_const.mul ((contDiff_log_norm_sq_add one_pos).of_le (by simp)))
    have hlevi : ∀ (z : ℂᵈ) (w : Fin d → ℂ),
        c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤ leviForm (φw n) z w := by
      intro z w
      have h1_c2 : ContDiffAt ℝ 2 (fun x : ℂᵈ ↦ 2 * u₁ x) z :=
        (contDiff_const.mul hu₁_c2).contDiffAt
      have h2_c2 : ContDiffAt ℝ 2 (fun x : ℂᵈ ↦ (d : ℝ) * Real.log (‖x‖ ^ 2 + (ε n) ^ 2)) z :=
        (contDiff_const.mul ((contDiff_log_norm_sq_add (sq_pos_of_pos (hε_pos n))).of_le
          (by simp))).contDiffAt
      have h3_c2 : ContDiffAt ℝ 2 (fun x : ℂᵈ ↦ 2 * Real.log (‖x‖ ^ 2 + 1)) z :=
        (contDiff_const.mul ((contDiff_log_norm_sq_add one_pos).of_le (by simp))).contDiffAt
      change _ ≤ leviForm (fun x ↦ (2 * u₁ x + (d : ℝ) * Real.log (‖x‖ ^ 2 + (ε n) ^ 2)) +
        2 * Real.log (‖x‖ ^ 2 + 1)) z w
      rw [leviForm_add (h1_c2.add h2_c2) h3_c2, leviForm_add h1_c2 h2_c2,
        leviForm_const_mul hu₁_c2.contDiffAt,
        leviForm_const_mul ((contDiff_log_norm_sq_add (sq_pos_of_pos (hε_pos n))).of_le
          (by simp)).contDiffAt,
        leviForm_const_mul ((contDiff_log_norm_sq_add one_pos).of_le (by simp)).contDiffAt]
      have hl1 : 0 ≤ leviForm u₁ z w :=
        leviForm_nonneg_of_contDiff_isPlurisubharmonic hu₁_c2 hu₁_psh z w
      have hl2 : 0 ≤ leviForm (fun x : ℂᵈ ↦ Real.log (‖x‖ ^ 2 + (ε n) ^ 2)) z w := by
        have hge := leviForm_log_norm_sq_add_ge (sq_pos_of_pos (hε_pos n)) z w
        exact le_trans (by positivity) hge
      have hl3 := leviForm_log_norm_sq_add_ge one_pos z w
      have hcoef : c z * (∑ j : Fin d, ‖w j‖ ^ 2) =
          2 * ((1 / (‖z‖ ^ 2 + 1) ^ 2) * ∑ j : Fin d, ‖w j‖ ^ 2) := by
        dsimp [c]; ring
      rw [hcoef]
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    obtain ⟨F, hF_holo, hF_int, hF_bd⟩ :=
      exists_holomorphic_sub_l2_bound hφ_c2 hc_cont hc_pos hlevi hχ_c2 hχ_cs
    refine ⟨F, hF_holo, hF_int, hF_bd.trans ?_⟩
    -- Bound Hörmander RHS uniformly by `M₀`
    have hint_rhs : Integrable (fun z : ℂᵈ ↦
        (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z)) volume := by
      have hcont : Continuous (fun z : ℂᵈ ↦
          (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z)) :=
        ((hc_cont.inv₀ fun z ↦ (hc_pos z).ne').mul
          (continuous_finsetSum _ fun j _ ↦
            (continuous_wirtingerZBar (hχ_c2.of_le (by norm_num)) j).norm.pow 2)).mul
          (Real.continuous_exp.comp hφ_c2.continuous.neg)
      have hcs : HasCompactSupport (fun z : ℂᵈ ↦
          (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz ↦ by
          rw [mem_closedBall_zero_iff]
          by_contra hlt
          have h0 : (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hχ_van_dbar j z (Or.inr (lt_of_not_ge hlt))]
          exact hz (by simp [h0])
      exact hcont.integrable_of_hasCompactSupport hcs
    have hpt_le : ∀ z : ℂᵈ,
        (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z) ≤
          2 * (4 : ℝ) ^ d * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) := by
      intro z
      by_cases hann : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
      · have hc_inv : (c z)⁻¹ ≤ 2 := by
          dsimp only [c]
          rw [inv_div]
          have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hann.2]
          nlinarith
        have hφ_ge : -((d : ℝ) * Real.log 4) ≤ φw n z := by
          dsimp only [φw]
          have h1 : 0 ≤ u₁ z := hu₁_nonneg z hann.2
          have h2 : -Real.log 4 ≤ Real.log (‖z‖ ^ 2 + (ε n) ^ 2) := by
            rw [← Real.log_inv]
            refine Real.log_le_log (by norm_num) ?_
            nlinarith [hann.1, sq_nonneg (ε n)]
          have h3 : 0 ≤ Real.log (‖z‖ ^ 2 + 1) :=
            Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have hexp_le : Real.exp (-φw n z) ≤ (4 : ℝ) ^ d := by
          have h1 : Real.exp (-φw n z) ≤ Real.exp ((d : ℝ) * Real.log 4) :=
            Real.exp_le_exp.mpr (by linarith)
          rwa [← Real.log_pow, Real.exp_log (by positivity)] at h1
        have hsum_nn : 0 ≤ ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hprod : (c z)⁻¹ * Real.exp (-φw n z) ≤ 2 * (4 : ℝ) ^ d :=
          mul_le_mul hc_inv hexp_le (Real.exp_pos _).le (by norm_num)
        calc (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z)
            = ((c z)⁻¹ * Real.exp (-φw n z)) * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) := by ring
          _ ≤ (2 * (4 : ℝ) ^ d) * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hprod hsum_nn
      · have h0 : (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hor : ‖z‖ < 1 / 2 ∨ 1 < ‖z‖ := by
            by_cases h1 : ‖z‖ < 1 / 2
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 ↦ hann ⟨le_of_not_gt h1, h2⟩)
          simp [hχ_van_dbar j z hor]
        simp [h0]
    calc ∫ z : ℂᵈ, (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φw n z)
        ≤ ∫ z : ℂᵈ, 2 * (4 : ℝ) ^ d * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) :=
          MeasureTheory.integral_mono hint_rhs (hχ_dbar_int.const_mul _) hpt_le
      _ = M₀ := by rw [MeasureTheory.integral_const_mul]
  choose Fseq hF_holo hF_int hF_bd using hsolve
  -- Uniform pointwise bound for all `Fseq n`
  have hF_pt : ∀ (n : ℕ) (z₀ : ℂᵈ),
      ‖Fseq n z₀‖ ≤ K₀ * Real.exp (3 * σ₀) * (1 + ‖z₀‖) ^ (d + 2) *
        Real.exp (ω (reVec z₀) + σ₀ * ‖imVec z₀‖) := by
    intro n z₀
    let E : ℝ := Real.exp (6 * σ₀) * (2 : ℝ) ^ (d + 2) * (1 + ‖z₀‖) ^ (2 * (d + 2)) *
      Real.exp (2 * ω (reVec z₀) + 2 * σ₀ * ‖imVec z₀‖)
    have hE_pos : 0 < E := by dsimp [E]; positivity
    have hφ_upper : ∀ w ∈ closedBall z₀ 1, Real.exp (φw n w) ≤ E := by
      intro w hw
      have hw_dist : ‖w - z₀‖ ≤ 1 := mem_closedBall_iff_norm.mp hw
      have hw_norm : ‖w‖ ≤ ‖z₀‖ + 1 := by
        have := norm_add_le (w - z₀) z₀; simpa using this.trans (by linarith)
      have hsq_le : ‖w‖ ^ 2 + 1 ≤ 2 * (1 + ‖z₀‖) ^ 2 := by
        have h1 : ‖w‖ ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        nlinarith [norm_nonneg z₀]
      have hsqε_le : ‖w‖ ^ 2 + (ε n) ^ 2 ≤ 2 * (1 + ‖z₀‖) ^ 2 := by
        have hε1 : (ε n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le n]
        linarith
      have h1 : Real.exp (2 * u₁ w) ≤
          Real.exp (6 * σ₀) * Real.exp (2 * ω (reVec z₀) + 2 * σ₀ * ‖imVec z₀‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith [hu₁_upper z₀ w hw_dist]
      have h2 : Real.exp ((d : ℝ) * Real.log (‖w‖ ^ 2 + (ε n) ^ 2)) ≤
          (2 * (1 + ‖z₀‖) ^ 2) ^ d := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hsqε_le d
      have h3 : Real.exp (2 * Real.log (‖w‖ ^ 2 + 1)) ≤ (2 * (1 + ‖z₀‖) ^ 2) ^ 2 := by
        have h2c : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2c, ← Real.log_pow, Real.exp_log (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hsq_le 2
      have hexp_φ : Real.exp (φw n w) =
          Real.exp (2 * u₁ w) * Real.exp ((d : ℝ) * Real.log (‖w‖ ^ 2 + (ε n) ^ 2)) *
            Real.exp (2 * Real.log (‖w‖ ^ 2 + 1)) := by
        dsimp only [φw]; rw [Real.exp_add, Real.exp_add]
      rw [hexp_φ]
      have hprod23 : (2 * (1 + ‖z₀‖) ^ 2) ^ d * (2 * (1 + ‖z₀‖) ^ 2) ^ 2 =
          (2 : ℝ) ^ (d + 2) * (1 + ‖z₀‖) ^ (2 * (d + 2)) := by
        rw [← pow_add, mul_pow, ← pow_mul]
      calc Real.exp (2 * u₁ w) * Real.exp ((d : ℝ) * Real.log (‖w‖ ^ 2 + (ε n) ^ 2)) *
              Real.exp (2 * Real.log (‖w‖ ^ 2 + 1))
          ≤ (Real.exp (6 * σ₀) * Real.exp (2 * ω (reVec z₀) + 2 * σ₀ * ‖imVec z₀‖)) *
              ((2 * (1 + ‖z₀‖) ^ 2) ^ d * (2 * (1 + ‖z₀‖) ^ 2) ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul h1 (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
        _ = E := by rw [hprod23]; dsimp only [E]; ring
    have hball_diff : (∫ w in closedBall z₀ 1, ‖Fseq n w - χ w‖ ^ 2) ≤ E * M₀ := by
      have hint_sub : IntegrableOn (fun w : ℂᵈ ↦ ‖Fseq n w - χ w‖ ^ 2) (closedBall z₀ 1) volume :=
        (((hF_holo n).continuous.sub hχ_c2.continuous).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ 1)
      have hint_w : IntegrableOn (fun w : ℂᵈ ↦ E * (‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w)))
          (closedBall z₀ 1) volume := ((hF_int n).const_mul E).integrableOn
      have hpt_sub : ∀ w ∈ closedBall z₀ 1,
          ‖Fseq n w - χ w‖ ^ 2 ≤ E * (‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w)) := by
        intro w hw
        have h1 : Real.exp (φw n w) * Real.exp (-φw n w) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 := hφ_upper w hw
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (sq_nonneg ‖Fseq n w - χ w‖) (Real.exp_pos (-φw n w)).le)
        calc ‖Fseq n w - χ w‖ ^ 2
            = ‖Fseq n w - χ w‖ ^ 2 * (Real.exp (φw n w) * Real.exp (-φw n w)) := by rw [h1, mul_one]
          _ = Real.exp (φw n w) * (‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w)) := by ring
          _ ≤ E * (‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w)) := h3
      calc ∫ w in closedBall z₀ 1, ‖Fseq n w - χ w‖ ^ 2
          ≤ ∫ w in closedBall z₀ 1, E * (‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w)) :=
            MeasureTheory.setIntegral_mono_on hint_sub hint_w isClosed_closedBall.measurableSet
              hpt_sub
        _ = E * ∫ w in closedBall z₀ 1, ‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w) :=
            MeasureTheory.integral_const_mul E _
        _ ≤ E * ∫ w : ℂᵈ, ‖Fseq n w - χ w‖ ^ 2 * Real.exp (-φw n w) := by
            refine mul_le_mul_of_nonneg_left ?_ hE_pos.le
            exact MeasureTheory.setIntegral_le_integral (hF_int n)
              (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ ≤ E * M₀ := mul_le_mul_of_nonneg_left (hF_bd n) hE_pos.le
    have hball_F : (∫ w in closedBall z₀ 1, ‖Fseq n w‖ ^ 2) ≤ (2 * M₀ + 2 * V₁) * E := by
      have hint_F : IntegrableOn (fun w : ℂᵈ ↦ ‖Fseq n w‖ ^ 2) (closedBall z₀ 1) volume :=
        ((hF_holo n).continuous.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ 1)
      have hint_sub : IntegrableOn (fun w : ℂᵈ ↦ ‖Fseq n w - χ w‖ ^ 2) (closedBall z₀ 1) volume :=
        (((hF_holo n).continuous.sub hχ_c2.continuous).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ 1)
      by_cases hbig : 2 ≤ ‖z₀‖
      · have hcongr : Set.EqOn (fun w : ℂᵈ ↦ ‖Fseq n w‖ ^ 2)
            (fun w ↦ ‖Fseq n w - χ w‖ ^ 2) (closedBall z₀ 1) := by
          intro w hw
          have hw1 : 1 ≤ ‖w‖ := by
            have htri := norm_sub_norm_le z₀ w
            rw [norm_sub_rev z₀ w] at htri
            linarith [mem_closedBall_iff_norm.mp hw]
          simp [χ, radBumpRaw_eq_zero_of_norm_ge hw1]
        rw [MeasureTheory.setIntegral_congr_fun isClosed_closedBall.measurableSet hcongr]
        nlinarith [hball_diff, hV₁_pos, hE_pos, hM₀_nn]
      · push Not at hbig
        have hre2 : ‖reVec z₀‖ ≤ 2 := by
          have hre_le : ‖reVec z₀‖ ≤ ‖z₀‖ := by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            change ‖(z₀ i).re‖ ^ 2 ≤ ‖z₀ i‖ ^ 2
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          linarith
        have hω0 : ω (reVec z₀) = 0 := hω_ball (reVec z₀) hre2
        have hE_ge1 : 1 ≤ E := by
          dsimp only [E]
          rw [hω0, mul_zero, zero_add]
          have h1 : 1 ≤ Real.exp (6 * σ₀) := Real.one_le_exp (by positivity)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := one_le_pow₀ (by norm_num)
          have h3 : (1 : ℝ) ≤ (1 + ‖z₀‖) ^ (2 * (d + 2)) :=
            one_le_pow₀ (by linarith [norm_nonneg z₀])
          have h4 : 1 ≤ Real.exp (2 * σ₀ * ‖imVec z₀‖) := Real.one_le_exp (by positivity)
          calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
            _ ≤ Real.exp (6 * σ₀) * (2 : ℝ) ^ (d + 2) * (1 + ‖z₀‖) ^ (2 * (d + 2)) *
                  Real.exp (2 * σ₀ * ‖imVec z₀‖) := by gcongr
        have hpt2 : ∀ w ∈ closedBall z₀ 1, ‖Fseq n w‖ ^ 2 ≤ 2 * ‖Fseq n w - χ w‖ ^ 2 + 2 := by
          intro w _
          have hχ1 : ‖χ w‖ ≤ 1 := by
            dsimp only [χ]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radBumpRaw_nonneg w)]
            exact radBumpRaw_le_one w
          have htri : ‖Fseq n w‖ ≤ ‖Fseq n w - χ w‖ + ‖χ w‖ := by
            have := norm_add_le (Fseq n w - χ w) (χ w); simpa using this
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖Fseq n w - χ w‖ - ‖χ w‖), norm_nonneg (χ w)]
        have hint_2 : IntegrableOn (fun _ : ℂᵈ ↦ (2 : ℝ)) (closedBall z₀ 1) volume :=
          integrableOn_const (hs := measure_closedBall_lt_top.ne)
        have hmono := MeasureTheory.setIntegral_mono_on hint_F ((hint_sub.const_mul 2).add hint_2)
          isClosed_closedBall.measurableSet hpt2
        change (∫ w in closedBall z₀ 1, ‖Fseq n w‖ ^ 2) ≤
            ∫ w in closedBall z₀ 1, (2 * ‖Fseq n w - χ w‖ ^ 2 + 2) at hmono
        rw [MeasureTheory.integral_add (hint_sub.const_mul 2) hint_2,
          MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
        have hvol_eq : volume.real (closedBall z₀ 1) = V₁ := by
          dsimp only [V₁]
          rw [Measure.real, Measure.real]
          have hpre : closedBall z₀ 1 = (fun w : ℂᵈ ↦ w - z₀) ⁻¹' closedBall (0 : ℂᵈ) 1 := by
            ext x; simp [mem_closedBall, dist_eq_norm]
          rw [hpre, (measurePreserving_sub_right volume z₀).measure_preimage
            isClosed_closedBall.measurableSet.nullMeasurableSet]
        rw [hvol_eq] at hmono
        nlinarith [hball_diff, hE_ge1, hV₁_pos]
    have hmv :=
      norm_sq_le_div_volume_closedBall_integral_sq_of_differentiable (hF_holo n) z₀ one_pos
    have hsq_le : ‖Fseq n z₀‖ ^ 2 ≤
        (K₀ * Real.exp (3 * σ₀) * (1 + ‖z₀‖) ^ (d + 2) *
          Real.exp (ω (reVec z₀) + σ₀ * ‖imVec z₀‖)) ^ 2 := by
      have h1 : ‖Fseq n z₀‖ ^ 2 ≤ V₁⁻¹ * ((2 * M₀ + 2 * V₁) * E) :=
        hmv.trans (mul_le_mul_of_nonneg_left hball_F (inv_nonneg.mpr hV₁_pos.le))
      refine h1.trans_eq ?_
      have hK_sq : K₀ ^ 2 = (2 * V₁⁻¹ * M₀ + 2) * (2 : ℝ) ^ (d + 2) :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, mul_pow, hK_sq, ← pow_mul, mul_comm (d + 2) 2,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have he1 : (2 : ℕ) * (3 * σ₀) = 6 * σ₀ := by push_cast; ring
      have he2 : (2 : ℕ) * (ω (reVec z₀) + σ₀ * ‖imVec z₀‖) =
          2 * ω (reVec z₀) + 2 * σ₀ * ‖imVec z₀‖ := by push_cast; ring
      rw [he1, he2]
      dsimp only [E]
      field_simp [hV₁_pos.ne']
    have hrhs_nn : 0 ≤ K₀ * Real.exp (3 * σ₀) * (1 + ‖z₀‖) ^ (d + 2) *
        Real.exp (ω (reVec z₀) + σ₀ * ‖imVec z₀‖) := by positivity
    nlinarith [norm_nonneg (Fseq n z₀)]
  -- Extract locally uniformly convergent subsequence via Montel compactness
  have hloc_bdd : ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, ∀ z : ℂᵈ, ‖z‖ ≤ R → ‖Fseq n z‖ ≤ B := by
    intro R hR
    refine ⟨K₀ * Real.exp (3 * σ₀) * (1 + R) ^ (d + 2) * Real.exp (σ₀ * R), by positivity,
      fun n z hz ↦ (hF_pt n z).trans ?_⟩
    have him_le : ‖imVec z‖ ≤ R := by
      have h1 : ‖imVec z‖ ≤ ‖z‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        change ‖(z i).im‖ ^ 2 ≤ ‖z i‖ ^ 2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      linarith
    have hpow : (1 + ‖z‖) ^ (d + 2) ≤ (1 + R) ^ (d + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (d + 2)
    have hexp : Real.exp (ω (reVec z) + σ₀ * ‖imVec z‖) ≤ Real.exp (σ₀ * R) :=
      Real.exp_le_exp.mpr (by nlinarith [hω_nonpos (reVec z)])
    gcongr
  obtain ⟨ψ, F, hψ_mono, hF_lim_holo, hF_unif⟩ :=
    exists_subseq_tendsto_entire_of_locally_bounded hF_holo hloc_bdd
  -- `F` inherits the uniform pointwise bound
  have hF_lim_pt : ∀ z : ℂᵈ, ‖F z‖ ≤ K₀ * Real.exp (3 * σ₀) * (1 + ‖z‖) ^ (d + 2) *
      Real.exp (ω (reVec z) + σ₀ * ‖imVec z‖) := by
    intro z
    have htend : Tendsto (fun k ↦ ‖Fseq (ψ k) z‖) atTop (𝓝 ‖F z‖) :=
      ((hF_unif ‖z‖ (norm_nonneg z)).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)).norm
    exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hF_pt (ψ k) z)
  have hF0 : F 0 = 1 :=
    entire_bm_limit_zero_eq_one hd hu₁_c2.continuous hψ_mono hF_lim_holo.continuous hF_unif
      hF_int hF_bd
  exact ⟨F, hF_lim_holo, hF0, hF_lim_pt⟩

/-! ### 3. Higher-dimensional analytic Beurling–Malliavin theorem (`A-BM`, Cohen Theorem 1.4) -/

/-- Elementary polynomial-to-exponential absorption: for any `δ > 0` and `t ≥ 0`,
`1 + t ≤ (1 + δ⁻¹) * exp (δ * t)`. -/
private lemma one_add_le_mul_exp {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    1 + t ≤ (1 + δ⁻¹) * Real.exp (δ * t) := by
  have h1 : 1 + δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
  have h2 : (1 + δ⁻¹) * (1 + δ * t) = 1 + t + δ * t + δ⁻¹ := by
    field_simp [hδ.ne']; ring
  have h3 : 1 + t ≤ (1 + δ⁻¹) * (1 + δ * t) := by
    rw [h2]; linarith [mul_nonneg hδ.le ht, inv_pos.mpr hδ]
  exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- **Higher-dimensional analytic Beurling–Malliavin theorem (`A-BM`, Cohen Theorem 1.4):**
for every dimension `d ≥ 1`, regularity/growth constants `C_reg, C_gr > 0`, and target support
radius `r > 0`, there exist `λ ∈ (0, 1]` and `K > 0` (depending ONLY on `d, C_reg, C_gr, r`) such
that every compactly supported Kohn–Nirenberg Beurling–Malliavin weight `ω : ℝᵈ → ℝ≤0` satisfying
`IsBMWeight C_reg C_gr ω` admits a continuous compactly supported function `ψ : ℝᵈ → ℂ` with:
1. `tsupport ψ ⊆ closedBall 0 r`,
2. `𝓕 ψ 0 = 1`,
3. `‖𝓕 ψ x‖ ≤ K * exp (λ * ω x)` for all `x ∈ ℝᵈ`. -/
theorem exists_analytic_bm_of_radius (hd : 1 ≤ d) {C_reg C_gr r : ℝ}
    (hreg : 0 < C_reg) (hgr : 0 < C_gr) (hr : 0 < r) :
    ∃ (lam K : ℝ), lam ∈ Ioc (0 : ℝ) 1 ∧ 0 < K ∧
      ∀ {ω : ℝᵈ → ℝ}, IsBMWeight C_reg C_gr ω → HasCompactSupport ω →
        ∃ ψ : ℝᵈ → ℂ,
          Continuous ψ ∧
          HasCompactSupport ψ ∧
          tsupport ψ ⊆ closedBall (0 : ℝᵈ) r ∧
          𝓕 ψ 0 = 1 ∧
          (∀ x : ℝᵈ, ‖𝓕 ψ x‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹) ∧
          (∀ x : ℝᵈ, ‖𝓕 ψ x‖ ≤ K * Real.exp (lam * ω x)) := by
  obtain ⟨C_d, hCd_pos, hpsh_bm⟩ := exists_psh_bm (d := d) hd
  obtain ⟨K₀, hK₀_pos, hentire_bm⟩ := exists_entire_bm_of_psh (d := d) hd
  let R_tot : ℝ := 2 * Real.pi * r
  have hR_tot_pos : 0 < R_tot := by dsimp [R_tot]; positivity
  let lam : ℝ := min 1 ((R_tot / 3) / (C_d * (C_reg + C_gr)))
  have hlam_pos : 0 < lam := lt_min one_pos (by positivity)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  let σ₀ : ℝ := C_d * (lam * C_reg + lam * C_gr)
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; positivity
  have hσ₀_le : σ₀ ≤ R_tot / 3 := by
    have hlam_le2 : lam ≤ (R_tot / 3) / (C_d * (C_reg + C_gr)) := min_le_right _ _
    have h1 : lam * (C_d * (C_reg + C_gr)) ≤ R_tot / 3 :=
      (le_div_iff₀ (by positivity)).mp hlam_le2
    dsimp only [σ₀]; linarith
  let δ : ℝ := (R_tot / 3) / ((d : ℝ) + 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let m : ℕ := 3 * d + 2
  let τ : ℝ := (R_tot / 3) / ((m : ℝ) * Real.sqrt d)
  have hτ_pos : 0 < τ := by
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by dsimp [m]; omega)
    dsimp [τ]; positivity
  obtain ⟨C_s, hCs_pos, hCs_bd⟩ := norm_csincProd_le (d := d) hd hτ_pos m
  let K : ℝ := K₀ * Real.exp (3 * σ₀) * (1 + δ⁻¹) ^ (d + 2) * C_s
  have hK_pos : 0 < K := by positivity
  refine ⟨lam, K, ⟨hlam_pos, hlam_le1⟩, hK_pos, fun {ω} hω hω_cs ↦ ?_⟩
  let ω₁ : ℝᵈ → ℝ := fun x ↦ lam * ω x
  have hω₁_bm : IsBMWeight (lam * C_reg) (lam * C_gr) ω₁ := isBMWeight_const_mul hlam_pos hω
  have hω₁_cs : HasCompactSupport ω₁ :=
    HasCompactSupport.of_support_subset_isCompact hω_cs.isCompact fun x hx ↦ by
      by_contra hnot; exact hx (by simp [ω₁, image_eq_zero_of_notMem_tsupport hnot])
  obtain ⟨u, hu_psh, hu_le, hu_zero, hu_lip, hu_im⟩ :=
    hpsh_bm (mul_pos hlam_pos hreg) (mul_pos hlam_pos hgr) hω₁_bm hω₁_cs
  have hu_lip' : ∀ x₁ x₂ : ℝᵈ, |u (ofRealVec x₁) - u (ofRealVec x₂)| ≤ σ₀ * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    refine (hu_lip x₁ x₂).trans ?_
    have h1 : C_d * (lam * C_reg) ≤ σ₀ := by
      dsimp only [σ₀]; nlinarith [mul_pos hlam_pos hgr]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  obtain ⟨F, hF_holo, hF0, hF_bd⟩ :=
    hentire_bm hσ₀_pos hω₁_bm.nonpos hω₁_bm.zero_on_ball hu_psh hu_le hu_zero hu_lip' hu_im
  -- Multiply by `csincProd τ (3 * d + 2)` for rotation-invariant decay & support radius `r`
  let G : ℂᵈ → ℂ := fun z ↦ F z * csincProd τ m z
  have hG_holo : Differentiable ℂ G := hF_holo.mul (differentiable_csincProd τ m)
  have hG0 : G 0 = 1 := by simp [G, hF0, csincProd_zero]
  have hG_exp_bd : ∀ x y : ℝᵈ,
      ‖G (mkComplexVec x y)‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹ * Real.exp (R_tot * ‖y‖) := by
    intro x y
    have hFxy := hF_bd (mkComplexVec x y)
    rw [reVec_mkComplexVec, imVec_mkComplexVec] at hFxy
    have hnorm_xy : 1 + ‖mkComplexVec x y‖ ≤ (1 + ‖x‖) * ((1 + δ⁻¹) * Real.exp (δ * ‖y‖)) := by
      have htri : ‖mkComplexVec x y‖ ≤ ‖x‖ + ‖y‖ := by
        have hsq : ‖mkComplexVec x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
          rw [norm_mkComplexVec_sq]
          nlinarith [norm_nonneg x, norm_nonneg y]
        nlinarith [norm_nonneg (mkComplexVec x y), norm_nonneg x, norm_nonneg y]
      have h1 : 1 + ‖mkComplexVec x y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      exact h1.trans (mul_le_mul_of_nonneg_left (one_add_le_mul_exp hδ_pos (norm_nonneg y))
        (by positivity))
    have hpow_xy : (1 + ‖mkComplexVec x y‖) ^ (d + 2) ≤
        (1 + δ⁻¹) ^ (d + 2) * (1 + ‖x‖) ^ (d + 2) * Real.exp ((R_tot / 3) * ‖y‖) := by
      have h1 := pow_le_pow_left₀ (by positivity) hnorm_xy (d + 2)
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h1
      have hexp_eq : ((d + 2 : ℕ) : ℝ) * (δ * ‖y‖) = (R_tot / 3) * ‖y‖ := by
        dsimp only [δ]
        have hne : (d : ℝ) + 2 ≠ 0 := by positivity
        push_cast; field_simp [hne]
      rw [hexp_eq] at h1
      linarith
    have hω_exp_le : Real.exp (ω₁ x + σ₀ * ‖y‖) ≤ Real.exp ((R_tot / 3) * ‖y‖) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := hω₁_bm.nonpos x
      have h2 := mul_le_mul_of_nonneg_right hσ₀_le (norm_nonneg y)
      linarith
    have hSxy := hCs_bd x y
    have hτ_eq : τ * (m : ℝ) * Real.sqrt d * ‖y‖ = (R_tot / 3) * ‖y‖ := by
      dsimp only [τ]
      have hsq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by dsimp [m]; omega)).ne'
      field_simp [hsq, hm_ne]
    rw [hτ_eq] at hSxy
    have hpow_cancel : (1 + ‖x‖) ^ (d + 2) * ((1 + ‖x‖) ^ m)⁻¹ = ((1 + ‖x‖) ^ (2 * d))⁻¹ := by
      have hm_eq : m = (d + 2) + 2 * d := by dsimp [m]; omega
      have hpow_m : (1 + ‖x‖) ^ m = (1 + ‖x‖) ^ (d + 2) * (1 + ‖x‖) ^ (2 * d) := by
        rw [hm_eq, pow_add]
      rw [hpow_m, mul_inv]
      have hne : (1 + ‖x‖) ^ (d + 2) ≠ 0 := pow_ne_zero _ (by positivity)
      field_simp [hne]
    dsimp only [G]
    rw [norm_mul]
    calc ‖F (mkComplexVec x y)‖ * ‖csincProd τ m (mkComplexVec x y)‖
        ≤ (K₀ * Real.exp (3 * σ₀) *
            ((1 + δ⁻¹) ^ (d + 2) * (1 + ‖x‖) ^ (d + 2) * Real.exp ((R_tot / 3) * ‖y‖)) *
            Real.exp ((R_tot / 3) * ‖y‖)) *
          (C_s * ((1 + ‖x‖) ^ m)⁻¹ * Real.exp ((R_tot / 3) * ‖y‖)) := by
            have hF1 : ‖F (mkComplexVec x y)‖ ≤ K₀ * Real.exp (3 * σ₀) *
                ((1 + δ⁻¹) ^ (d + 2) * (1 + ‖x‖) ^ (d + 2) * Real.exp ((R_tot / 3) * ‖y‖)) *
                Real.exp ((R_tot / 3) * ‖y‖) := by
              calc ‖F (mkComplexVec x y)‖
                  ≤ K₀ * Real.exp (3 * σ₀) * (1 + ‖mkComplexVec x y‖) ^ (d + 2) *
                      Real.exp (ω₁ x + σ₀ * ‖y‖) := hFxy
                _ ≤ K₀ * Real.exp (3 * σ₀) *
                      ((1 + δ⁻¹) ^ (d + 2) * (1 + ‖x‖) ^ (d + 2) * Real.exp ((R_tot / 3) * ‖y‖)) *
                      Real.exp ((R_tot / 3) * ‖y‖) := by gcongr
            exact mul_le_mul hF1 hSxy (norm_nonneg _) (by positivity)
      _ = K * ((1 + ‖x‖) ^ (d + 2) * ((1 + ‖x‖) ^ m)⁻¹) *
            (Real.exp ((R_tot / 3) * ‖y‖) * Real.exp ((R_tot / 3) * ‖y‖) *
              Real.exp ((R_tot / 3) * ‖y‖)) := by dsimp only [K]; ring
      _ = K * ((1 + ‖x‖) ^ (2 * d))⁻¹ * Real.exp (R_tot * ‖y‖) := by
            rw [hpow_cancel, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
  have hG_real_bd : ∀ x : ℝᵈ, ‖G (ofRealVec x)‖ ≤ K * Real.exp (ω₁ x) := by
    intro x
    have hmk : mkComplexVec x 0 = ofRealVec x := by ext i; simp [mkComplexVec]
    have hF0x := hF_bd (ofRealVec x)
    rw [← hmk, reVec_mkComplexVec, imVec_mkComplexVec, norm_zero, mul_zero, add_zero] at hF0x
    have hnorm_x : ‖ofRealVec x‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hmk, hnorm_x] at hF0x
    have hS0x := hCs_bd x 0
    rw [hmk, norm_zero, mul_zero, Real.exp_zero, mul_one] at hS0x
    have hpow_cancel : (1 + ‖x‖) ^ (d + 2) * ((1 + ‖x‖) ^ m)⁻¹ = ((1 + ‖x‖) ^ (2 * d))⁻¹ := by
      have hm_eq : m = (d + 2) + 2 * d := by dsimp [m]; omega
      have hpow_m : (1 + ‖x‖) ^ m = (1 + ‖x‖) ^ (d + 2) * (1 + ‖x‖) ^ (2 * d) := by
        rw [hm_eq, pow_add]
      rw [hpow_m, mul_inv]
      have hne : (1 + ‖x‖) ^ (d + 2) ≠ 0 := pow_ne_zero _ (by positivity)
      field_simp [hne]
    have hinv_le1 : ((1 + ‖x‖) ^ (2 * d))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
    have h1δ_ge1 : (1 : ℝ) ≤ (1 + δ⁻¹) ^ (d + 2) :=
      one_le_pow₀ (by linarith [inv_pos.mpr hδ_pos])
    dsimp only [G]
    rw [norm_mul]
    calc ‖F (ofRealVec x)‖ * ‖csincProd τ m (ofRealVec x)‖
        ≤ (K₀ * Real.exp (3 * σ₀) * (1 + ‖x‖) ^ (d + 2) * Real.exp (ω₁ x)) *
            (C_s * ((1 + ‖x‖) ^ m)⁻¹) :=
          mul_le_mul hF0x hS0x (norm_nonneg _) (by positivity)
      _ = K₀ * Real.exp (3 * σ₀) * C_s * ((1 + ‖x‖) ^ (2 * d))⁻¹ * Real.exp (ω₁ x) := by
          rw [← hpow_cancel]; ring
      _ ≤ K₀ * Real.exp (3 * σ₀) * C_s * 1 * Real.exp (ω₁ x) := by gcongr
      _ ≤ K₀ * Real.exp (3 * σ₀) * (1 + δ⁻¹) ^ (d + 2) * C_s * Real.exp (ω₁ x) := by
          have : 0 ≤ K₀ * Real.exp (3 * σ₀) * C_s * Real.exp (ω₁ x) := by positivity
          nlinarith
      _ = K * Real.exp (ω₁ x) := by dsimp only [K]
  -- Apply Paley–Wiener inversion to `G`
  obtain ⟨hψ_cont, hψ_cs, hψ_supp, hψ_inv⟩ :=
    fourier_fourierInv_eq_of_entire_exp_type hd hG_holo hK_pos.le hR_tot_pos.le hG_exp_bd
  have hrad_eq : R_tot / (2 * Real.pi) = r := by
    dsimp only [R_tot]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  rw [hrad_eq] at hψ_supp
  refine ⟨𝓕⁻ (fun x : ℝᵈ ↦ G (ofRealVec x)), hψ_cont, hψ_cs, hψ_supp, ?_, ?_, ?_⟩
  · rw [hψ_inv]
    dsimp only
    have h0 : ofRealVec (0 : ℝᵈ) = 0 := by ext i; simp
    rw [h0, hG0]
  · intro x
    rw [hψ_inv]
    have h0 := hG_exp_bd x 0
    have hmk : mkComplexVec x 0 = ofRealVec x := by ext i; simp [mkComplexVec]
    simpa [hmk] using h0
  · intro x
    rw [hψ_inv]
    exact hG_real_bd x

/-! ### 4. Line-porous damping functions (Cohen Proposition 1.7) -/

/-- **Cohen Proposition 1.7 (Damping functions for line-porous sets):** for every `d ≥ 1`,
`ν > 0`, `μ > 1`, and support radius `r > 0`, there exist `α ∈ (0, 1)`, `c > 0`, and `K > 0`
(depending ONLY on `d, ν, μ, r`) such that for every `h ∈ (0, 1/100)` and every `ν`-line-porous
set `Y ⊆ [-3 h⁻¹, 3 h⁻¹]^d` from scales `μ` to `h⁻¹`, there exists a continuous compactly
supported function `ψ : ℝᵈ → ℂ` satisfying:
1. `tsupport ψ ⊆ closedBall 0 r`,
2. `𝓕 ψ 0 = 1`,
3. `‖𝓕 ψ x‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹` for all `x ∈ ℝᵈ` (hence `‖𝓕 ψ x‖ ≤ K`),
4. `‖𝓕 ψ x‖ ≤ K * exp (-c * ‖x‖ / (log (2 + ‖x‖))^α)` for all `x ∈ Y`. -/
theorem exists_damping_of_porousOnLines (hd : 1 ≤ d) {ν μ r : ℝ}
    (hν : 0 < ν) (hμ : 1 < μ) (hr : 0 < r) :
    ∃ (α c K : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧ 0 < c ∧ 0 < K ∧
      ∀ (h : ℝ) (Y : Set ℝᵈ), h ∈ Ioo (0 : ℝ) (1 / 100) →
        Y ⊆ cube (-3 * h⁻¹) (3 * h⁻¹) → PorousOnLines ν μ h⁻¹ Y →
        ∃ ψ : ℝᵈ → ℂ,
          Continuous ψ ∧
          HasCompactSupport ψ ∧
          tsupport ψ ⊆ closedBall (0 : ℝᵈ) r ∧
          𝓕 ψ 0 = 1 ∧
          (∀ x : ℝᵈ, ‖𝓕 ψ x‖ ≤ K * ((1 + ‖x‖) ^ (2 * d))⁻¹) ∧
          (∀ x : ℝᵈ, ‖𝓕 ψ x‖ ≤ K) ∧
          (∀ x ∈ Y, ‖𝓕 ψ x‖ ≤ K * Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α)) := by
  obtain ⟨α, C_reg, C_gr, hα, hreg, hgr, hbm⟩ :=
    exists_bmWeight_of_porousOnLines_pos (d := d) hd hν hμ
  obtain ⟨lam, K₀, hlam, hK₀_pos, habm⟩ :=
    exists_analytic_bm_of_radius (d := d) hd hreg hgr hr
  let c : ℝ := lam / 2
  have hc_pos : 0 < c := half_pos hlam.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := K₀ * Real.exp (c * 8 / (Real.log 2) ^ α)
  have hK_pos : 0 < K := by positivity
  have hK₀_le_K : K₀ ≤ K := by
    dsimp only [K]
    have hge1 : 1 ≤ Real.exp (c * 8 / (Real.log 2) ^ α) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨α, c, K, hα, hc_pos, hK_pos, fun h Y hh hYsub hYpor ↦ ?_⟩
  obtain ⟨ω, hω_bm, hω_cs, hω_Y⟩ := hbm h Y hh hYsub hYpor
  obtain ⟨ψ, hψ_cont, hψ_cs, hψ_supp, hψ0, hψ_dec, hψ_bd⟩ := habm hω_bm hω_cs
  refine ⟨ψ, hψ_cont, hψ_cs, hψ_supp, hψ0, fun x ↦ ?_, fun x ↦ ?_, fun x hxY ↦ ?_⟩
  · exact (hψ_dec x).trans (mul_le_mul_of_nonneg_right hK₀_le_K (by positivity))
  · have hexp_le1 : Real.exp (lam * ω x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.1.le (hω_bm.nonpos x))
    calc ‖𝓕 ψ x‖ ≤ K₀ * Real.exp (lam * ω x) := hψ_bd x
      _ ≤ K₀ * 1 := mul_le_mul_of_nonneg_left hexp_le1 hK₀_pos.le
      _ = K₀ := mul_one _
      _ ≤ K := hK₀_le_K
  · by_cases hx8 : 8 ≤ ‖x‖
    · have h1 := hω_Y x hxY hx8
      have h2 : lam * ω x ≤ -c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α := by
        have hmul := mul_le_mul_of_nonneg_left h1 hlam.1.le
        refine hmul.trans_eq ?_
        dsimp only [c]; ring
      calc ‖𝓕 ψ x‖ ≤ K₀ * Real.exp (lam * ω x) := hψ_bd x
        _ ≤ K₀ * Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hK₀_pos.le
        _ ≤ K * Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) :=
            mul_le_mul_of_nonneg_right hK₀_le_K (Real.exp_pos _).le
    · push Not at hx8
      have hlog_ge : (Real.log 2) ^ α ≤ (Real.log (2 + ‖x‖)) ^ α :=
        Real.rpow_le_rpow hlog2_pos.le
          (Real.log_le_log zero_lt_two (by linarith [norm_nonneg x])) hα.1.le
      have hratio : c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α ≤ c * 8 / (Real.log 2) ^ α := by
        calc c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α
            ≤ c * 8 / (Real.log (2 + ‖x‖)) ^ α :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx8.le hc_pos.le)
                (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg x])) _)
          _ ≤ c * 8 / (Real.log 2) ^ α :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog2_pos α) hlog_ge
      have hexp_le1 : Real.exp (lam * ω x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.1.le (hω_bm.nonpos x))
      have h1_le : 1 ≤ Real.exp (c * 8 / (Real.log 2) ^ α) *
          Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hneg : -c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α =
            -(c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) := by ring
        rw [hneg]; linarith
      calc ‖𝓕 ψ x‖ ≤ K₀ * Real.exp (lam * ω x) := hψ_bd x
        _ ≤ K₀ * 1 := mul_le_mul_of_nonneg_left hexp_le1 hK₀_pos.le
        _ ≤ K₀ * (Real.exp (c * 8 / (Real.log 2) ^ α) *
              Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α)) :=
            mul_le_mul_of_nonneg_left h1_le hK₀_pos.le
        _ = K * Real.exp (-c * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) := by
            dsimp only [K]; ring

end MathlibExt.Analysis.Fourier.FractalUncertaintyABM
