/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import MathlibExt.Analysis.Fourier.FractalUncertaintyABM
public import MathlibExt.Analysis.Fourier.QuasianalyticPLS

/-!
# Transference from line-porous damping and quasianalytic PLS to unique continuation

This file proves the single-scale unique continuation theorem for functions with line-porous
Fourier support (`fup_uqc_of_porousOnLines`), bridging Cohen's Proposition 1.7
(`exists_damping_of_porousOnLines`) and the quasianalytic Paneah–Logvinenko–Sereda theorem
(`quasianalytic_pls_balls`):

1. **Porosity and lattice decay lemmas** (`porousOnLines_translate`, `porousOnLines_extend_upper`,
   `porousOnLines_add_closedBall`, `lattice_decay_sum_bound`, `exp_quasianalytic_decay_le_poly`).
2. **`L²(ℝᵈ)` Fourier transform identities** (`ae_eq_fourier_of_integrable`,
   `lp_eq_of_inner_schwartz`, `fourier_mul_conv_ae`, `fourier_mod_eq`,
   `fourier_mul_schwartz_ae`, `lp_dilation_fourier`).
3. **Single-scale FUP unique continuation** (`fup_uqc_of_porousOnLines`): for every `d ≥ 1`,
   `ν > 0`, `μ > 1`, `w > 0`, there exists `c₁ > 0` such that whenever `Y ⊆ [-2h⁻¹, 2h⁻¹]^d` is
   `ν`-line-porous from `μ` to `h⁻¹`, `U = ⋃_{n ∈ ℤᵈ} closedBall (x n) w` places a radius-`w` ball
   in every integer unit cube, and `𝓕 f = 0` a.e. outside `Y`, we have `c₁ * ‖f‖ ≤ ‖1_U f‖₂`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyTransference

open MeasureTheory FourierTransform Metric Set Filter Topology Function SchwartzMap
open scoped ENNReal Pointwise InnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.FractalUncertaintyABM
open MathlibExt.Analysis.Fourier.DenjoyCarleman
open MathlibExt.Analysis.Fourier.QuasianalyticPLS

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Porosity, lattice-sum, and exponential-vs-polynomial decay helpers -/

/-- Line-porosity is invariant under translation. -/
lemma porousOnLines_translate {ν α₀ α₁ : ℝ} {S : Set ℝᵈ} (m : ℝᵈ)
    (hS : PorousOnLines ν α₀ α₁ S) :
    PorousOnLines ν α₀ α₁ ((fun z ↦ z - m) '' S) := by
  intro R hR y₁ y₂ hdist
  have hdist' : dist (y₁ + m) (y₂ + m) = R := by simpa [dist_eq_norm] using hdist
  obtain ⟨x, hx_seg, hx_disj⟩ := hS R hR (y₁ + m) (y₂ + m) hdist'
  refine ⟨x - m, ?_, ?_⟩
  · rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have hm : (a + b) • m = m := by rw [hab, one_smul]
    calc a • y₁ + b • y₂ = a • (y₁ + m) + b • (y₂ + m) - (a + b) • m := by module
      _ = a • (y₁ + m) + b • (y₂ + m) - m := by rw [hm]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, ⟨w, hwS, rfl⟩⟩
    have hw_ball : w ∈ closedBall x (ν * R) := by
      rw [mem_closedBall, dist_eq_norm] at hz_ball ⊢
      have hsub : w - x = (w - m) - (x - m) := by abel
      rw [hsub]; exact hz_ball
    exact Set.eq_empty_iff_forall_notMem.mp hx_disj w ⟨hw_ball, hwS⟩

/-- Doubling the upper and lower scale bounds of `PorousOnLines` halves the porosity constant
via the midpoint subsegment. -/
lemma porousOnLines_extend_upper {ν α₀ α₁ : ℝ} {S : Set ℝᵈ}
    (hS : PorousOnLines ν α₀ α₁ S) :
    PorousOnLines (ν / 2) (2 * α₀) (2 * α₁) S := by
  intro R hR y₁ y₂ hdist
  have hR2 : R / 2 ∈ Ioo α₀ α₁ := ⟨by linarith [hR.1], by linarith [hR.2]⟩
  let ym : ℝᵈ := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
  have hdist_m : dist y₁ ym = R / 2 := by
    rw [dist_eq_norm]
    have hsub : y₁ - ym = (1 / 2 : ℝ) • (y₁ - y₂) := by dsimp only [ym]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, hdist]
    ring
  obtain ⟨x, hx_seg, hx_disj⟩ := hS (R / 2) hR2 y₁ ym hdist_m
  refine ⟨x, ?_, ?_⟩
  · rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a + b / 2, b / 2, by linarith, by linarith, by linarith, ?_⟩
    dsimp only [ym]; module
  · have hrad : (ν / 2) * R = ν * (R / 2) := by ring
    rwa [hrad]

/-- Thickening a dilated line-porous set `R • Y` by `closedBall 0 1` preserves line-porosity above
scale `max 2 (4 / ν)` with porosity constant `ν / 2`. -/
lemma porousOnLines_add_closedBall {ν h R : ℝ} (hν : 0 < ν) (hR : 0 < R) (hR1 : R ≤ 1)
    {Y : Set ℝᵈ} (hY : PorousOnLines ν 1 h⁻¹ Y) :
    PorousOnLines (ν / 2) (max 2 (4 / ν)) (R * h⁻¹) ((R • Y) + closedBall (0 : ℝᵈ) 1) := by
  have hRY : PorousOnLines ν R (R * h⁻¹) (R • Y) := by
    simpa [mul_one] using porousOnLines_smul hR hY
  intro s hs y₁ y₂ hdist
  have hs_gt2 : 2 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
  have hs_gt4ν : 4 / ν < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  have hs_mem : s ∈ Ioo R (R * h⁻¹) := ⟨by linarith, hs.2⟩
  obtain ⟨x, hx_seg, hx_disj⟩ := hRY s hs_mem y₁ y₂ hdist
  refine ⟨x, hx_seg, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz_ball, hz_add⟩
  rcases Set.mem_add.mp hz_add with ⟨w, hwRY, u, hu_ball, rfl⟩
  have hu_norm : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu_ball
  have h1_le : 1 ≤ (ν / 2) * s := by
    have hmul := mul_lt_mul_of_pos_left hs_gt4ν hν
    have h4 : ν * (4 / ν) = 4 := mul_div_cancel₀ 4 hν.ne'
    linarith
  have hw_ball : w ∈ closedBall x (ν * s) := by
    rw [mem_closedBall, dist_eq_norm] at hz_ball ⊢
    have htri : ‖w - x‖ ≤ ‖w + u - x‖ + ‖u‖ := by
      have : w - x = (w + u - x) - u := by abel
      rw [this]; exact norm_sub_le _ _
    linarith
  exact Set.eq_empty_iff_forall_notMem.mp hx_disj w ⟨hw_ball, hwRY⟩

/-- Uniform lattice-sum upper bound: for `d ≥ 1` and grid spacing `δ > 0`,
`∑ k ∈ F, ((1 + ‖ξ - δ k‖) ^ (2 * d))⁻¹` is bounded uniformly in `F` and `ξ`. -/
lemma lattice_decay_sum_bound (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_lat > 0, ∀ (F : Finset (Fin d → ℤ)) (ξ : ℝᵈ),
      ∑ k ∈ F, ((1 + ‖ξ - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (fun i ↦ δ * (k i : ℝ))‖) ^ (2 * d))⁻¹ ≤ C_lat := by
  have hdim : (Module.finrank ℝ ℝᵈ : ℝ) < ((2 * d : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hint_dec : Integrable (fun z : ℝᵈ ↦ ((1 + ‖z‖) ^ (2 * d))⁻¹) volume := by
    have h1 := integrable_one_add_norm (E := ℝᵈ) (μ := volume) hdim
    refine h1.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖), Real.rpow_natCast]
  let I₀ : ℝ := ∫ z : ℝᵈ, ((1 + ‖z‖) ^ (2 * d))⁻¹
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let C_lat : ℝ := (δ ^ d)⁻¹ * (1 + δ * Real.sqrt d) ^ (2 * d) * (I₀ + 1)
  have hC_pos : 0 < C_lat := by dsimp only [C_lat]; positivity
  refine ⟨C_lat, hC_pos, fun F ξ ↦ ?_⟩
  let kVec : (Fin d → ℤ) → ℝᵈ := fun k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ δ * (k i : ℝ))
  let hBox : (Fin d → ℤ) → Set ℝᵈ := fun k ↦
    EuclideanSpace.equiv (Fin d) ℝ ⁻¹'
      Set.univ.pi fun i ↦ Set.Ico (δ * (k i : ℝ)) (δ * (k i : ℝ) + δ)
  have hhBox_meas : ∀ k : Fin d → ℤ, MeasurableSet (hBox k) := fun k ↦
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hhBox_disj : Pairwise (Disjoint on hBox) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; funext i
    have h1 : δ * (k₁ i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ * (k₁ i : ℝ) + δ := hy₁ i (mem_univ i)
    have h2 : δ * (k₂ i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ * (k₂ i : ℝ) + δ := hy₂ i (mem_univ i)
    have hf1 : ⌊y.ofLp i / δ⌋ = k₁ i := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hδ).mpr (by linarith [h1.1]), (div_lt_iff₀ hδ).mpr (by linarith [h1.2])⟩
    have hf2 : ⌊y.ofLp i / δ⌋ = k₂ i := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hδ).mpr (by linarith [h2.1]), (div_lt_iff₀ hδ).mpr (by linarith [h2.2])⟩
    exact hf1.symm.trans hf2
  have hhBox_vol : ∀ k : Fin d → ℤ, volume.real (hBox k) = δ ^ d := by
    intro k
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hmeas : MeasurableSet
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (δ * (k i : ℝ)) (δ * (k i : ℝ) + δ)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hpre : hBox k = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (δ * (k i : ℝ)) (δ * (k i : ℝ) + δ)) := rfl
    rw [Measure.real, hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
    simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hδ.le, ENNReal.toReal_ofReal (pow_nonneg hδ.le d)]
  have hint_shift : Integrable (fun y : ℝᵈ ↦ ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹) volume := by
    have hmp := (volume : Measure ℝᵈ).measurePreserving_sub_left ξ
    exact hmp.integrable_comp_of_integrable hint_dec
  have hterm : ∀ k : Fin d → ℤ,
      δ ^ d * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤
        (1 + δ * Real.sqrt d) ^ (2 * d) * ∫ y in hBox k, ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ := by
    intro k
    have hpt : ∀ y ∈ hBox k,
        ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤
          (1 + δ * Real.sqrt d) ^ (2 * d) * ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ := by
      intro y hy
      have hy_dist : ‖y - kVec k‖ ≤ δ * Real.sqrt d := by
        have hsq : ‖y - kVec k‖ ^ 2 ≤ (δ * Real.sqrt d) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          have hle : ∀ i : Fin d, ‖(y - kVec k).ofLp i‖ ^ 2 ≤ δ ^ 2 := by
            intro i
            have hi : δ * (k i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ * (k i : ℝ) + δ := hy i (mem_univ i)
            have hcoord : (y - kVec k).ofLp i = y.ofLp i - δ * (k i : ℝ) := rfl
            rw [hcoord, Real.norm_eq_abs, sq_abs]
            have h0 : 0 ≤ y.ofLp i - δ * (k i : ℝ) := by linarith [hi.1]
            have h1 : y.ofLp i - δ * (k i : ℝ) ≤ δ := by linarith [hi.2]
            nlinarith
          calc ∑ i : Fin d, ‖(y - kVec k).ofLp i‖ ^ 2
              ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
            _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
            _ = δ ^ 2 * (d : ℝ) := mul_comm _ _
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
      have htri : 1 + ‖ξ - y‖ ≤ (1 + δ * Real.sqrt d) * (1 + ‖ξ - kVec k‖) := by
        have hsub : ‖ξ - y‖ ≤ ‖ξ - kVec k‖ + ‖y - kVec k‖ := by
          have : ξ - y = (ξ - kVec k) - (y - kVec k) := by abel
          rw [this]; exact norm_sub_le _ _
        have hprod_nn : 0 ≤ (δ * Real.sqrt d) * ‖ξ - kVec k‖ := by positivity
        linarith
      have hpow : (1 + ‖ξ - y‖) ^ (2 * d) ≤
          (1 + δ * Real.sqrt d) ^ (2 * d) * (1 + ‖ξ - kVec k‖) ^ (2 * d) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) htri (2 * d)
      have hp1 : 0 < (1 + ‖ξ - y‖) ^ (2 * d) := by positivity
      have hp2 : 0 < (1 + ‖ξ - kVec k‖) ^ (2 * d) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hp1, inv_mul_le_iff₀ hp2,
        mul_comm ((1 + ‖ξ - kVec k‖) ^ (2 * d))]
      exact hpow
    have hvol_lt : volume (hBox k) < ⊤ := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
      have hmeas : MeasurableSet
          (Set.univ.pi fun i : Fin d ↦ Set.Ico (δ * (k i : ℝ)) (δ * (k i : ℝ) + δ)) :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hpre : hBox k = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin d ↦ Set.Ico (δ * (k i : ℝ)) (δ * (k i : ℝ) + δ)) := rfl
      rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
      simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hδ.le]
      exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun _ : ℝᵈ ↦ ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) (hBox k) volume :=
      integrableOn_const (hs := hvol_lt.ne)
    have hmono := MeasureTheory.setIntegral_mono_on hint_c
      (hint_shift.integrableOn.const_mul ((1 + δ * Real.sqrt d) ^ (2 * d))) (hhBox_meas k) hpt
    rw [setIntegral_const, smul_eq_mul, hhBox_vol k, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hsum_step : δ ^ d * ∑ k ∈ F, ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤
      (1 + δ * Real.sqrt d) ^ (2 * d) * I₀ := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ F, δ ^ d * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹
        ≤ ∑ k ∈ F, (1 + δ * Real.sqrt d) ^ (2 * d) *
            ∫ y in hBox k, ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 + δ * Real.sqrt d) ^ (2 * d) *
            ∑ k ∈ F, ∫ y in hBox k, ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ := by
          rw [Finset.mul_sum]
      _ = (1 + δ * Real.sqrt d) ^ (2 * d) *
            ∫ y in ⋃ k ∈ F, hBox k, ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ := by
          rw [MeasureTheory.integral_biUnion_finset F (fun k _ ↦ hhBox_meas k)
            (hhBox_disj.set_pairwise _) (fun k _ ↦ hint_shift.integrableOn)]
      _ ≤ (1 + δ * Real.sqrt d) ^ (2 * d) *
            ∫ y : ℝᵈ, ((1 + ‖ξ - y‖) ^ (2 * d))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hint_shift
              (Eventually.of_forall fun _ ↦ by positivity))
            (by positivity)
      _ = (1 + δ * Real.sqrt d) ^ (2 * d) * I₀ := by
          congr 1
          exact integral_sub_left_eq_self (fun z : ℝᵈ ↦ ((1 + ‖z‖) ^ (2 * d))⁻¹) volume ξ
  have hδd_pos : 0 < δ ^ d := pow_pos hδ d
  have hdiv : ∑ k ∈ F, ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤
      (δ ^ d)⁻¹ * ((1 + δ * Real.sqrt d) ^ (2 * d) * I₀) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hδd_pos]; exact hsum_step
  calc ∑ k ∈ F, ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹
      ≤ (δ ^ d)⁻¹ * (1 + δ * Real.sqrt d) ^ (2 * d) * I₀ := by linarith
    _ ≤ C_lat := by
        dsimp only [C_lat]
        have : 0 ≤ (δ ^ d)⁻¹ * (1 + δ * Real.sqrt d) ^ (2 * d) := by positivity
        nlinarith

/-- Quasianalytic exponential decay dominates any inverse polynomial power `(1 + r)⁻ⁿ`. -/
lemma exp_quasianalytic_decay_le_poly {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (n : ℕ) :
    ∃ C_exp > 0, ∀ r : ℝ, 0 ≤ r →
      Real.exp (-c * r / (Real.log (2 + r)) ^ α) ≤ C_exp * ((1 + r) ^ n)⁻¹ := by
  obtain ⟨B₀, hB₀, hdom⟩ := pow_le_qaWeight_mul_exp hα hc
  let C_exp : ℝ := (2 : ℝ) ^ n * (1 + (2 * Real.pi)⁻¹ ^ n * qaWeight α 1 B₀ n)
  have hC_pos : 0 < C_exp := by
    dsimp only [C_exp]
    have hqa := qaWeight_pos hα.1.le zero_lt_one (by linarith : 0 < B₀) n
    positivity
  refine ⟨C_exp, hC_pos, fun r hr ↦ ?_⟩
  have hden_pos : 0 < (Real.log (2 + r)) ^ α :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two (by linarith))) α
  have hexp_ge1 : 1 ≤ Real.exp (c * r / (Real.log (2 + r)) ^ α) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hc.le hr) hden_pos.le)
  have hr_pow : r ^ n ≤ (2 * Real.pi)⁻¹ ^ n * qaWeight α 1 B₀ n *
      Real.exp (c * r / (Real.log (2 + r)) ^ α) := by
    have h1 := hdom n r hr
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (pow_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) n)
    have hcancel : (2 * Real.pi)⁻¹ ^ n * ((2 * Real.pi) ^ n * r ^ n) = r ^ n := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    linarith
  have h1r : (1 + r) ^ n ≤ (2 : ℝ) ^ n * (1 + r ^ n) := by
    by_cases hle : r ≤ 1
    · calc (1 + r) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ (2 : ℝ) ^ n * (1 + r ^ n) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr n])
    · push Not at hle
      calc (1 + r) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = (2 : ℝ) ^ n * r ^ n := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ n * (1 + r ^ n) := by gcongr; linarith
  have hmul : (1 + r) ^ n ≤ C_exp * Real.exp (c * r / (Real.log (2 + r)) ^ α) := by
    calc (1 + r) ^ n ≤ (2 : ℝ) ^ n * (1 + r ^ n) := h1r
      _ ≤ (2 : ℝ) ^ n * (Real.exp (c * r / (Real.log (2 + r)) ^ α) +
            (2 * Real.pi)⁻¹ ^ n * qaWeight α 1 B₀ n *
              Real.exp (c * r / (Real.log (2 + r)) ^ α)) := by gcongr
      _ = C_exp * Real.exp (c * r / (Real.log (2 + r)) ^ α) := by dsimp only [C_exp]; ring
  have hneg : Real.exp (-c * r / (Real.log (2 + r)) ^ α) =
      (Real.exp (c * r / (Real.log (2 + r)) ^ α))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hmul

/-! ### 2. `L²(ℝᵈ)` Fourier transform identities -/

/-- If `f ∈ L²(ℝᵈ)` is also integrable, then its `L²` Fourier transform agrees a.e. with the
classical Fourier integral `𝓕 (f : ℝᵈ → ℂ)`. -/
lemma ae_eq_fourier_of_integrable (f : Lp ℂ 2 (volume : Measure ℝᵈ))
    (hfint : Integrable (f : ℝᵈ → ℂ) volume) :
    ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume] 𝓕 (f : ℝᵈ → ℂ) := by
  let h : ℝᵈ → ℂ := 𝓕 (f : ℝᵈ → ℂ)
  have hh_cont : Continuous h :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hfint
  have hF_loc : LocallyIntegrable ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume :=
    (Lp.memLp (𝓕 f)).locallyIntegrable one_le_two
  have hh_loc : LocallyIntegrable h volume := hh_cont.locallyIntegrable
  suffices hzero : (((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) - h) =ᵐ[volume] 0 by
    filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF_loc.sub hh_loc) fun g hg_sm hg_cpt ↦ ?_
  have hgC_cpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hgC_sm : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_sm
  let φ : 𝓢(ℝᵈ, ℂ) := hgC_cpt.toSchwartzMap hgC_sm
  have h1 : ∫ ξ, g ξ • ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ =
      (Lp.toTemperedDistributionCLM ℂ volume 2 (𝓕 f)) φ := by
    simp [φ, Lp.toTemperedDistribution_apply]
  have h2 : (Lp.toTemperedDistributionCLM ℂ volume 2 (𝓕 f)) φ =
      ∫ x, (𝓕 φ x) • (f : ℝᵈ → ℂ) x := by
    rw [Lp.toTemperedDistributionCLM_apply, ← Lp.fourier_toTemperedDistribution_eq f,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have h3 : ∫ x, (𝓕 φ x) • (f : ℝᵈ → ℂ) x = ∫ ξ, (φ ξ) • h ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝᵈ) (e := Real.fourierChar) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner φ.integrable hfint
    have hL : ∀ (u : ℝᵈ → ℂ) (w : ℝᵈ),
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝᵈ) u w = 𝓕 u w := by
      intro u w
      rw [Real.fourier_eq]
      unfold VectorFourier.fourierIntegral
      simp [innerₗ_apply_apply]
    have hLflip : ∀ (u : ℝᵈ → ℂ) (w : ℝᵈ),
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝᵈ).flip u w = 𝓕 u w := by
      intro u w
      rw [Real.fourier_eq]
      unfold VectorFourier.fourierIntegral
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp [innerₗ_apply_apply, real_inner_comm]
    simpa only [SchwartzMap.fourier_coe, hL, hLflip] using hswap
  have h4 : ∫ ξ, (φ ξ) • h ξ = ∫ ξ, g ξ • h ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp [φ, Complex.real_smul]
  have hint1 : Integrable (fun ξ ↦ g ξ • ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ)
      volume := by
    have hcont : Continuous (fun ξ ↦ (g ξ : ℂ)) := Complex.continuous_ofReal.comp hg_sm.continuous
    have hmem : MemLp (fun ξ ↦ (g ξ : ℂ)) 2 volume :=
      hcont.memLp_of_hasCompactSupport (hg_cpt.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    refine (hmem.integrable_mul (Lp.memLp (𝓕 f))).congr (Eventually.of_forall fun ξ ↦ ?_)
    simp [Complex.real_smul]
  have hint2 : Integrable (fun ξ ↦ g ξ • h ξ) volume := by
    have hcont : Continuous (fun ξ ↦ g ξ • h ξ) := hg_sm.continuous.smul hh_cont
    exact hcont.integrable_of_hasCompactSupport (hg_cpt.smul_right)
  have hsub_eq : (fun ξ ↦ g ξ • (((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) - h) ξ) =
      fun ξ ↦ g ξ • ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ - g ξ • h ξ := by
    ext ξ; simp [smul_sub]
  rw [hsub_eq, MeasureTheory.integral_sub hint1 hint2, h1, h2, h3, h4, sub_self]

/-- Two `L²(ℝᵈ)` functions with equal inner products against every Schwartz function are equal. -/
lemma lp_eq_of_inner_schwartz {f g : Lp ℂ 2 (volume : Measure ℝᵈ)}
    (h : ∀ φ : 𝓢(ℝᵈ, ℂ), ⟪f, φ.toLp 2 volume⟫_ℂ = ⟪g, φ.toLp 2 volume⟫_ℂ) :
    f = g := by
  have hzero : ∀ φ : 𝓢(ℝᵈ, ℂ), ⟪f - g, φ.toLp 2 volume⟫_ℂ = 0 := fun φ ↦ by
    rw [inner_sub_left, h φ, sub_self]
  have hcl : ∀ u : Lp ℂ 2 (volume : Measure ℝᵈ), ⟪f - g, u⟫_ℂ = 0 := by
    intro u
    have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝᵈ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top
    have hcont : Continuous (fun v : Lp ℂ 2 (volume : Measure ℝᵈ) ↦ ⟪f - g, v⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hclosed : IsClosed {v : Lp ℂ 2 (volume : Measure ℝᵈ) | ⟪f - g, v⟫_ℂ = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝᵈ)) ⊆
        {v | ⟪f - g, v⟫_ℂ = 0} := by
      rintro _ ⟨φ, rfl⟩; exact hzero φ
    exact closure_minimal hsub hclosed (hdense u)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hcl (f - g)))

/-- `‖Real.fourierChar t - 1‖ ≤ 2π |t|` for every `t : ℝ`. -/
lemma norm_fourierChar_sub_one_le (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ ≤ 2 * Real.pi * |t| := by
  have hchar : (Real.fourierChar t : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    simp [Real.fourierChar_apply]; congr 1; ring
  rw [hchar]
  have hftc : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
      ∫ s in (0 : ℝ)..t, (2 * Real.pi * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
          ((2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ (2 * Real.pi * Complex.I) * (r : ℂ))
          (2 * Real.pi * Complex.I) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 * Real.pi * Complex.I)
      simpa [mul_comm] using h1.cexp
    have hint : IntervalIntegrable (fun s : ℝ ↦
        (2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using h.symm
  rw [hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖(2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖ ≤
        2 * Real.pi := by
    intro s _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) =
        ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ‖∫ s in (0 : ℝ)..t, (2 * Real.pi * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖
      ≤ (2 * Real.pi) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = 2 * Real.pi * |t| := by simp

/-- Young's `L¹ * L² → L²` convolution bound: for `ψ ∈ L¹(ℝᵈ)` and `u ∈ L²(ℝᵈ)`,
`conv x := ∫ y, ψ y * u (x - y)` belongs to `L²(ℝᵈ)`. -/
lemma memLp_conv_L1_L2 {ψ : ℝᵈ → ℂ} (hψ1 : Integrable ψ volume)
    {u : ℝᵈ → ℂ} (hu2 : MemLp u 2 volume) :
    MemLp (fun x : ℝᵈ ↦ ∫ y : ℝᵈ, ψ y * u (x - y)) 2 volume := by
  have hu_sq : Integrable (fun z : ℝᵈ ↦ ‖u z‖ ^ 2) volume := integrable_norm_sq_of_memLp hu2
  have hmp_sub := measurePreserving_sub_prod (volume : Measure ℝᵈ) (volume : Measure ℝᵈ)
  have hu_comp_meas : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ u (p.1 - p.2))
      (volume.prod volume) :=
    (hu2.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hmp_sub.quasiMeasurePreserving))
  have hψ_comp_meas : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ ψ p.2) (volume.prod volume) :=
    hψ1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hconv_meas : AEStronglyMeasurable (fun x : ℝᵈ ↦ ∫ y : ℝᵈ, ψ y * u (x - y)) volume :=
    (hψ_comp_meas.mul hu_comp_meas).integral_prod_right'
  have hjoint_sq : Integrable (fun p : ℝᵈ × ℝᵈ ↦ ‖ψ p.2‖ * ‖u (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hcomp_int : Integrable (fun p : ℝᵈ × ℝᵈ ↦ ‖ψ p.2‖ * ‖u p.1‖ ^ 2) (volume.prod volume) :=
      (hu_sq.mul_prod hψ1.norm).congr (Eventually.of_forall fun p ↦ mul_comm _ _)
    exact hmp_sub.integrable_comp_of_integrable hcomp_int
  rw [← memLp_norm_iff hconv_meas]
  refine (memLp_two_iff_integrable_sq hconv_meas.norm).mpr ?_
  have hdom : Integrable (fun x : ℝᵈ ↦ (∫ y : ℝᵈ, ‖ψ y‖) * ∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖ ^ 2)
      volume := hjoint_sq.integral_prod_left.const_mul (∫ y : ℝᵈ, ‖ψ y‖)
  refine hdom.mono' (hconv_meas.norm.pow 2) ?_
  filter_upwards [hjoint_sq.prod_right_ae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmeas_u_x : AEStronglyMeasurable (fun y : ℝᵈ ↦ u (x - y)) volume :=
    hu2.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((volume : Measure ℝᵈ).measurePreserving_sub_left x).quasiMeasurePreserving
  have hprod1 : Integrable (fun y : ℝᵈ ↦ ‖ψ y‖ * ‖u (x - y)‖) volume := by
    refine (hψ1.norm.add hx).mono' (hψ1.norm.aestronglyMeasurable.mul hmeas_u_x.norm)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply]
    have h1 : ‖u (x - y)‖ ≤ 1 + ‖u (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (u (x - y))]
    nlinarith [norm_nonneg (ψ y)]
  have h1 : ‖∫ y : ℝᵈ, ψ y * u (x - y)‖ ≤ ∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun y ↦
      norm_mul (ψ y) (u (x - y))))
  have hcs : (∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖) ^ 2 ≤
      (∫ y : ℝᵈ, ‖ψ y‖) * ∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖ ^ 2 := by
    let A : ℝ := ∫ y : ℝᵈ, ‖ψ y‖
    let B : ℝ := ∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖
    let C : ℝ := ∫ y : ℝᵈ, ‖ψ y‖ * ‖u (x - y)‖ ^ 2
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
    by_cases hA0 : A = 0
    · have hψ0 : (fun y : ℝᵈ ↦ ‖ψ y‖) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hψ1.norm).mp hA0
      have hB0 : B = 0 := by
        refine (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hprod1).mpr ?_
        filter_upwards [hψ0] with y hy; simp [hy]
      change B ^ 2 ≤ A * C
      rw [hB0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let t : ℝ := B / A
      have hnn : 0 ≤ ∫ y : ℝᵈ, ‖ψ y‖ * (‖u (x - y)‖ - t) ^ 2 :=
        integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have hexp : (fun y : ℝᵈ ↦ ‖ψ y‖ * (‖u (x - y)‖ - t) ^ 2) =
          fun y ↦ (‖ψ y‖ * ‖u (x - y)‖ ^ 2 - (2 * t) * (‖ψ y‖ * ‖u (x - y)‖)) +
            t ^ 2 * ‖ψ y‖ := by
        ext y; ring
      have hint12 : Integrable
          (fun y : ℝᵈ ↦ ‖ψ y‖ * ‖u (x - y)‖ ^ 2 - (2 * t) * (‖ψ y‖ * ‖u (x - y)‖)) volume :=
        hx.sub (hprod1.const_mul (2 * t))
      rw [hexp, MeasureTheory.integral_add hint12 (hψ1.norm.const_mul (t ^ 2)),
        MeasureTheory.integral_sub hx (hprod1.const_mul (2 * t)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
      have hmul := mul_nonneg hA_pos.le hnn
      have halg : A * (C - 2 * t * B + t ^ 2 * A) = A * C - B ^ 2 := by
        dsimp only [t]; field_simp [hA_pos.ne']; ring
      linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-- Fourier multiplication equals physical convolution on `L²(ℝᵈ)` for `ψ ∈ L¹(ℝᵈ)` with bounded
Fourier transform: `𝓕⁻ (𝓕 ψ · 𝓕 u) =ᵐ ψ * u`. -/
theorem fourier_mul_conv_ae {ψ : ℝᵈ → ℂ} (hψ1 : Integrable ψ volume)
    {K : ℝ} (hK : ∀ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ≤ K) (u : Lp ℂ 2 (volume : Measure ℝᵈ)) :
    ∃ hmem : MemLp (fun ξ : ℝᵈ ↦ 𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ)
        2 volume,
      ((𝓕⁻ (hmem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun x : ℝᵈ ↦ ∫ y : ℝᵈ, ψ y * (u : ℝᵈ → ℂ) (x - y) := by
  have hFψ_cont : Continuous (𝓕 ψ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hψ1
  have hmem_prod : MemLp
      (fun ξ : ℝᵈ ↦ 𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝᵈ ↦ 𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) volume :=
      hFψ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 u))
    exact ((Lp.memLp (𝓕 u)).norm.const_mul K).mono' hmeas (Eventually.of_forall fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK ξ) (norm_nonneg _))
  refine ⟨hmem_prod, ?_⟩
  let v : Lp ℂ 2 (volume : Measure ℝᵈ) := 𝓕⁻ (hmem_prod.toLp _)
  let conv : ℝᵈ → ℂ := fun x ↦ ∫ y : ℝᵈ, ψ y * (u : ℝᵈ → ℂ) (x - y)
  have hconv_mem2 : MemLp conv 2 volume := memLp_conv_L1_L2 hψ1 (Lp.memLp u)
  let w : Lp ℂ 2 (volume : Measure ℝᵈ) := hconv_mem2.toLp conv
  have hvw : v = w := by
    refine lp_eq_of_inner_schwartz fun φ ↦ ?_
    -- Compute RHS `⟪w, φ.toLp 2⟫`
    have hrhs : ⟪w, φ.toLp 2 volume⟫_ℂ =
        ∫ ξ : ℝᵈ, starRingEnd ℂ (𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
          (𝓕 φ) ξ := by
      rw [L2.inner_def]
      have h1 : (∫ x : ℝᵈ, ⟪(w : ℝᵈ → ℂ) x, (φ.toLp 2 volume : ℝᵈ → ℂ) x⟫_ℂ) =
          ∫ x : ℝᵈ, starRingEnd ℂ (conv x) * φ x := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hconv_mem2, φ.coeFn_toLp 2 volume] with x hwx hφx
        rw [hwx, hφx, RCLike.inner_apply, mul_comm]
      rw [h1]
      have hjoint1 : Integrable
          (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ (ψ p.2 * (u : ℝᵈ → ℂ) (p.1 - p.2)) * φ p.1)
          (volume.prod volume) := by
        have hmp_sub := measurePreserving_sub_prod (volume : Measure ℝᵈ) (volume : Measure ℝᵈ)
        have hmeas_u : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ (u : ℝᵈ → ℂ) (p.1 - p.2))
            (volume.prod volume) :=
          (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp hmp_sub.quasiMeasurePreserving)
        have hmeas_ψ : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ ψ p.2) (volume.prod volume) :=
          hψ1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have hmeas_φ : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ φ p.1) (volume.prod volume) :=
          φ.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hmeas : AEStronglyMeasurable
            (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ (ψ p.2 * (u : ℝᵈ → ℂ) (p.1 - p.2)) * φ p.1)
            (volume.prod volume) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable (hmeas_ψ.mul hmeas_u)).mul hmeas_φ
        rw [integrable_prod_iff' hmeas]
        refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
        · dsimp only
          have hu_sh : MemLp (fun x : ℝᵈ ↦ (u : ℝᵈ → ℂ) (x - y)) 2 volume :=
            (Lp.memLp u).comp_measurePreserving (MeasureTheory.measurePreserving_sub_right volume y)
          have hmul := (hu_sh.integrable_mul (φ.memLp 2 volume)).norm.const_mul ‖ψ y‖
          refine hmul.mono'
            ((Complex.continuous_conj.comp_aestronglyMeasurable
              ((aestronglyMeasurable_const (b := ψ y)).mul hu_sh.aestronglyMeasurable)).mul
              φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
          simp [mul_assoc]
        · have hbd : ∀ y : ℝᵈ,
              ∫ x : ℝᵈ, ‖starRingEnd ℂ (ψ y * (u : ℝᵈ → ℂ) (x - y)) * φ x‖ ≤
                (‖u‖ * ‖φ.toLp 2 volume‖) * ‖ψ y‖ := by
            intro y
            have hu_sh : MemLp (fun x : ℝᵈ ↦ (u : ℝᵈ → ℂ) (x - y)) 2 volume :=
              (Lp.memLp u).comp_measurePreserving
                (MeasureTheory.measurePreserving_sub_right volume y)
            let uy : Lp ℂ 2 (volume : Measure ℝᵈ) := hu_sh.toLp (fun x ↦ (u : ℝᵈ → ℂ) (x - y))
            have huy_norm : ‖uy‖ = ‖u‖ := by
              have hsq : ‖uy‖ ^ 2 = ‖u‖ ^ 2 := by
                rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
                have hpt : (fun x : ℝᵈ ↦ ‖(uy : ℝᵈ → ℂ) x‖ ^ 2) =ᵐ[volume]
                    fun x ↦ ‖(u : ℝᵈ → ℂ) (x - y)‖ ^ 2 := by
                  filter_upwards [MemLp.coeFn_toLp hu_sh] with x hx; rw [hx]
                rw [integral_congr_ae hpt]
                exact integral_sub_right_eq_self (fun z : ℝᵈ ↦ ‖(u : ℝᵈ → ℂ) z‖ ^ 2) y
              nlinarith [norm_nonneg uy, norm_nonneg u]
            have hpt_eq : (fun x : ℝᵈ ↦ ‖starRingEnd ℂ (ψ y * (u : ℝᵈ → ℂ) (x - y)) * φ x‖) =
                fun x ↦ ‖ψ y‖ * (‖(u : ℝᵈ → ℂ) (x - y)‖ * ‖φ x‖) := by
              ext x; simp [mul_assoc]
            rw [hpt_eq, MeasureTheory.integral_const_mul]
            have hcs_u : ∫ x : ℝᵈ, ‖(u : ℝᵈ → ℂ) (x - y)‖ * ‖φ x‖ ≤
                ‖uy‖ * ‖φ.toLp 2 volume‖ := by
              have h2 : ∫ x : ℝᵈ, ‖(u : ℝᵈ → ℂ) (x - y)‖ * ‖φ x‖ =
                  ∫ x : ℝᵈ, ‖(uy : ℝᵈ → ℂ) x‖ * ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖ := by
                refine integral_congr_ae ?_
                filter_upwards [MemLp.coeFn_toLp hu_sh, φ.coeFn_toLp 2 volume] with x h1 h2
                rw [h1, h2]
              rw [h2]
              have hA : Integrable (fun x : ℝᵈ ↦ ‖(uy : ℝᵈ → ℂ) x‖ ^ 2) volume :=
                integrable_norm_sq_of_memLp (Lp.memLp uy)
              have hB : Integrable (fun x : ℝᵈ ↦ ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖ ^ 2) volume :=
                integrable_norm_sq_of_memLp (Lp.memLp (φ.toLp 2 volume))
              have hAB : Integrable
                  (fun x : ℝᵈ ↦ ‖(uy : ℝᵈ → ℂ) x‖ * ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖) volume :=
                (Lp.memLp uy).norm.integrable_mul (Lp.memLp (φ.toLp 2 volume)).norm
              by_cases hA0 : ‖uy‖ = 0
              · have hu0 : uy = 0 := norm_eq_zero.mp hA0
                have hzero : (fun x : ℝᵈ ↦ ‖(uy : ℝᵈ → ℂ) x‖ *
                    ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
                  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ)] with x hx
                  rw [hu0, hx]; simp
                rw [integral_congr_ae hzero, integral_zero, hA0, zero_mul]
              · have hA_pos : 0 < ‖uy‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
                let t : ℝ := ‖φ.toLp 2 volume‖ / ‖uy‖
                have hnn : 0 ≤ ∫ x : ℝᵈ,
                    (t * ‖(uy : ℝᵈ → ℂ) x‖ - ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖) ^ 2 :=
                  integral_nonneg fun _ ↦ sq_nonneg _
                have hexp : (fun x : ℝᵈ ↦
                    (t * ‖(uy : ℝᵈ → ℂ) x‖ - ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖) ^ 2) =
                    fun x ↦ (t ^ 2 * ‖(uy : ℝᵈ → ℂ) x‖ ^ 2 -
                      (2 * t) * (‖(uy : ℝᵈ → ℂ) x‖ * ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖)) +
                      ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖ ^ 2 := by
                  ext x; ring
                have hint12 : Integrable (fun x : ℝᵈ ↦
                    t ^ 2 * ‖(uy : ℝᵈ → ℂ) x‖ ^ 2 -
                      (2 * t) * (‖(uy : ℝᵈ → ℂ) x‖ * ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖)) volume :=
                  (hA.const_mul (t ^ 2)).sub (hAB.const_mul (2 * t))
                rw [hexp, MeasureTheory.integral_add hint12 hB,
                  MeasureTheory.integral_sub (hA.const_mul (t ^ 2)) (hAB.const_mul (2 * t)),
                  MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  ← lp_norm_sq_eq_integral uy, ← lp_norm_sq_eq_integral (φ.toLp 2 volume)] at hnn
                by_cases hφ0 : ‖φ.toLp 2 volume‖ = 0
                · have hφz : φ.toLp 2 volume = 0 := norm_eq_zero.mp hφ0
                  have hzero : (fun x : ℝᵈ ↦ ‖(uy : ℝᵈ → ℂ) x‖ *
                      ‖(φ.toLp 2 volume : ℝᵈ → ℂ) x‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
                    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ)] with x hx
                    rw [hφz, hx]; simp
                  rw [integral_congr_ae hzero, integral_zero, hφ0, mul_zero]
                · have hφ_pos : 0 < ‖φ.toLp 2 volume‖ :=
                    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ0)
                  have ht_pos : 0 < t := div_pos hφ_pos hA_pos
                  have halg : t ^ 2 * ‖uy‖ ^ 2 + ‖φ.toLp 2 volume‖ ^ 2 =
                      2 * t * (‖uy‖ * ‖φ.toLp 2 volume‖) := by
                    dsimp only [t]; field_simp [hA_pos.ne']; ring
                  nlinarith
            rw [huy_norm] at hcs_u
            calc ‖ψ y‖ * ∫ x : ℝᵈ, ‖(u : ℝᵈ → ℂ) (x - y)‖ * ‖φ x‖
                ≤ ‖ψ y‖ * (‖u‖ * ‖φ.toLp 2 volume‖) :=
                  mul_le_mul_of_nonneg_left hcs_u (norm_nonneg _)
              _ = (‖u‖ * ‖φ.toLp 2 volume‖) * ‖ψ y‖ := mul_comm _ _
          refine (hψ1.norm.const_mul (‖u‖ * ‖φ.toLp 2 volume‖)).mono'
            (hmeas.norm.prod_swap.integral_prod_right') (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hbd y
      have hpush_conj : ∀ x : ℝᵈ,
          starRingEnd ℂ (conv x) * φ x =
            ∫ y : ℝᵈ, starRingEnd ℂ (ψ y * (u : ℝᵈ → ℂ) (x - y)) * φ x := by
        intro x
        dsimp only [conv]
        rw [← integral_conj, ← integral_mul_const]
      simp_rw [hpush_conj]
      rw [MeasureTheory.integral_integral_swap hjoint1]
      have hinner_y : ∀ y : ℝᵈ,
          (∫ x : ℝᵈ, starRingEnd ℂ (ψ y * (u : ℝᵈ → ℂ) (x - y)) * φ x) =
            starRingEnd ℂ (ψ y) * ∫ ξ : ℝᵈ,
              starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
                ((Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ) := by
        intro y
        have hpull : (fun x : ℝᵈ ↦ starRingEnd ℂ (ψ y * (u : ℝᵈ → ℂ) (x - y)) * φ x) =
            fun x ↦ starRingEnd ℂ (ψ y) * (starRingEnd ℂ ((u : ℝᵈ → ℂ) (x - y)) * φ x) := by
          ext x; simp [map_mul, mul_assoc]
        rw [hpull, MeasureTheory.integral_const_mul]
        congr 1
        have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝᵈ))
          (fun x : ℝᵈ ↦ starRingEnd ℂ ((u : ℝᵈ → ℂ) (x - y)) * φ x) y
        have hshift_eq : (∫ x : ℝᵈ, starRingEnd ℂ ((u : ℝᵈ → ℂ) (x - y)) * φ x) =
            ∫ z : ℝᵈ, starRingEnd ℂ ((u : ℝᵈ → ℂ) z) * φ (z + y) := by
          rw [← hshift]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          simp
        rw [hshift_eq]
        have hφy_mem2 : MemLp (fun z : ℝᵈ ↦ φ (z + y)) 2 volume :=
          (φ.memLp 2 volume).comp_measurePreserving
            (MeasureTheory.measurePreserving_add_right volume y)
        let φy : Lp ℂ 2 (volume : Measure ℝᵈ) := hφy_mem2.toLp (fun z ↦ φ (z + y))
        have hφy_int : Integrable (φy : ℝᵈ → ℂ) volume :=
          ((MeasureTheory.measurePreserving_add_right volume y).integrable_comp_of_integrable
            φ.integrable).congr (MemLp.coeFn_toLp hφy_mem2).symm
        have hFφy : ((𝓕 φy : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
            fun ξ ↦ (Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ := by
          filter_upwards [ae_eq_fourier_of_integrable φy hφy_int] with ξ hξ
          rw [hξ, Real.fourier_eq]
          have h1 : ∫ z : ℝᵈ, (Real.fourierChar (-⟪z, ξ⟫_ℝ)) • (φy : ℝᵈ → ℂ) z =
              ∫ z : ℝᵈ, (Real.fourierChar (-⟪z, ξ⟫_ℝ)) • φ (z + y) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hφy_mem2] with z hz; rw [hz]
          rw [h1]
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝᵈ))
            (fun z : ℝᵈ ↦ (Real.fourierChar (-⟪z, ξ⟫_ℝ)) • φ (z + y)) y
          rw [← hsub, SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [sub_add_cancel, inner_sub_left, neg_sub, sub_eq_add_neg,
            AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
          push_cast; ring
        have hinner_eq : (∫ z : ℝᵈ, starRingEnd ℂ ((u : ℝᵈ → ℂ) z) * φ (z + y)) =
            ⟪u, φy⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hφy_mem2] with z hz
          rw [hz, RCLike.inner_apply, mul_comm]
        rw [hinner_eq, ← Lp.inner_fourier_eq u φy, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hFφy] with ξ hξ
        rw [hξ, RCLike.inner_apply, mul_comm]
      simp_rw [hinner_y]
      have hjoint2 : Integrable (fun p : ℝᵈ × ℝᵈ ↦
          starRingEnd ℂ (ψ p.1) *
            (starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) p.2) *
              ((Real.fourierChar (⟪p.1, p.2⟫_ℝ) : ℂ) * (𝓕 φ) p.2)))
          (volume.prod volume) := by
        have hint_ξ : Integrable (fun ξ : ℝᵈ ↦
            ‖((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ * ‖(𝓕 φ) ξ‖) volume :=
          (Lp.memLp (𝓕 u)).norm.integrable_mul ((𝓕 φ).memLp 2 volume).norm
        have hprod := hψ1.norm.mul_prod hint_ξ
        refine hprod.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · have h1 : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ (ψ p.1))
              (volume.prod volume) :=
            Complex.continuous_conj.comp_aestronglyMeasurable
              (hψ1.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst)
          have h2 : AEStronglyMeasurable
              (fun p : ℝᵈ × ℝᵈ ↦
                starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) p.2))
              (volume.prod volume) :=
            Complex.continuous_conj.comp_aestronglyMeasurable
              ((Lp.aestronglyMeasurable (𝓕 u)).comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)
          have h3 : AEStronglyMeasurable
              (fun p : ℝᵈ × ℝᵈ ↦ (Real.fourierChar (⟪p.1, p.2⟫_ℝ) : ℂ) * (𝓕 φ) p.2)
              (volume.prod volume) :=
            ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_inner)).mul
              ((𝓕 φ).continuous.comp continuous_snd)).aestronglyMeasurable
          exact h1.mul (h2.mul h3)
        · simp [Circle.norm_coe]
      have hpush_y : ∀ y : ℝᵈ,
          starRingEnd ℂ (ψ y) * ∫ ξ : ℝᵈ,
            starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
              ((Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ) =
            ∫ ξ : ℝᵈ, starRingEnd ℂ (ψ y) *
              (starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
                ((Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ)) := fun y ↦
        (MeasureTheory.integral_const_mul _ _).symm
      simp_rw [hpush_y]
      rw [MeasureTheory.integral_integral_swap hjoint2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      change (∫ y : ℝᵈ, starRingEnd ℂ (ψ y) *
          (starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
            ((Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ))) =
        starRingEnd ℂ (𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) * (𝓕 φ) ξ
      have hpull_ξ : (fun y : ℝᵈ ↦ starRingEnd ℂ (ψ y) *
          (starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
            ((Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) * (𝓕 φ) ξ))) =
          fun y ↦ (starRingEnd ℂ (ψ y) * (Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ)) *
            (starRingEnd ℂ (((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
              (𝓕 φ) ξ) := by
        ext y; ring
      rw [hpull_ξ, MeasureTheory.integral_mul_const]
      have hFψ_conj : ∫ y : ℝᵈ, starRingEnd ℂ (ψ y) * (Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) =
          starRingEnd ℂ (𝓕 ψ ξ) := by
        rw [Real.fourier_eq, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, map_mul, AddChar.map_neg_eq_inv]
        change starRingEnd ℂ (ψ y) * (Real.fourierChar (⟪y, ξ⟫_ℝ) : ℂ) =
          starRingEnd ℂ (((Real.fourierChar (⟪y, ξ⟫_ℝ))⁻¹ : Circle) : ℂ) * starRingEnd ℂ (ψ y)
        rw [Circle.coe_inv_eq_conj, Complex.conj_conj, mul_comm]
      rw [hFψ_conj, map_mul, mul_assoc]
    -- Compute LHS `⟪v, φ.toLp 2⟫`
    have hlhs : ⟪v, φ.toLp 2 volume⟫_ℂ =
        ∫ ξ : ℝᵈ, starRingEnd ℂ (𝓕 ψ ξ * ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
          (𝓕 φ) ξ := by
      rw [← Lp.inner_fourier_eq v (φ.toLp 2 volume), SchwartzMap.toLp_fourier_eq]
      dsimp only [v]
      rw [fourier_fourierInv_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem_prod, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    exact hlhs.trans hrhs.symm
  change (v : ℝᵈ → ℂ) =ᵐ[volume] conv
  rw [hvw]
  exact MemLp.coeFn_toLp hconv_mem2

/-- Frequency-shift identity on `L²(ℝᵈ)`: modulating `g` by `x ↦ 𝐞 (-⟪m, x⟫)` shifts `𝓕 g` by
`+m`, i.e., `𝓕 (𝐞 (-⟪m, ·⟫) · g) ζ =ᵐ (𝓕 g) (ζ + m)`. -/
theorem fourier_mod_eq (m : ℝᵈ) (g : Lp ℂ 2 (volume : Measure ℝᵈ)) :
    ∃ hmem : MemLp (fun x : ℝᵈ ↦ (Real.fourierChar (-⟪m, x⟫_ℝ) : ℂ) * (g : ℝᵈ → ℂ) x) 2 volume,
      ((𝓕 (hmem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ζ : ℝᵈ ↦ ((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ζ + m) := by
  have hchar_cont : Continuous (fun x : ℝᵈ ↦ (Real.fourierChar (-⟪m, x⟫_ℝ) : ℂ)) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)
  have hmem : MemLp (fun x : ℝᵈ ↦ (Real.fourierChar (-⟪m, x⟫_ℝ) : ℂ) * (g : ℝᵈ → ℂ) x)
      2 volume := by
    refine (Lp.memLp g).mono (hchar_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
  refine ⟨hmem, ?_⟩
  have hshift_mem : MemLp
      (fun ζ : ℝᵈ ↦ ((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ζ + m)) 2 volume :=
    (Lp.memLp (𝓕 g)).comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume m)
  have heq_lp : 𝓕 (hmem.toLp _) = hshift_mem.toLp _ := by
    refine lp_eq_of_inner_schwartz fun φ ↦ ?_
    have hlhs : ⟪𝓕 (hmem.toLp _), φ.toLp 2 volume⟫_ℂ =
        ⟪hmem.toLp _, (𝓕⁻ φ).toLp 2 volume⟫_ℂ := by
      have h := Lp.inner_fourier_eq (hmem.toLp _) (𝓕⁻ (φ.toLp 2 volume))
      rw [fourier_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq] at h
      exact h
    rw [hlhs, L2.inner_def]
    have h1 : ∫ x : ℝᵈ, ⟪(hmem.toLp _ : ℝᵈ → ℂ) x, ((𝓕⁻ φ).toLp 2 volume : ℝᵈ → ℂ) x⟫_ℂ =
        ∫ x : ℝᵈ, starRingEnd ℂ ((g : ℝᵈ → ℂ) x) *
          ((Real.fourierChar (⟪m, x⟫_ℝ) : ℂ) * (𝓕⁻ φ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem, (𝓕⁻ φ).coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, map_mul, AddChar.map_neg_eq_inv,
        Circle.coe_inv_eq_conj, Complex.conj_conj]
      ring
    rw [h1]
    have hφm_mem : MemLp (fun ξ : ℝᵈ ↦ φ (ξ - m)) 2 volume :=
      (φ.memLp 2 volume).comp_measurePreserving (MeasureTheory.measurePreserving_sub_right volume m)
    let φm : Lp ℂ 2 (volume : Measure ℝᵈ) := hφm_mem.toLp (fun ξ ↦ φ (ξ - m))
    have hφm_int : Integrable (φm : ℝᵈ → ℂ) volume :=
      ((MeasureTheory.measurePreserving_sub_right volume m).integrable_comp_of_integrable
        φ.integrable).congr (MemLp.coeFn_toLp hφm_mem).symm
    have hFφm : ((𝓕⁻ φm : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun x ↦ (Real.fourierChar (⟪m, x⟫_ℝ) : ℂ) * (𝓕⁻ φ) x := by
      have hint_F : Integrable ((𝓕 (𝓕⁻ φm) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume := by
        rw [fourier_fourierInv_eq]; exact hφm_int
      filter_upwards [ae_eq_fourierInv_of_integrable_fourier (𝓕⁻ φm) hint_F] with x hx
      rw [hx, fourier_fourierInv_eq, Real.fourierInv_eq]
      have h2 : ∫ ξ : ℝᵈ, (Real.fourierChar (⟪ξ, x⟫_ℝ)) • (φm : ℝᵈ → ℂ) ξ =
          ∫ ξ : ℝᵈ, (Real.fourierChar (⟪ξ, x⟫_ℝ)) • φ (ξ - m) := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hφm_mem] with ξ hξ; rw [hξ]
      rw [h2]
      have hadd := integral_add_right_eq_self (μ := (volume : Measure ℝᵈ))
        (fun ξ : ℝᵈ ↦ (Real.fourierChar (⟪ξ, x⟫_ℝ)) • φ (ξ - m)) m
      rw [← hadd, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp only [add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul,
        Circle.smul_def, smul_eq_mul]
      push_cast; ring
    have h2 : (∫ x : ℝᵈ, starRingEnd ℂ ((g : ℝᵈ → ℂ) x) *
        ((Real.fourierChar (⟪m, x⟫_ℝ) : ℂ) * (𝓕⁻ φ) x)) = ⟪g, 𝓕⁻ φm⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hFφm] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    rw [h2, ← Lp.inner_fourier_eq g (𝓕⁻ φm), fourier_fourierInv_eq, L2.inner_def, L2.inner_def]
    have h3 : ∫ ξ : ℝᵈ, ⟪((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ, (φm : ℝᵈ → ℂ) ξ⟫_ℂ =
        ∫ ξ : ℝᵈ, starRingEnd ℂ (((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
          φ (ξ - m) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hφm_mem] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_comm]
    rw [h3]
    have hadd := integral_add_right_eq_self (μ := (volume : Measure ℝᵈ))
      (fun ξ : ℝᵈ ↦
        starRingEnd ℂ (((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) * φ (ξ - m)) m
    rw [← hadd]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hshift_mem, φ.coeFn_toLp 2 volume] with ζ hζ1 hζ2
    rw [hζ1, hζ2, add_sub_cancel_right, RCLike.inner_apply, mul_comm]
  rw [heq_lp]
  exact MemLp.coeFn_toLp hshift_mem

/-- Fourier transform of multiplication by a Schwartz function on `L²(ℝᵈ)`:
`𝓕 (φ · h) ξ =ᵐ ∫ ζ, (𝓕 φ) (ξ - ζ) * (𝓕 h) ζ`. -/
theorem fourier_mul_schwartz_ae (φ : 𝓢(ℝᵈ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝᵈ)) :
    ∃ hmem : MemLp (fun x : ℝᵈ ↦ φ x * (h : ℝᵈ → ℂ) x) 2 volume,
      ((𝓕 (hmem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ξ : ℝᵈ ↦ ∫ ζ : ℝᵈ, (𝓕 φ) (ξ - ζ) *
          ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ := by
  obtain ⟨Cφ, _hCφ_pos, hCφ⟩ := φ.decay 0 0
  have hCφ_bd : ∀ x : ℝᵈ, ‖φ x‖ ≤ Cφ := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero] using hCφ x
  have hmem : MemLp (fun x : ℝᵈ ↦ φ x * (h : ℝᵈ → ℂ) x) 2 volume := by
    refine ((Lp.memLp h).norm.const_mul Cφ).mono'
      (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hCφ_bd x) (norm_nonneg _)
  refine ⟨hmem, ?_⟩
  let convF : ℝᵈ → ℂ := fun ξ ↦ ∫ ζ : ℝᵈ, (𝓕 φ) (ξ - ζ) *
    ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ
  have hconvF_eq : convF = fun ξ ↦ ∫ η : ℝᵈ, (𝓕 φ) η *
      ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η) := by
    ext ξ
    dsimp only [convF]
    have hsub := integral_sub_left_eq_self
      (fun ζ : ℝᵈ ↦ (𝓕 φ) (ξ - ζ) *
        ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) volume ξ
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    simp
  have hconvF_mem : MemLp convF 2 volume := by
    rw [hconvF_eq]
    exact memLp_conv_L1_L2 (𝓕 φ).integrable (Lp.memLp (𝓕 h))
  have heq : 𝓕 (hmem.toLp _) = hconvF_mem.toLp convF := by
    refine lp_eq_of_inner_schwartz fun χ ↦ ?_
    have hlhs : ⟪𝓕 (hmem.toLp _), χ.toLp 2 volume⟫_ℂ =
        ⟪hmem.toLp _, (𝓕⁻ χ).toLp 2 volume⟫_ℂ := by
      have h1 := Lp.inner_fourier_eq (hmem.toLp _) (𝓕⁻ (χ.toLp 2 volume))
      rw [fourier_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq] at h1
      exact h1
    rw [hlhs, L2.inner_def]
    have h1 : ∫ x : ℝᵈ, ⟪(hmem.toLp _ : ℝᵈ → ℂ) x, ((𝓕⁻ χ).toLp 2 volume : ℝᵈ → ℂ) x⟫_ℂ =
        ∫ x : ℝᵈ, starRingEnd ℂ (φ x) * (starRingEnd ℂ ((h : ℝᵈ → ℂ) x) * (𝓕⁻ χ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem, (𝓕⁻ χ).coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, map_mul]; ring
    rw [h1]
    have hφ_rep : ∀ x : ℝᵈ,
        starRingEnd ℂ (φ x) =
          ∫ η : ℝᵈ, (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * starRingEnd ℂ ((𝓕 φ) η) := by
      intro x
      have hinv : φ x = 𝓕⁻ (⇑(𝓕 φ : 𝓢(ℝᵈ, ℂ))) x := by
        rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
      rw [hinv, Real.fourierInv_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, map_mul, real_inner_comm]
      congr 1
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    have hpush : ∀ x : ℝᵈ,
        starRingEnd ℂ (φ x) * (starRingEnd ℂ ((h : ℝᵈ → ℂ) x) * (𝓕⁻ χ) x) =
          ∫ η : ℝᵈ, starRingEnd ℂ ((𝓕 φ) η) *
            (starRingEnd ℂ ((h : ℝᵈ → ℂ) x) *
              ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * (𝓕⁻ χ) x)) := by
      intro x
      rw [hφ_rep x, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_); ring
    simp_rw [hpush]
    have hjoint : Integrable (fun p : ℝᵈ × ℝᵈ ↦
        starRingEnd ℂ ((𝓕 φ) p.2) *
          (starRingEnd ℂ ((h : ℝᵈ → ℂ) p.1) *
            ((Real.fourierChar (-⟪p.1, p.2⟫_ℝ) : ℂ) * (𝓕⁻ χ) p.1)))
        (volume.prod volume) := by
      have hint_x : Integrable
          (fun x : ℝᵈ ↦ ‖(h : ℝᵈ → ℂ) x‖ * ‖(𝓕⁻ χ) x‖) volume :=
        (Lp.memLp h).norm.integrable_mul ((𝓕⁻ χ).memLp 2 volume).norm
      have hprod := hint_x.mul_prod ((𝓕 φ).integrable (μ := (volume : Measure ℝᵈ))).norm
      refine hprod.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · have h1m : AEStronglyMeasurable
            (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ ((𝓕 φ) p.2)) (volume.prod volume) :=
          (Complex.continuous_conj.comp ((𝓕 φ).continuous.comp continuous_snd)).aestronglyMeasurable
        have h2m : AEStronglyMeasurable
            (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ ((h : ℝᵈ → ℂ) p.1)) (volume.prod volume) :=
          Complex.continuous_conj.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)
        have h3m : AEStronglyMeasurable
            (fun p : ℝᵈ × ℝᵈ ↦ (Real.fourierChar (-⟪p.1, p.2⟫_ℝ) : ℂ) * (𝓕⁻ χ) p.1)
            (volume.prod volume) :=
          ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_inner.neg)).mul
            ((𝓕⁻ χ).continuous.comp continuous_fst)).aestronglyMeasurable
        exact h1m.mul (h2m.mul h3m)
      · exact le_of_eq (by simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]; ring)
    rw [MeasureTheory.integral_integral_swap hjoint]
    have hinner_η : ∀ η : ℝᵈ,
        (∫ x : ℝᵈ, starRingEnd ℂ ((𝓕 φ) η) *
          (starRingEnd ℂ ((h : ℝᵈ → ℂ) x) *
            ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * (𝓕⁻ χ) x))) =
          starRingEnd ℂ ((𝓕 φ) η) *
            ∫ ζ : ℝᵈ, starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) *
              χ (ζ + η) := by
      intro η
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hχη_mem : MemLp (fun ζ : ℝᵈ ↦ χ (ζ + η)) 2 volume :=
        (χ.memLp 2 volume).comp_measurePreserving
          (MeasureTheory.measurePreserving_add_right volume η)
      let χη : Lp ℂ 2 (volume : Measure ℝᵈ) := hχη_mem.toLp (fun ζ ↦ χ (ζ + η))
      have hχη_int : Integrable (χη : ℝᵈ → ℂ) volume :=
        ((MeasureTheory.measurePreserving_add_right volume η).integrable_comp_of_integrable
          χ.integrable).congr (MemLp.coeFn_toLp hχη_mem).symm
      have hFχη : ((𝓕⁻ χη : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
          fun x ↦ (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * (𝓕⁻ χ) x := by
        have hint_F : Integrable ((𝓕 (𝓕⁻ χη) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume := by
          rw [fourier_fourierInv_eq]; exact hχη_int
        filter_upwards [ae_eq_fourierInv_of_integrable_fourier (𝓕⁻ χη) hint_F] with x hx
        rw [hx, fourier_fourierInv_eq, Real.fourierInv_eq]
        have h2 : ∫ ζ : ℝᵈ, (Real.fourierChar (⟪ζ, x⟫_ℝ)) • (χη : ℝᵈ → ℂ) ζ =
            ∫ ζ : ℝᵈ, (Real.fourierChar (⟪ζ, x⟫_ℝ)) • χ (ζ + η) := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hχη_mem] with ζ hζ; rw [hζ]
        rw [h2]
        have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝᵈ))
          (fun ζ : ℝᵈ ↦ (Real.fourierChar (⟪ζ, x⟫_ℝ)) • χ (ζ + η)) η
        rw [← hsub, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [sub_add_cancel, inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul,
          Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, real_inner_comm η x]
        push_cast; ring
      have h2 : (∫ x : ℝᵈ, starRingEnd ℂ ((h : ℝᵈ → ℂ) x) *
          ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * (𝓕⁻ χ) x)) = ⟪h, 𝓕⁻ χη⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hFχη] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
      rw [h2, ← Lp.inner_fourier_eq h (𝓕⁻ χη), fourier_fourierInv_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hχη_mem] with ζ hζ
      rw [hζ, RCLike.inner_apply, mul_comm]
    simp_rw [hinner_η]
    have hshift_in : ∀ η : ℝᵈ,
        starRingEnd ℂ ((𝓕 φ) η) *
          (∫ ζ : ℝᵈ, starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) *
            χ (ζ + η)) =
        ∫ ξ : ℝᵈ, starRingEnd ℂ ((𝓕 φ) η *
            ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) * χ ξ := by
      intro η
      have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝᵈ))
        (fun ζ : ℝᵈ ↦
          starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) * χ (ζ + η)) η
      rw [← hsub, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp [map_mul, mul_assoc]
    simp_rw [hshift_in]
    have hjoint2 : Integrable (fun p : ℝᵈ × ℝᵈ ↦
        starRingEnd ℂ ((𝓕 φ) p.1 *
          ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (p.2 - p.1)) * χ p.2)
        (volume.prod volume) := by
      have hmp_sub := measurePreserving_sub_prod (volume : Measure ℝᵈ) (volume : Measure ℝᵈ)
      have hmp_sw := hmp_sub.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume))
      have hmeas_Fh : AEStronglyMeasurable
          (fun p : ℝᵈ × ℝᵈ ↦ ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (p.2 - p.1))
          (volume.prod volume) :=
        (Lp.aestronglyMeasurable (𝓕 h)).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp hmp_sw.quasiMeasurePreserving)
      have hmeas : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦
          starRingEnd ℂ ((𝓕 φ) p.1 *
            ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (p.2 - p.1)) * χ p.2)
          (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (((𝓕 φ).continuous.comp continuous_fst).aestronglyMeasurable.mul hmeas_Fh)).mul
            (χ.continuous.comp continuous_snd).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun η ↦ ?_, ?_⟩
      · have hFh_sh : MemLp
            (fun ξ : ℝᵈ ↦ ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) 2 volume :=
          (Lp.memLp (𝓕 h)).comp_measurePreserving
            (MeasureTheory.measurePreserving_sub_right volume η)
        refine ((hFh_sh.integrable_mul (χ.memLp 2 volume)).norm.const_mul
          ‖(𝓕 φ) η‖).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
        · exact (Complex.continuous_conj.comp_aestronglyMeasurable
            ((aestronglyMeasurable_const (b := (𝓕 φ) η)).mul hFh_sh.aestronglyMeasurable)).mul
            χ.continuous.aestronglyMeasurable
        · simp only [Pi.mul_apply, norm_mul, Complex.norm_conj, mul_assoc]
          exact le_rfl
      · have hbd : ∀ η : ℝᵈ,
            ∫ ξ : ℝᵈ, ‖starRingEnd ℂ ((𝓕 φ) η *
                ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) * χ ξ‖ ≤
              (‖𝓕 h‖ * ‖χ.toLp 2 volume‖) * ‖(𝓕 φ) η‖ := by
          intro η
          have hFh_sh : MemLp
              (fun ξ : ℝᵈ ↦ ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) 2 volume :=
            (Lp.memLp (𝓕 h)).comp_measurePreserving
              (MeasureTheory.measurePreserving_sub_right volume η)
          have hpt : (fun ξ : ℝᵈ ↦ ‖starRingEnd ℂ ((𝓕 φ) η *
              ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) * χ ξ‖) =
              fun ξ ↦ ‖(𝓕 φ) η‖ *
                (‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)‖ * ‖χ ξ‖) := by
            ext ξ; simp only [norm_mul, Complex.norm_conj, mul_assoc]
          rw [hpt, MeasureTheory.integral_const_mul]
          let uη : Lp ℂ 2 (volume : Measure ℝᵈ) := hFh_sh.toLp _
          have huη_norm : ‖uη‖ = ‖𝓕 h‖ := by
            have hsq : ‖uη‖ ^ 2 = ‖𝓕 h‖ ^ 2 := by
              rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
              have hp : (fun ξ : ℝᵈ ↦ ‖(uη : ℝᵈ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
                  fun ξ ↦ ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)‖ ^ 2 := by
                filter_upwards [MemLp.coeFn_toLp hFh_sh] with ξ hξ; rw [hξ]
              rw [integral_congr_ae hp]
              exact integral_sub_right_eq_self (μ := (volume : Measure ℝᵈ))
                (fun z : ℝᵈ ↦ ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) z‖ ^ 2) η
            nlinarith [norm_nonneg uη, norm_nonneg (𝓕 h)]
          have hcs : ∫ ξ : ℝᵈ,
              ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)‖ * ‖χ ξ‖ ≤
              ‖uη‖ * ‖χ.toLp 2 volume‖ := by
            have h2 : ∫ ξ : ℝᵈ,
                ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)‖ * ‖χ ξ‖ =
                ∫ ξ : ℝᵈ, ‖(uη : ℝᵈ → ℂ) ξ‖ * ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖ := by
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp hFh_sh, χ.coeFn_toLp 2 volume] with ξ h1 h2
              rw [h1, h2]
            rw [h2]
            have hA := integrable_norm_sq_of_memLp (Lp.memLp uη)
            have hB := integrable_norm_sq_of_memLp (Lp.memLp (χ.toLp 2 volume))
            have hAB : Integrable
                (fun ξ : ℝᵈ ↦ ‖(uη : ℝᵈ → ℂ) ξ‖ * ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖) volume :=
              (Lp.memLp uη).norm.integrable_mul (Lp.memLp (χ.toLp 2 volume)).norm
            by_cases hA0 : ‖uη‖ = 0
            · have hz : uη = 0 := norm_eq_zero.mp hA0
              have h0 : (fun ξ : ℝᵈ ↦ ‖(uη : ℝᵈ → ℂ) ξ‖ *
                  ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
                filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ)] with ξ hξ
                rw [hz, hξ]; simp
              rw [integral_congr_ae h0, integral_zero, hA0, zero_mul]
            · by_cases hχ0 : ‖χ.toLp 2 volume‖ = 0
              · have hz : χ.toLp 2 volume = 0 := norm_eq_zero.mp hχ0
                have h0 : (fun ξ : ℝᵈ ↦ ‖(uη : ℝᵈ → ℂ) ξ‖ *
                    ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
                  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ)] with ξ hξ
                  rw [hz, hξ]; simp
                rw [integral_congr_ae h0, integral_zero, hχ0, mul_zero]
              · have hA_pos : 0 < ‖uη‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
                have hχ_pos : 0 < ‖χ.toLp 2 volume‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hχ0)
                let t : ℝ := ‖χ.toLp 2 volume‖ / ‖uη‖
                have ht_pos : 0 < t := div_pos hχ_pos hA_pos
                have hnn : 0 ≤ ∫ ξ : ℝᵈ,
                    (t * ‖(uη : ℝᵈ → ℂ) ξ‖ - ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖) ^ 2 :=
                  integral_nonneg fun _ ↦ sq_nonneg _
                have hexp : (fun ξ : ℝᵈ ↦
                    (t * ‖(uη : ℝᵈ → ℂ) ξ‖ - ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖) ^ 2) =
                    fun ξ ↦ (t ^ 2 * ‖(uη : ℝᵈ → ℂ) ξ‖ ^ 2 -
                      (2 * t) * (‖(uη : ℝᵈ → ℂ) ξ‖ * ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖)) +
                      ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖ ^ 2 := by
                  ext ξ; ring
                have hint12 : Integrable (fun ξ : ℝᵈ ↦ t ^ 2 * ‖(uη : ℝᵈ → ℂ) ξ‖ ^ 2 -
                    (2 * t) * (‖(uη : ℝᵈ → ℂ) ξ‖ * ‖(χ.toLp 2 volume : ℝᵈ → ℂ) ξ‖)) volume :=
                  (hA.const_mul (t ^ 2)).sub (hAB.const_mul (2 * t))
                rw [hexp, MeasureTheory.integral_add hint12 hB,
                  MeasureTheory.integral_sub (hA.const_mul (t ^ 2)) (hAB.const_mul (2 * t)),
                  MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  ← lp_norm_sq_eq_integral uη, ← lp_norm_sq_eq_integral (χ.toLp 2 volume)] at hnn
                have halg : t ^ 2 * ‖uη‖ ^ 2 + ‖χ.toLp 2 volume‖ ^ 2 =
                    2 * t * (‖uη‖ * ‖χ.toLp 2 volume‖) := by
                  dsimp only [t]; field_simp [hA_pos.ne']; ring
                nlinarith
          rw [huη_norm] at hcs
          calc ‖(𝓕 φ) η‖ * ∫ ξ : ℝᵈ,
                ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)‖ * ‖χ ξ‖
              ≤ ‖(𝓕 φ) η‖ * (‖𝓕 h‖ * ‖χ.toLp 2 volume‖) :=
                mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
            _ = (‖𝓕 h‖ * ‖χ.toLp 2 volume‖) * ‖(𝓕 φ) η‖ := mul_comm _ _
        refine ((𝓕 φ).integrable.norm.const_mul (‖𝓕 h‖ * ‖χ.toLp 2 volume‖)).mono'
          hmeas.norm.integral_prod_right' (Eventually.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hbd η
    rw [MeasureTheory.integral_integral_swap hjoint2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hconvF_mem, χ.coeFn_toLp 2 volume] with ξ hξ1 hξ2
    rw [hξ1, hξ2, RCLike.inner_apply, mul_comm]
    change (∫ η : ℝᵈ, starRingEnd ℂ ((𝓕 φ) η *
        ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ξ - η)) * χ ξ) =
      starRingEnd ℂ (convF ξ) * χ ξ
    rw [MeasureTheory.integral_mul_const, integral_conj, hconvF_eq]
  rw [heq]
  exact MemLp.coeFn_toLp hconvF_mem

/-- `L²(ℝᵈ)` dilation isometry and its Fourier transform: for `R > 0`,
`g(x) := R^(d/2) * h(R • x)` satisfies `‖g‖ = ‖h‖`, `‖1_A g‖₂ = ‖1_{R • A} h‖₂`, and
`𝓕 g ξ =ᵐ R^(-d/2) * (𝓕 h)(R⁻¹ • ξ)`. -/
theorem lp_dilation_fourier {R : ℝ} (hR : 0 < R) (h : Lp ℂ 2 (volume : Measure ℝᵈ)) :
    ∃ hmem : MemLp (fun x : ℝᵈ ↦ (Real.sqrt (R ^ d) : ℂ) * (h : ℝᵈ → ℂ) (R • x)) 2 volume,
      let g : Lp ℂ 2 (volume : Measure ℝᵈ) := hmem.toLp _
      ‖g‖ = ‖h‖ ∧
      (∀ A : Set ℝᵈ, MeasurableSet A →
        (eLpNorm (A.indicator (g : ℝᵈ → ℂ)) 2 volume).toReal =
          (eLpNorm ((R • A).indicator (h : ℝᵈ → ℂ)) 2 volume).toReal) ∧
      ((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ξ : ℝᵈ ↦ ((Real.sqrt (R ^ d))⁻¹ : ℂ) *
          ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ) := by
  have hRd_pos : 0 < R ^ d := pow_pos hR d
  have hsqR_pos : 0 < Real.sqrt (R ^ d) := Real.sqrt_pos.mpr hRd_pos
  have hqmp : ∀ {r : ℝ}, r ≠ 0 →
      QuasiMeasurePreserving (fun x : ℝᵈ ↦ r • x) volume volume := by
    intro r hr
    refine ⟨(measurable_const_smul r).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure ℝᵈ) hr]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hmeas_g : AEStronglyMeasurable
      (fun x : ℝᵈ ↦ (Real.sqrt (R ^ d) : ℂ) * (h : ℝᵈ → ℂ) (R • x)) volume :=
    aestronglyMeasurable_const.mul
      ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving (hqmp hR.ne'))
  have hint_comp : ∀ {φ : ℝᵈ → ℝ} (hφ : Integrable φ volume) {r : ℝ} (hr : 0 < r),
      Integrable (fun x : ℝᵈ ↦ φ (r • x)) volume ∧
        ∫ x : ℝᵈ, φ (r • x) = (r ^ d)⁻¹ * ∫ x : ℝᵈ, φ x := by
    intro φ hφ r hr
    have h1 : Integrable (fun x : ℝᵈ ↦ φ (r • x)) volume :=
      (MeasureTheory.integrable_comp_smul_iff volume φ hr.ne').mpr hφ
    have h2 : ∫ x : ℝᵈ, φ (r • x) = (r ^ d)⁻¹ * ∫ x : ℝᵈ, φ x := by
      rw [Measure.integral_comp_smul_of_nonneg volume φ r (hR := hr.le),
        finrank_euclideanSpace_fin, smul_eq_mul]
    exact ⟨h1, h2⟩
  have hmem : MemLp (fun x : ℝᵈ ↦ (Real.sqrt (R ^ d) : ℂ) * (h : ℝᵈ → ℂ) (R • x)) 2 volume := by
    rw [← memLp_norm_iff hmeas_g]
    refine (memLp_two_iff_integrable_sq hmeas_g.norm).mpr ?_
    have hsq_eq : (fun x : ℝᵈ ↦ ‖(Real.sqrt (R ^ d) : ℂ) * (h : ℝᵈ → ℂ) (R • x)‖ ^ 2) =
        fun x ↦ R ^ d * ‖(h : ℝᵈ → ℂ) (R • x)‖ ^ 2 := by
      ext x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqR_pos.le, mul_pow,
        Real.sq_sqrt hRd_pos.le]
    rw [hsq_eq]
    exact (hint_comp (integrable_norm_sq_of_memLp (Lp.memLp h)) hR).1.const_mul (R ^ d)
  refine ⟨hmem, ?_, ?_, ?_⟩
  · -- Norm isometry `‖g‖ = ‖h‖`
    let g : Lp ℂ 2 (volume : Measure ℝᵈ) := hmem.toLp _
    have hsq : ‖g‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral g, lp_norm_sq_eq_integral h]
      have hpt : (fun x : ℝᵈ ↦ ‖(g : ℝᵈ → ℂ) x‖ ^ 2) =ᵐ[volume]
          fun x ↦ R ^ d * ‖(h : ℝᵈ → ℂ) (R • x)‖ ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp hmem] with x hx
        rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqR_pos.le, mul_pow,
          Real.sq_sqrt hRd_pos.le]
      rw [integral_congr_ae hpt, MeasureTheory.integral_const_mul,
        (hint_comp (integrable_norm_sq_of_memLp (Lp.memLp h)) hR).2]
      field_simp [hRd_pos.ne']
    nlinarith [norm_nonneg g, norm_nonneg h]
  · -- Indicator norm identity `‖1_A g‖₂ = ‖1_{R • A} h‖₂`
    intro A hA
    let g : Lp ℂ 2 (volume : Measure ℝᵈ) := hmem.toLp _
    have hRA_meas : MeasurableSet (R • A) := by
      have hpre : R • A = (fun x : ℝᵈ ↦ R⁻¹ • x) ⁻¹' A := by
        ext x; simp only [Set.mem_smul_set, Set.mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩; rwa [inv_smul_smul₀ hR.ne']
        · intro hx; exact ⟨R⁻¹ • x, hx, smul_inv_smul₀ hR.ne' x⟩
      rw [hpre]; exact measurable_const_smul R⁻¹ hA
    have hAg_mem : MemLp (A.indicator (g : ℝᵈ → ℂ)) 2 volume :=
      (Lp.memLp g).indicator hA.nullMeasurableSet
    have hRAh_mem : MemLp ((R • A).indicator (h : ℝᵈ → ℂ)) 2 volume :=
      (Lp.memLp h).indicator hRA_meas.nullMeasurableSet
    have hsq : (eLpNorm (A.indicator (g : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 =
        (eLpNorm ((R • A).indicator (h : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 := by
      rw [eLpNorm_toReal_sq_eq_integral hAg_mem, eLpNorm_toReal_sq_eq_integral hRAh_mem]
      have hpt : (fun x : ℝᵈ ↦ ‖A.indicator (g : ℝᵈ → ℂ) x‖ ^ 2) =ᵐ[volume]
          fun x ↦ R ^ d * ‖(R • A).indicator (h : ℝᵈ → ℂ) (R • x)‖ ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp hmem] with x hx
        by_cases hxA : x ∈ A
        · have hRx : R • x ∈ R • A := Set.smul_mem_smul_set hxA
          simp only [g, Set.indicator_of_mem hxA, Set.indicator_of_mem hRx, hx, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hsqR_pos.le, mul_pow, Real.sq_sqrt hRd_pos.le]
        · have hRx : R • x ∉ R • A := by
            rintro ⟨a, ha, heq⟩
            exact hxA ((smul_right_injective ℝᵈ hR.ne' heq) ▸ ha)
          simp [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hRx]
      rw [integral_congr_ae hpt, MeasureTheory.integral_const_mul,
        (hint_comp (integrable_norm_sq_of_memLp hRAh_mem) hR).2]
      field_simp [hRd_pos.ne']
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (A.indicator (g : ℝᵈ → ℂ)) 2 volume),
      ENNReal.toReal_nonneg (a := eLpNorm ((R • A).indicator (h : ℝᵈ → ℂ)) 2 volume)]
  · -- Fourier transform identity `𝓕 g ξ =ᵐ R^(-d/2) * (𝓕 h)(R⁻¹ • ξ)`
    let g : Lp ℂ 2 (volume : Measure ℝᵈ) := hmem.toLp _
    have hF_meas : AEStronglyMeasurable
        (fun ξ : ℝᵈ ↦ ((Real.sqrt (R ^ d))⁻¹ : ℂ) *
          ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ)) volume :=
      aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable (𝓕 h)).comp_quasiMeasurePreserving
          (hqmp (inv_ne_zero hR.ne')))
    have hF_mem : MemLp (fun ξ : ℝᵈ ↦ ((Real.sqrt (R ^ d))⁻¹ : ℂ) *
        ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ)) 2 volume := by
      rw [← memLp_norm_iff hF_meas]
      refine (memLp_two_iff_integrable_sq hF_meas.norm).mpr ?_
      have hsq_eq : (fun ξ : ℝᵈ ↦ ‖((Real.sqrt (R ^ d))⁻¹ : ℂ) *
          ((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ)‖ ^ 2) =
          fun ξ ↦ (R ^ d)⁻¹ *
            ‖((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ)‖ ^ 2 := by
        ext ξ
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqR_pos.le,
          mul_pow, inv_pow, Real.sq_sqrt hRd_pos.le]
      rw [hsq_eq]
      exact (hint_comp (integrable_norm_sq_of_memLp (Lp.memLp (𝓕 h)))
        (inv_pos.mpr hR)).1.const_mul (R ^ d)⁻¹
    have heq : 𝓕 g = hF_mem.toLp _ := by
      refine lp_eq_of_inner_schwartz fun χ ↦ ?_
      have hlhs : ⟪𝓕 g, χ.toLp 2 volume⟫_ℂ = ⟪g, (𝓕⁻ χ).toLp 2 volume⟫_ℂ := by
        have h1 := Lp.inner_fourier_eq g (𝓕⁻ (χ.toLp 2 volume))
        rw [fourier_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq] at h1
        exact h1
      rw [hlhs, L2.inner_def]
      have h1 : ∫ x : ℝᵈ, ⟪(g : ℝᵈ → ℂ) x, ((𝓕⁻ χ).toLp 2 volume : ℝᵈ → ℂ) x⟫_ℂ =
          (Real.sqrt (R ^ d) : ℂ) * ∫ x : ℝᵈ,
            starRingEnd ℂ ((h : ℝᵈ → ℂ) (R • x)) * (𝓕⁻ χ) x := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hmem, (𝓕⁻ χ).coeFn_toLp 2 volume] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
      rw [h1]
      have hch1 : ∫ x : ℝᵈ, starRingEnd ℂ ((h : ℝᵈ → ℂ) (R • x)) * (𝓕⁻ χ) x =
          ((R ^ d : ℝ)⁻¹ : ℂ) * ∫ u : ℝᵈ,
            starRingEnd ℂ ((h : ℝᵈ → ℂ) u) * (𝓕⁻ χ) (R⁻¹ • u) := by
        have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝᵈ)
          (fun u : ℝᵈ ↦ starRingEnd ℂ ((h : ℝᵈ → ℂ) u) * (𝓕⁻ χ) (R⁻¹ • u)) R
          (hR := hR.le)
        rw [finrank_euclideanSpace_fin] at hcomp
        have heq_f : (fun x : ℝᵈ ↦ starRingEnd ℂ ((h : ℝᵈ → ℂ) (R • x)) * (𝓕⁻ χ) x) =
            fun x ↦ starRingEnd ℂ ((h : ℝᵈ → ℂ) (R • x)) * (𝓕⁻ χ) (R⁻¹ • (R • x)) := by
          ext x; rw [inv_smul_smul₀ hR.ne']
        rw [heq_f, hcomp, Complex.real_smul, Complex.ofReal_inv]
      rw [hch1]
      have hχR_mem : MemLp (fun ξ : ℝᵈ ↦ χ (R • ξ)) 2 volume := by
        have hm : AEStronglyMeasurable (fun ξ : ℝᵈ ↦ χ (R • ξ)) volume :=
          (χ.continuous.comp (continuous_const_smul R)).aestronglyMeasurable
        rw [← memLp_norm_iff hm]
        refine (memLp_two_iff_integrable_sq hm.norm).mpr ?_
        exact (hint_comp (integrable_norm_sq_of_memLp (χ.memLp 2 volume)) hR).1
      let χR : Lp ℂ 2 (volume : Measure ℝᵈ) := hχR_mem.toLp (fun ξ ↦ χ (R • ξ))
      have hχR_int : Integrable (χR : ℝᵈ → ℂ) volume :=
        ((MeasureTheory.integrable_comp_smul_iff volume (χ : ℝᵈ → ℂ) hR.ne').mpr
          χ.integrable).congr (MemLp.coeFn_toLp hχR_mem).symm
      have hFχR : ((𝓕⁻ χR : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
          fun u ↦ ((R ^ d : ℝ)⁻¹ : ℂ) * (𝓕⁻ χ) (R⁻¹ • u) := by
        have hint_F : Integrable ((𝓕 (𝓕⁻ χR) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume := by
          rw [fourier_fourierInv_eq]; exact hχR_int
        filter_upwards [ae_eq_fourierInv_of_integrable_fourier (𝓕⁻ χR) hint_F] with u hu
        rw [hu, fourier_fourierInv_eq, Real.fourierInv_eq]
        have h2 : ∫ ξ : ℝᵈ, (Real.fourierChar (⟪ξ, u⟫_ℝ)) • (χR : ℝᵈ → ℂ) ξ =
            ∫ ξ : ℝᵈ, (Real.fourierChar (⟪ξ, u⟫_ℝ)) • χ (R • ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hχR_mem] with ξ hξ; rw [hξ]
        rw [h2]
        have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝᵈ)
          (fun ζ : ℝᵈ ↦ (Real.fourierChar (⟪ζ, R⁻¹ • u⟫_ℝ)) • χ ζ) R (hR := hR.le)
        rw [finrank_euclideanSpace_fin] at hcomp
        have heq_i : (fun ξ : ℝᵈ ↦ (Real.fourierChar (⟪ξ, u⟫_ℝ)) • χ (R • ξ)) =
            fun ξ ↦ (Real.fourierChar (⟪R • ξ, R⁻¹ • u⟫_ℝ)) • χ (R • ξ) := by
          ext ξ
          congr 2
          rw [inner_smul_left, inner_smul_right]
          simp only [conj_trivial]
          field_simp [hR.ne']
        rw [heq_i, hcomp, Complex.real_smul, Complex.ofReal_inv,
          SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      have hinner_u : ((R ^ d : ℝ)⁻¹ : ℂ) *
            ∫ u : ℝᵈ, starRingEnd ℂ ((h : ℝᵈ → ℂ) u) * (𝓕⁻ χ) (R⁻¹ • u) =
          ⟪h, 𝓕⁻ χR⟫_ℂ := by
        rw [← MeasureTheory.integral_const_mul, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hFχR] with u hu
        rw [hu, RCLike.inner_apply]; ring
      rw [hinner_u, ← Lp.inner_fourier_eq h (𝓕⁻ χR), fourier_fourierInv_eq, L2.inner_def]
      have h2 : ∫ ξ : ℝᵈ, ⟪((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ, (χR : ℝᵈ → ℂ) ξ⟫_ℂ =
          ∫ ξ : ℝᵈ, starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
            χ (R • ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hχR_mem] with ξ hξ
        rw [hξ, RCLike.inner_apply, mul_comm]
      rw [h2]
      have hch2 : ∫ ξ : ℝᵈ, starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) *
            χ (R • ξ) =
          ((R ^ d : ℝ)⁻¹ : ℂ) * ∫ ζ : ℝᵈ,
            starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ζ)) * χ ζ := by
        have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝᵈ)
          (fun ζ : ℝᵈ ↦
            starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ζ)) * χ ζ)
          R (hR := hR.le)
        rw [finrank_euclideanSpace_fin] at hcomp
        have heq_j : (fun ξ : ℝᵈ ↦
            starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ) * χ (R • ξ)) =
            fun ξ ↦
              starRingEnd ℂ (((𝓕 h : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • (R • ξ))) *
                χ (R • ξ) := by
          ext ξ; rw [inv_smul_smul₀ hR.ne']
        rw [heq_j, hcomp, Complex.real_smul, Complex.ofReal_inv]
      rw [hch2, ← mul_assoc]
      have hcoef : (Real.sqrt (R ^ d) : ℂ) * ((R ^ d : ℝ)⁻¹ : ℂ) = ((Real.sqrt (R ^ d))⁻¹ : ℂ) := by
        have hRsq : ((R ^ d : ℝ) : ℂ) = (Real.sqrt (R ^ d) : ℂ) * (Real.sqrt (R ^ d) : ℂ) := by
          exact_mod_cast (Real.mul_self_sqrt hRd_pos.le).symm
        rw [hRsq]
        have hne : (Real.sqrt (R ^ d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqR_pos.ne'
        field_simp [hne]
      rw [hcoef, ← MeasureTheory.integral_const_mul, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hF_mem, χ.coeFn_toLp 2 volume] with ζ hζ1 hζ2
      rw [hζ1, hζ2, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]; ring
    rw [heq]
    exact MemLp.coeFn_toLp hF_mem

/-! ### 3. Single-scale FUP unique continuation (`fup_uqc_of_porousOnLines`) -/

/-- Uniform small-cube lower bound `‖𝓕 ψ ζ‖ ≥ 1 / 2` on `[0, δ₀]^d` for every continuous
compactly supported function `ψ` supported in `closedBall 0 (w / 2)` with `𝓕 ψ 0 = 1` and
polynomial Fourier decay `‖𝓕 ψ ξ‖ ≤ K (1 + ‖ξ‖)^{-2d}`. -/
private lemma damping_small_cube_lower_bound (hd : 1 ≤ d) (K : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ ψ : ℝᵈ → ℂ, Continuous ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ closedBall (0 : ℝᵈ) (w / 2) → 𝓕 ψ 0 = 1 →
        (∀ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ≤ K * ((1 + ‖ξ‖) ^ (2 * d))⁻¹) →
        ∀ ζ ∈ cube (0 : ℝ) δ₀, (1 / 2 : ℝ) ≤ ‖𝓕 ψ ζ‖ := by
  have hdim4 : (Module.finrank ℝ ℝᵈ : ℝ) < ((4 * d : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hint4 : Integrable (fun ξ : ℝᵈ ↦ ((1 + ‖ξ‖) ^ (2 * d))⁻¹ ^ 2) volume := by
    have h1 := integrable_one_add_norm (E := ℝᵈ) (μ := volume) hdim4
    refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖), Real.rpow_natCast, inv_pow, ← pow_mul]
    congr 2; ring
  let I4 : ℝ := ∫ ξ : ℝᵈ, ((1 + ‖ξ‖) ^ (2 * d))⁻¹ ^ 2
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ ↦ sq_nonneg _
  let vol_r : ℝ := volume.real (closedBall (0 : ℝᵈ) (w / 2))
  have hvol_r_nn : 0 ≤ vol_r := ENNReal.toReal_nonneg
  let C_L1 : ℝ := Real.sqrt (vol_r * (K ^ 2 * I4)) + 1
  have hC_L1_pos : 0 < C_L1 := by dsimp only [C_L1]; positivity
  have hψ_L1_bd : ∀ ψ : ℝᵈ → ℂ, Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ closedBall (0 : ℝᵈ) (w / 2) →
      (∀ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ≤ K * ((1 + ‖ξ‖) ^ (2 * d))⁻¹) →
      ∫ y : ℝᵈ, ‖ψ y‖ ≤ C_L1 := by
    intro ψ hψ_cont hψ_cs hψ_supp hψ_dec
    have hψ_mem2 : MemLp ψ 2 volume := hψ_cont.memLp_of_hasCompactSupport hψ_cs
    have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cs
    let ψL2 : Lp ℂ 2 (volume : Measure ℝᵈ) := hψ_mem2.toLp ψ
    have hL2_eq : ∫ y : ℝᵈ, ‖ψ y‖ ^ 2 = ∫ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ^ 2 := by
      have h1 : ∫ y : ℝᵈ, ‖ψ y‖ ^ 2 = ‖ψL2‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral ψL2]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hψ_mem2] with y hy; rw [hy]
      have h2 : ∫ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ^ 2 = ‖𝓕 ψL2‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral (𝓕 ψL2)]
        have hψL2_int : Integrable (ψL2 : ℝᵈ → ℂ) volume :=
          hψ_int.congr (MemLp.coeFn_toLp hψ_mem2).symm
        have hF_ae : ((𝓕 ψL2 : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume] 𝓕 ψ := by
          filter_upwards [ae_eq_fourier_of_integrable ψL2 hψL2_int] with ξ hξ
          rw [hξ, Real.fourier_eq, Real.fourier_eq]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hψ_mem2] with y hy; rw [hy]
        refine integral_congr_ae ?_
        filter_upwards [hF_ae] with ξ hξ; rw [hξ]
      rw [h1, h2, Lp.norm_fourier_eq]
    have hL2_le : ∫ y : ℝᵈ, ‖ψ y‖ ^ 2 ≤ K ^ 2 * I4 := by
      rw [hL2_eq, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hint4.const_mul (K ^ 2)) (Eventually.of_forall fun ξ ↦ ?_)
      calc ‖𝓕 ψ ξ‖ ^ 2 ≤ (K * ((1 + ‖ξ‖) ^ (2 * d))⁻¹) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hψ_dec ξ) 2
        _ = K ^ 2 * ((1 + ‖ξ‖) ^ (2 * d))⁻¹ ^ 2 := mul_pow _ _ _
    let B : Set ℝᵈ := closedBall (0 : ℝᵈ) (w / 2)
    have hB_cpt : IsCompact B := isCompact_closedBall _ _
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_eq : ∫ y : ℝᵈ, ‖ψ y‖ = ∫ y in B, ‖ψ y‖ := by
      rw [← MeasureTheory.integral_indicator hB_meas]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B
      · simp [hy]
      · have hzero : ψ y = 0 := by
          by_contra hne
          exact hy (hψ_supp (subset_tsupport ψ hne))
        simp [hy, hzero]
    have hB_sq : (∫ y in B, ‖ψ y‖) ^ 2 ≤ vol_r * ∫ y in B, ‖ψ y‖ ^ 2 := by
      by_cases hv0 : vol_r = 0
      · have hμ0 : volume B = 0 := by
          have hfin : volume B ≠ ⊤ := hB_cpt.measure_lt_top.ne
          exact (ENNReal.toReal_eq_zero_iff (volume B)).mp hv0 |>.resolve_right hfin
        rw [hv0, zero_mul, MeasureTheory.Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
        norm_num
      · have hv_pos : 0 < vol_r := lt_of_le_of_ne hvol_r_nn (Ne.symm hv0)
        have hint1 : IntegrableOn (fun y : ℝᵈ ↦ ‖ψ y‖) B volume :=
          hψ_cont.norm.continuousOn.integrableOn_compact hB_cpt
        have hint2 : IntegrableOn (fun y : ℝᵈ ↦ ‖ψ y‖ ^ 2) B volume :=
          (hψ_cont.norm.pow 2).continuousOn.integrableOn_compact hB_cpt
        let I1 : ℝ := ∫ y in B, ‖ψ y‖
        let I2 : ℝ := ∫ y in B, ‖ψ y‖ ^ 2
        let c₀ : ℝ := I1 / vol_r
        have hnn : 0 ≤ ∫ y in B, (‖ψ y‖ - c₀) ^ 2 :=
          setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
        have hexp : (fun y : ℝᵈ ↦ (‖ψ y‖ - c₀) ^ 2) =
            fun y ↦ (‖ψ y‖ ^ 2 - (2 * c₀) * ‖ψ y‖) + c₀ ^ 2 := by ext y; ring
        have hint_c : IntegrableOn (fun _ : ℝᵈ ↦ c₀ ^ 2) B volume :=
          integrableOn_const (hs := hB_cpt.measure_lt_top.ne)
        have hint_12 : IntegrableOn (fun y : ℝᵈ ↦ ‖ψ y‖ ^ 2 - (2 * c₀) * ‖ψ y‖) B volume :=
          hint2.sub (hint1.const_mul (2 * c₀))
        rw [hexp, MeasureTheory.integral_add hint_12 hint_c,
          MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * c₀)),
          MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
        have hnn' : 0 ≤ I2 - 2 * c₀ * I1 + vol_r * c₀ ^ 2 := hnn
        have hmul := mul_nonneg hv_pos.le hnn'
        have halg : vol_r * (I2 - 2 * c₀ * I1 + vol_r * c₀ ^ 2) = vol_r * I2 - I1 ^ 2 := by
          dsimp only [c₀]; field_simp [hv_pos.ne']; ring
        change I1 ^ 2 ≤ vol_r * I2
        linarith
    have hB_le_all : ∫ y in B, ‖ψ y‖ ^ 2 ≤ ∫ y : ℝᵈ, ‖ψ y‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral (integrable_norm_sq_of_memLp hψ_mem2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hsq_le : (∫ y : ℝᵈ, ‖ψ y‖) ^ 2 ≤ vol_r * (K ^ 2 * I4) := by
      rw [hB_eq]
      exact hB_sq.trans (mul_le_mul_of_nonneg_left (hB_le_all.trans hL2_le) hvol_r_nn)
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
    dsimp only [C_L1]; linarith
  let L₀ : ℝ := max 1 (2 * Real.pi * (w / 2) * C_L1)
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := by linarith
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  let δ₀ : ℝ := min 1 ((2 * L₀ * Real.sqrt d)⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_lip : δ₀ * Real.sqrt d ≤ (2 * L₀)⁻¹ := by
    have h1 : δ₀ ≤ (2 * L₀ * Real.sqrt d)⁻¹ := min_le_right _ _
    calc δ₀ * Real.sqrt d ≤ (2 * L₀ * Real.sqrt d)⁻¹ * Real.sqrt d :=
          mul_le_mul_of_nonneg_right h1 hsqd_pos.le
      _ = (2 * L₀)⁻¹ := by field_simp [hL₀_pos.ne', hsqd_pos.ne']
  refine ⟨δ₀, hδ₀_pos, hδ₀_le1, fun ψ hψ_cont hψ_cs hψ_supp hψ0 hψ_dec ζ hζ ↦ ?_⟩
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cs
  have hζ_norm : ‖ζ‖ ≤ δ₀ * Real.sqrt d := by
    have hsq : ‖ζ‖ ^ 2 ≤ (δ₀ * Real.sqrt d) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hle : ∀ i : Fin d, ‖ζ.ofLp i‖ ^ 2 ≤ δ₀ ^ 2 := by
        intro i
        have hi : 0 ≤ ζ.ofLp i ∧ ζ.ofLp i ≤ δ₀ := hζ i (mem_univ i)
        rw [Real.norm_eq_abs, sq_abs]; nlinarith
      calc ∑ i : Fin d, ‖ζ.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, δ₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
        _ = (d : ℝ) * δ₀ ^ 2 := by simp [Finset.sum_const]
        _ = δ₀ ^ 2 * (d : ℝ) := mul_comm _ _
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have hdiff : ‖𝓕 ψ ζ - 1‖ ≤ 1 / 2 := by
    rw [← hψ0, Real.fourier_eq, Real.fourier_eq]
    have hint1 : Integrable (fun y : ℝᵈ ↦ (Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y) volume :=
      hψ_int.mono ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable.smul
        hψ_cont.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
          simp [Circle.smul_def, Circle.norm_coe])
    have hint0 : Integrable (fun y : ℝᵈ ↦ (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y)
        volume := by
      simpa using hψ_int
    rw [← MeasureTheory.integral_sub hint1 hint0]
    have hpt : ∀ y : ℝᵈ, ‖(Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
        (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y‖ ≤
        (2 * Real.pi * (w / 2) * ‖ζ‖) * ‖ψ y‖ := by
      intro y
      by_cases hy : y ∈ closedBall (0 : ℝᵈ) (w / 2)
      · have hy_norm : ‖y‖ ≤ w / 2 := by simpa [mem_closedBall, dist_zero_right] using hy
        have hsub : (Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
            (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y =
            ((Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) - 1) * ψ y := by
          simp [Circle.smul_def, sub_mul]
        rw [hsub, norm_mul]
        have hchar := norm_fourierChar_sub_one_le (-⟪y, ζ⟫_ℝ)
        rw [abs_neg] at hchar
        have hcs : |⟪y, ζ⟫_ℝ| ≤ ‖y‖ * ‖ζ‖ := abs_real_inner_le_norm y ζ
        have h1 : ‖(Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) - 1‖ ≤ 2 * Real.pi * (w / 2) * ‖ζ‖ := by
          calc ‖(Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) - 1‖
              ≤ 2 * Real.pi * |⟪y, ζ⟫_ℝ| := hchar
            _ ≤ 2 * Real.pi * (‖y‖ * ‖ζ‖) := by gcongr
            _ ≤ 2 * Real.pi * ((w / 2) * ‖ζ‖) := by gcongr
            _ = 2 * Real.pi * (w / 2) * ‖ζ‖ := by ring
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · have hzero : ψ y = 0 := by
          by_contra hne; exact hy (hψ_supp (subset_tsupport ψ hne))
        simp [hzero]
    have hbound : ‖∫ y : ℝᵈ, ((Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
        (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y)‖ ≤
        (2 * Real.pi * (w / 2) * ‖ζ‖) * ∫ y : ℝᵈ, ‖ψ y‖ := by
      calc ‖∫ y : ℝᵈ, ((Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
            (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y)‖
          ≤ ∫ y : ℝᵈ, ‖(Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
              (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝᵈ, (2 * Real.pi * (w / 2) * ‖ζ‖) * ‖ψ y‖ :=
            MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hψ_int.norm.const_mul _) (Eventually.of_forall hpt)
        _ = (2 * Real.pi * (w / 2) * ‖ζ‖) * ∫ y : ℝᵈ, ‖ψ y‖ :=
            MeasureTheory.integral_const_mul _ _
    have hL1 := hψ_L1_bd ψ hψ_cont hψ_cs hψ_supp hψ_dec
    have hL₀_ge : 2 * Real.pi * (w / 2) * C_L1 ≤ L₀ := le_max_right _ _
    calc ‖∫ y : ℝᵈ, ((Real.fourierChar (-⟪y, ζ⟫_ℝ)) • ψ y -
          (Real.fourierChar (-⟪y, (0 : ℝᵈ)⟫_ℝ)) • ψ y)‖
        ≤ (2 * Real.pi * (w / 2) * ‖ζ‖) * C_L1 :=
          hbound.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
      _ = (2 * Real.pi * (w / 2) * C_L1) * ‖ζ‖ := by ring
      _ ≤ L₀ * (δ₀ * Real.sqrt d) := mul_le_mul hL₀_ge hζ_norm (norm_nonneg _) hL₀_pos.le
      _ ≤ L₀ * (2 * L₀)⁻¹ := mul_le_mul_of_nonneg_left hδ₀_lip hL₀_pos.le
      _ = 1 / 2 := by field_simp [hL₀_pos.ne']
  have htri : (1 : ℝ) - ‖𝓕 ψ ζ‖ ≤ ‖𝓕 ψ ζ - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (𝓕 ψ ζ)
    rw [norm_one, norm_sub_rev] at h; exact h
  linarith

/-- **Single-scale unique continuation for line-porous Fourier support:**
for every `d ≥ 1`, `ν > 0`, `μ > 1`, and `w > 0`, there exists `c₁ > 0` (depending only on
`d, ν, μ, w`) such that whenever `h ∈ (0, 1/100)`, `Y ⊆ [-2h⁻¹, 2h⁻¹]^d` is `ν`-line-porous from
`μ` to `h⁻¹`, `U = ⋃_{n ∈ ℤᵈ} closedBall (x n) w` places a radius-`w` ball inside every integer
unit cube `box n 1`, and `f ∈ L²(ℝᵈ)` satisfies `𝓕 f = 0` a.e. outside `Y`, we have
`c₁ * ‖f‖ ≤ ‖1_U f‖₂`. -/
theorem fup_uqc_of_porousOnLines (hd : 1 ≤ d) {ν μ w : ℝ}
    (hν : 0 < ν) (hμ : 1 < μ) (hw : 0 < w) :
    ∃ c₁ > 0, ∀ (h : ℝ) (Y : Set ℝᵈ), h ∈ Ioo (0 : ℝ) (1 / 100) →
      MeasurableSet Y →
      Y ⊆ cube (-2 * h⁻¹) (2 * h⁻¹) → PorousOnLines ν μ h⁻¹ Y →
      ∀ (x : (Fin d → ℤ) → ℝᵈ),
        (∀ n : Fin d → ℤ, closedBall (x n) w ⊆ box (fun i ↦ (n i : ℝ)) 1) →
        ∀ (f : Lp ℂ 2 (volume : Measure ℝᵈ)),
          (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0 →
          c₁ * ‖f‖ ≤
            (eLpNorm ((⋃ n : Fin d → ℤ, closedBall (x n) w).indicator (f : ℝᵈ → ℂ))
              2 volume).toReal := by
  classical
  -- Step 1: Uniform damping parameters for `ν / 2`, `2 * μ`, radius `w / 2` and grid spacing `δ₀`
  obtain ⟨α, c, K, hα, hc, hK, hdamp⟩ :=
    exists_damping_of_porousOnLines (d := d) hd (half_pos hν) (by linarith : 1 < 2 * μ)
      (half_pos hw)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hFψ_lb⟩ := damping_small_cube_lower_bound (d := d) hd K hw
  -- Step 3: Lattice sum bound, half-exponent decay, and quasianalytic PLS constant
  obtain ⟨C_lat, hC_lat_pos, hlat⟩ := lattice_decay_sum_bound (d := d) hd hδ₀_pos
  obtain ⟨C_exp, hC_exp_pos, hexp_dec⟩ := exp_quasianalytic_decay_le_poly hα (half_pos hc) (2 * d)
  let Λ : ℝ := 4 * (K * C_exp) ^ 2 * C_lat
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; positivity
  let M_wt : ℝ := Real.sqrt (2 * Λ)
  have hM_wt_pos : 0 < M_wt := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c_pls, hc_pls_pos, hpls⟩ :=
    quasianalytic_pls_balls (d := d) hα (half_pos hc) hM_wt_pos (half_pos hw)
  let c₁ : ℝ := c_pls / Real.sqrt (8 * K ^ 2 * C_lat)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁_pos, fun h Y hh hY_meas hY_cube hY_por x hx_box f hF_van ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_lt : h < 1 / 100 := hh.2
  have hh_inv_gt : 100 < h⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hh_pos]; linarith
  -- Finite grid `M_fin` of `δ₀`-cubes intersecting `Y`
  let N : ℤ := ⌈2 * h⁻¹ / δ₀⌉ + 1
  have hN_nonneg : 0 ≤ N := by
    have : (0 : ℝ) ≤ 2 * h⁻¹ / δ₀ := by positivity
    have hceil : (0 : ℤ) ≤ ⌈2 * h⁻¹ / δ₀⌉ := Int.ceil_nonneg this
    omega
  let Grid : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N
  let kVec : (Fin d → ℤ) → ℝᵈ := fun k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ δ₀ * (k i : ℝ))
  let hBox_δ : (Fin d → ℤ) → Set ℝᵈ := fun k ↦
    EuclideanSpace.equiv (Fin d) ℝ ⁻¹'
      Set.univ.pi fun i ↦ Set.Ico (δ₀ * (k i : ℝ)) (δ₀ * (k i : ℝ) + δ₀)
  let M_fin : Finset (Fin d → ℤ) := Grid.filter fun k ↦ (Y ∩ hBox_δ k).Nonempty
  have hY_cover : Y ⊆ ⋃ k ∈ M_fin, hBox_δ k := by
    intro y hy
    let k : Fin d → ℤ := fun i ↦ ⌊y.ofLp i / δ₀⌋
    have hy_box : y ∈ hBox_δ k := by
      intro i _
      have hf := Int.floor_eq_iff.mp (rfl : ⌊y.ofLp i / δ₀⌋ = k i)
      change δ₀ * (k i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ₀ * (k i : ℝ) + δ₀
      dsimp only [k]
      constructor
      · have h1 := (le_div_iff₀ hδ₀_pos).mp hf.1
        linarith
      · have h2 := (div_lt_iff₀ hδ₀_pos).mp hf.2
        linarith
    have hk_grid : k ∈ Grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hy_cube : -2 * h⁻¹ ≤ y.ofLp i ∧ y.ofLp i ≤ 2 * h⁻¹ := hY_cube hy i (mem_univ i)
      have hceil_ge : 2 * h⁻¹ / δ₀ ≤ (⌈2 * h⁻¹ / δ₀⌉ : ℝ) := Int.le_ceil _
      have hdiv_le : y.ofLp i / δ₀ ≤ (⌈2 * h⁻¹ / δ₀⌉ : ℝ) :=
        (div_le_div_of_nonneg_right hy_cube.2 hδ₀_pos.le).trans hceil_ge
      have hdiv_ge : -(⌈2 * h⁻¹ / δ₀⌉ : ℝ) ≤ y.ofLp i / δ₀ := by
        have h1 : -(2 * h⁻¹ / δ₀) ≤ y.ofLp i / δ₀ := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hy_cube.1]) hδ₀_pos.le
        linarith
      have hk_le : k i ≤ N := by
        have h1 : (k i : ℝ) ≤ y.ofLp i / δ₀ := Int.floor_le _
        have h2 : (k i : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
        exact_mod_cast h2
      have hk_ge : -N ≤ k i := by
        have h1 : y.ofLp i / δ₀ - 1 < (k i : ℝ) := Int.sub_one_lt_floor _
        have h2 : (-N : ℝ) < (k i : ℝ) := by dsimp only [N]; push_cast; linarith
        have h3 : (-N : ℝ) ≤ (k i : ℝ) := h2.le
        exact_mod_cast h3
      exact ⟨hk_ge, hk_le⟩
    have hk_mem : k ∈ M_fin := Finset.mem_filter.mpr ⟨hk_grid, ⟨y, hy, hy_box⟩⟩
    exact Set.mem_biUnion hk_mem hy_box
  have hhBox_meas : ∀ k : Fin d → ℤ, MeasurableSet (hBox_δ k) := fun k ↦
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hhBox_disj : Pairwise (Disjoint on hBox_δ) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; funext i
    have h1 : δ₀ * (k₁ i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ₀ * (k₁ i : ℝ) + δ₀ := hy₁ i (mem_univ i)
    have h2 : δ₀ * (k₂ i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < δ₀ * (k₂ i : ℝ) + δ₀ := hy₂ i (mem_univ i)
    have hf1 : ⌊y.ofLp i / δ₀⌋ = k₁ i := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hδ₀_pos).mpr (by linarith [h1.1]),
        (div_lt_iff₀ hδ₀_pos).mpr (by linarith [h1.2])⟩
    have hf2 : ⌊y.ofLp i / δ₀⌋ = k₂ i := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hδ₀_pos).mpr (by linarith [h2.1]),
        (div_lt_iff₀ hδ₀_pos).mpr (by linarith [h2.2])⟩
    exact hf1.symm.trans hf2
  -- Step 4: Construct damping function `ψ k` for every `k ∈ M_fin`
  have hex_ψ : ∀ k : Fin d → ℤ, k ∈ M_fin →
      ∃ ψ : ℝᵈ → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ closedBall (0 : ℝᵈ) (w / 2) ∧ 𝓕 ψ 0 = 1 ∧
        (∀ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ≤ K * ((1 + ‖ξ‖) ^ (2 * d))⁻¹) ∧
        (∀ ξ : ℝᵈ, ‖𝓕 ψ ξ‖ ≤ K) ∧
        (∀ ξ ∈ Y, ‖𝓕 ψ (ξ - kVec k)‖ ≤
          K * Real.exp (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨y₀, hy₀Y, hy₀box⟩
    let Yk : Set ℝᵈ := (fun z ↦ z - kVec k) '' Y
    have hh2 : h / 2 ∈ Ioo (0 : ℝ) (1 / 100) := ⟨half_pos hh_pos, by linarith⟩
    have hYk_cube : Yk ⊆ cube (-3 * (h / 2)⁻¹) (3 * (h / 2)⁻¹) := by
      rintro _ ⟨y, hyY, rfl⟩ i _
      have hyi : -2 * h⁻¹ ≤ y.ofLp i ∧ y.ofLp i ≤ 2 * h⁻¹ := hY_cube hyY i (mem_univ i)
      have hy₀i : -2 * h⁻¹ ≤ y₀.ofLp i ∧ y₀.ofLp i ≤ 2 * h⁻¹ := hY_cube hy₀Y i (mem_univ i)
      have hbox0 : δ₀ * (k i : ℝ) ≤ y₀.ofLp i ∧ y₀.ofLp i < δ₀ * (k i : ℝ) + δ₀ :=
        hy₀box i (mem_univ i)
      have hcoord : (y - kVec k).ofLp i = y.ofLp i - δ₀ * (k i : ℝ) := rfl
      have hinv2 : (h / 2)⁻¹ = 2 * h⁻¹ := by field_simp [hh_pos.ne']
      change -3 * (h / 2)⁻¹ ≤ (y - kVec k).ofLp i ∧ (y - kVec k).ofLp i ≤ 3 * (h / 2)⁻¹
      rw [hcoord, hinv2]
      constructor <;> linarith
    have hYk_por : PorousOnLines (ν / 2) (2 * μ) (h / 2)⁻¹ Yk := by
      have h1 : PorousOnLines (ν / 2) (2 * μ) (2 * h⁻¹) Y := porousOnLines_extend_upper hY_por
      have h2 : (h / 2)⁻¹ = 2 * h⁻¹ := by field_simp [hh_pos.ne']
      rw [h2]
      exact porousOnLines_translate (kVec k) h1
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6, h7⟩ := hdamp (h / 2) Yk hh2 hYk_cube hYk_por
    exact ⟨ψ, h1, h2, h3, h4, h5, h6, fun ξ hξY ↦ h7 (ξ - kVec k) ⟨ξ, hξY, rfl⟩⟩
  let ψ_of : (Fin d → ℤ) → ℝᵈ → ℂ := fun k ↦
    if hk : k ∈ M_fin then (hex_ψ k hk).choose else 0
  have hψ_spec : ∀ k (hk : k ∈ M_fin),
      Continuous (ψ_of k) ∧ HasCompactSupport (ψ_of k) ∧
        tsupport (ψ_of k) ⊆ closedBall (0 : ℝᵈ) (w / 2) ∧ 𝓕 (ψ_of k) 0 = 1 ∧
        (∀ ξ : ℝᵈ, ‖𝓕 (ψ_of k) ξ‖ ≤ K * ((1 + ‖ξ‖) ^ (2 * d))⁻¹) ∧
        (∀ ξ : ℝᵈ, ‖𝓕 (ψ_of k) ξ‖ ≤ K) ∧
        (∀ ξ ∈ Y, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ≤
          K * Real.exp (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) := by
    intro k hk
    simpa [ψ_of, hk] using (hex_ψ k hk).choose_spec
  -- Step 5: Define modulated damping `mod_ψ k`, filtered `g_k`, shifted `g_sh k`, and `h_k`
  let U : Set ℝᵈ := ⋃ n : Fin d → ℤ, closedBall (x n) w
  let U' : Set ℝᵈ := ⋃ n : Fin d → ℤ, closedBall (x n) (w / 2)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet
  have hU'_meas : MeasurableSet U' := MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet
  have huU_mem : MemLp (U.indicator (f : ℝᵈ → ℂ)) 2 volume :=
    (Lp.memLp f).indicator hU_meas.nullMeasurableSet
  let uU : Lp ℂ 2 (volume : Measure ℝᵈ) := huU_mem.toLp (U.indicator (f : ℝᵈ → ℂ))
  have huU_norm : ‖uU‖ = (eLpNorm (U.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal :=
    Lp.norm_toLp _ huU_mem
  let mod_ψ : (Fin d → ℤ) → ℝᵈ → ℂ := fun k y ↦
    (Real.fourierChar (⟪kVec k, y⟫_ℝ) : ℂ) * ψ_of k y
  have hF_mod_ψ : ∀ k (hk : k ∈ M_fin) (ξ : ℝᵈ),
      𝓕 (mod_ψ k) ξ = 𝓕 (ψ_of k) (ξ - kVec k) := by
    intro k _ ξ
    rw [Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [mod_ψ]
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inner_sub_right, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, real_inner_comm (kVec k) y]
    push_cast; ring
  have hmod_int : ∀ k (hk : k ∈ M_fin), Integrable (mod_ψ k) volume := by
    intro k hk
    have hsp := hψ_spec k hk
    refine (hsp.1.integrable_of_hasCompactSupport hsp.2.1).mono ?_
      (Eventually.of_forall fun y ↦ ?_)
    · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))).mul hsp.1).aestronglyMeasurable
    · simp [mod_ψ, Circle.norm_coe]
  have hmod_bd : ∀ k (hk : k ∈ M_fin) (ξ : ℝᵈ), ‖𝓕 (mod_ψ k) ξ‖ ≤ K := fun k hk ξ ↦ by
    rw [hF_mod_ψ k hk ξ]; exact (hψ_spec k hk).2.2.2.2.2.1 _
  -- Build `g_k`, `g_sh k`, and `h_k` for each `k ∈ M_fin`
  have hconv_f := fun k (hk : k ∈ M_fin) ↦ fourier_mul_conv_ae (hmod_int k hk) (hmod_bd k hk) f
  have hconv_uU := fun k (hk : k ∈ M_fin) ↦ fourier_mul_conv_ae (hmod_int k hk) (hmod_bd k hk) uU
  let gk : ∀ k, k ∈ M_fin → Lp ℂ 2 (volume : Measure ℝᵈ) := fun k hk ↦
    𝓕⁻ ((hconv_f k hk).choose.toLp _)
  let hk_lp : ∀ k, k ∈ M_fin → Lp ℂ 2 (volume : Measure ℝᵈ) := fun k hk ↦
    𝓕⁻ ((hconv_uU k hk).choose.toLp _)
  have hF_gk : ∀ k (hk : k ∈ M_fin),
      ((𝓕 (gk k hk) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (ψ_of k) (ξ - kVec k) *
          ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ := by
    intro k hk
    dsimp only [gk]
    rw [fourier_fourierInv_eq]
    filter_upwards [MemLp.coeFn_toLp (hconv_f k hk).choose] with ξ hξ
    rw [hξ, hF_mod_ψ k hk ξ]
  have hF_hk : ∀ k (hk : k ∈ M_fin),
      ((𝓕 (hk_lp k hk) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (ψ_of k) (ξ - kVec k) *
          ((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ := by
    intro k hk
    dsimp only [hk_lp]
    rw [fourier_fourierInv_eq]
    filter_upwards [MemLp.coeFn_toLp (hconv_uU k hk).choose] with ξ hξ
    rw [hξ, hF_mod_ψ k hk ξ]
  have hgk_norm_sq : ∀ k (hk : k ∈ M_fin),
      ‖gk k hk‖ ^ 2 = ∫ ξ : ℝᵈ, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
        ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
    intro k hk
    rw [← Lp.norm_fourier_eq (gk k hk), lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hF_gk k hk] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
  have hhk_norm_sq : ∀ k (hk : k ∈ M_fin),
      ‖hk_lp k hk‖ ^ 2 = ∫ ξ : ℝᵈ, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
        ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
    intro k hk
    rw [← Lp.norm_fourier_eq (hk_lp k hk), lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hF_hk k hk] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
  -- Key physical localization: on `U'`, `gk k hk` agrees a.e. with `hk_lp k hk`
  have hgk_le_hk : ∀ k (hk : k ∈ M_fin),
      (eLpNorm (U'.indicator ((gk k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ))
          2 volume).toReal ^ 2 ≤ ‖hk_lp k hk‖ ^ 2 := by
    intro k hk
    have h1_mem : MemLp (U'.indicator ((gk k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ))
        2 volume := (Lp.memLp _).indicator hU'_meas.nullMeasurableSet
    have hae_U' : U'.indicator ((gk k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        U'.indicator ((hk_lp k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) := by
      filter_upwards [(hconv_f k hk).choose_spec, (hconv_uU k hk).choose_spec] with z hgz hhz
      by_cases hzU' : z ∈ U'
      · simp only [Set.indicator_of_mem hzU']
        rw [hgz, hhz]
        refine integral_congr_ae ?_
        have hsub_ae : (fun y : ℝᵈ ↦ (uU : ℝᵈ → ℂ) (z - y)) =ᵐ[volume]
            fun y ↦ U.indicator (f : ℝᵈ → ℂ) (z - y) :=
          ((volume : Measure ℝᵈ).measurePreserving_sub_left z).quasiMeasurePreserving.ae_eq_comp
            (MemLp.coeFn_toLp huU_mem)
        filter_upwards [hsub_ae] with y hy
        rw [hy]
        by_cases hyB : y ∈ closedBall (0 : ℝᵈ) (w / 2)
        · have hz_y_U : z - y ∈ U := by
            rcases Set.mem_iUnion.mp hzU' with ⟨n, hzn⟩
            refine Set.mem_iUnion.mpr ⟨n, ?_⟩
            rw [mem_closedBall, dist_eq_norm] at hzn hyB ⊢
            have hy_norm : ‖y‖ ≤ w / 2 := by simpa using hyB
            have htri : ‖z - y - x n‖ ≤ ‖z - x n‖ + ‖y‖ := by
              have : z - y - x n = (z - x n) - y := by abel
              rw [this]; exact norm_sub_le _ _
            linarith
          simp [Set.indicator_of_mem hz_y_U]
        · have hψ0 : ψ_of k y = 0 := by
            by_contra hne
            exact hyB ((hψ_spec k hk).2.2.1 (subset_tsupport (ψ_of k) hne))
          simp [mod_ψ, hψ0]
      · simp [Set.indicator_of_notMem hzU']
    rw [eLpNorm_toReal_sq_eq_integral h1_mem, lp_norm_sq_eq_integral (hk_lp k hk)]
    calc ∫ z : ℝᵈ, ‖U'.indicator ((gk k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) z‖ ^ 2
        = ∫ z : ℝᵈ, ‖U'.indicator
            ((hk_lp k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) z‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hae_U'] with z hz; rw [hz]
      _ ≤ ∫ z : ℝᵈ, ‖(hk_lp k hk : ℝᵈ → ℂ) z‖ ^ 2 := by
          refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_norm_sq_of_memLp (Lp.memLp _)) (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ U' <;> simp [hz]
  -- Step 6: Four finite sums over `k ∈ M_fin`
  -- Define `E_k := ‖gk k‖²`, `D_k := ∫ (exp((c/2)‖ζ‖/log^α) ‖𝓕(g_sh k) ζ‖)²`
  let W_half : ℝᵈ → ℝ := fun ζ ↦ Real.exp ((c / 2) * ‖ζ‖ / (Real.log (2 + ‖ζ‖)) ^ α)
  have hW_meas : Measurable W_half := by
    have h1 : Measurable (fun ζ : ℝᵈ ↦ (Real.log (2 + ‖ζ‖)) ^ α) :=
      ((measurable_const.add continuous_norm.measurable).log).pow_const α
    exact ((measurable_const.mul continuous_norm.measurable).div h1).exp
  have hFf_zero_outside : ∀ᵐ ξ : ℝᵈ ∂volume, ξ ∉ Y →
      ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ = 0 := by
    have h1 := (ae_restrict_iff' hY_meas.compl).mp hF_van
    filter_upwards [h1] with ξ hξ hnotY
    exact hξ hnotY
  have hFf_sq_int : Integrable
      (fun ξ : ℝᵈ ↦ ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2) volume :=
    integrable_norm_sq_of_memLp (Lp.memLp (𝓕 f))
  have hFuU_sq_int : Integrable
      (fun ξ : ℝᵈ ↦ ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2) volume :=
    integrable_norm_sq_of_memLp (Lp.memLp (𝓕 uU))
  -- Sum 1: Lower bound `∑ k ∈ M_fin, ‖gk k‖² ≥ (1 / 4) * ‖f‖²`
  let E_of : (Fin d → ℤ) → ℝ := fun k ↦ if hk : k ∈ M_fin then ‖gk k hk‖ ^ 2 else 0
  have hE_sum_lb : (1 / 4 : ℝ) * ‖f‖ ^ 2 ≤ ∑ k ∈ M_fin, E_of k := by
    have hterm_lb : ∀ k ∈ M_fin,
        (1 / 4 : ℝ) * ∫ ξ in hBox_δ k,
            ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 ≤ E_of k := by
      intro k hk
      simp only [E_of, dite_eq_left hk, hgk_norm_sq k hk]
      have hsp := hψ_spec k hk
      have hpt : ∀ ξ ∈ hBox_δ k,
          (1 / 4 : ℝ) * ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 ≤
            ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
        intro ξ hξ
        have hdiff_cube : ξ - kVec k ∈ cube (0 : ℝ) δ₀ := by
          intro i _
          have hi : δ₀ * (k i : ℝ) ≤ ξ.ofLp i ∧ ξ.ofLp i < δ₀ * (k i : ℝ) + δ₀ :=
            hξ i (mem_univ i)
          have hcoord : (ξ - kVec k).ofLp i = ξ.ofLp i - δ₀ * (k i : ℝ) := rfl
          change (0 : ℝ) ≤ (ξ - kVec k).ofLp i ∧ (ξ - kVec k).ofLp i ≤ δ₀
          rw [hcoord]; exact ⟨by linarith, by linarith⟩
        have hlb := hFψ_lb (ψ_of k) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
          (ξ - kVec k) hdiff_cube
        have hsq : (1 / 4 : ℝ) ≤ ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hint_rhs : Integrable (fun ξ : ℝᵈ ↦ ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
          ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2) volume := by
        have h1 : Integrable (fun ξ : ℝᵈ ↦ ‖((𝓕 (gk k hk) : Lp ℂ 2 (volume : Measure ℝᵈ)) :
            ℝᵈ → ℂ) ξ‖ ^ 2) volume := integrable_norm_sq_of_memLp (Lp.memLp _)
        refine h1.congr ?_
        filter_upwards [hF_gk k hk] with ξ hξ; rw [hξ, norm_mul, mul_pow]
      calc (1 / 4 : ℝ) * ∫ ξ in hBox_δ k,
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2
          = ∫ ξ in hBox_δ k,
              (1 / 4 : ℝ) * ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
            (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ ξ in hBox_δ k, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_on (hFf_sq_int.integrableOn.const_mul _)
              hint_rhs.integrableOn (hhBox_meas k) hpt
        _ ≤ ∫ ξ : ℝᵈ, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
            MeasureTheory.setIntegral_le_integral hint_rhs
              (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hY_int : ‖f‖ ^ 2 =
        ∫ ξ in Y, ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq f, lp_norm_sq_eq_integral,
        ← MeasureTheory.integral_indicator hY_meas]
      refine integral_congr_ae ?_
      filter_upwards [hFf_zero_outside] with ξ hξ
      by_cases hξY : ξ ∈ Y
      · simp [hξY]
      · simp [hξY, hξ hξY]
    calc (1 / 4 : ℝ) * ‖f‖ ^ 2
        = (1 / 4 : ℝ) * ∫ ξ in Y, ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          rw [hY_int]
      _ ≤ (1 / 4 : ℝ) * ∫ ξ in ⋃ k ∈ M_fin, hBox_δ k,
            ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_mono_set hFf_sq_int.integrableOn
              (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hY_cover))
            (by norm_num)
      _ = (1 / 4 : ℝ) * ∑ k ∈ M_fin,
            ∫ ξ in hBox_δ k, ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          rw [MeasureTheory.integral_biUnion_finset M_fin (fun k _ ↦ hhBox_meas k)
            (hhBox_disj.set_pairwise _) (fun k _ ↦ hFf_sq_int.integrableOn)]
      _ = ∑ k ∈ M_fin, (1 / 4 : ℝ) *
            ∫ ξ in hBox_δ k, ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ M_fin, E_of k := Finset.sum_le_sum hterm_lb
  -- Sum 2: Weighted quasianalytic energy bound `∑ k ∈ M_fin, D_of k ≤ Λ * ∑ k ∈ M_fin, E_of k`
  let D_of : (Fin d → ℤ) → ℝ := fun k ↦
    if hk : k ∈ M_fin then
      ∫ ξ : ℝᵈ, (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
        ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2
    else 0
  have hD_int_k : ∀ k (hk : k ∈ M_fin),
      Integrable (fun ξ : ℝᵈ ↦ (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
        ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) volume := by
    intro k hk
    have hsp := hψ_spec k hk
    have hFψ_cont : Continuous (𝓕 (ψ_of k)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (hsp.1.integrable_of_hasCompactSupport hsp.2.1)
    have hmeas : AEStronglyMeasurable (fun ξ : ℝᵈ ↦ (W_half (ξ - kVec k) *
        ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
        ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) volume :=
      (((hW_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
        (hFψ_cont.norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 f)).norm).pow 2
    refine (hFf_sq_int.const_mul ((K * C_exp) ^ 2)).mono' hmeas ?_
    filter_upwards [hFf_zero_outside] with ξ hξ_out
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hξY : ξ ∈ Y
    · have hdec := hsp.2.2.2.2.2.2 ξ hξY
      have hexp_mul : W_half (ξ - kVec k) *
          Real.exp (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) =
          Real.exp (-(c / 2) * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) := by
        dsimp only [W_half]; rw [← Real.exp_add]; congr 1; ring
      have hpoly := hexp_dec ‖ξ - kVec k‖ (norm_nonneg _)
      have hinv_le1 : ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (ξ - kVec k)]))
      have h1 : W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ≤ K * C_exp := by
        calc W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖
            ≤ W_half (ξ - kVec k) * (K * Real.exp
                (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) :=
              mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
          _ = K * (W_half (ξ - kVec k) * Real.exp
                (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) := by ring
          _ = K * Real.exp (-(c / 2) * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) := by
              rw [hexp_mul]
          _ ≤ K * (C_exp * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) :=
              mul_le_mul_of_nonneg_left hpoly hK.le
          _ ≤ K * (C_exp * 1) := by gcongr
          _ = K * C_exp := by ring
      calc (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2
          ≤ ((K * C_exp) * ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) 2
        _ = (K * C_exp) ^ 2 * ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
            mul_pow _ _ _
    · rw [hξ_out hξY]; simp
  have hD_sum_le : ∑ k ∈ M_fin, D_of k ≤ Λ * ∑ k ∈ M_fin, E_of k := by
    have hsum_int : ∑ k ∈ M_fin, D_of k = ∫ ξ : ℝᵈ, ∑ k ∈ M_fin,
        (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
          ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2 := by
      rw [MeasureTheory.integral_finsetSum M_fin fun k hk ↦ hD_int_k k hk]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [D_of, dite_eq_left hk]
    have hD_le_f : ∑ k ∈ M_fin, D_of k ≤ ((K * C_exp) ^ 2 * C_lat) * ‖f‖ ^ 2 := by
      rw [hsum_int, ← Lp.norm_fourier_eq f, lp_norm_sq_eq_integral,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hFf_sq_int.const_mul _) ?_
      filter_upwards [hFf_zero_outside] with ξ hξ_out
      by_cases hξY : ξ ∈ Y
      · have hterm : ∀ k ∈ M_fin,
            (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2 ≤
            (K * C_exp) ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
              ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          intro k hk
          have hsp := hψ_spec k hk
          have hdec := hsp.2.2.2.2.2.2 ξ hξY
          have hexp_mul : W_half (ξ - kVec k) *
              Real.exp (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) =
              Real.exp (-(c / 2) * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) := by
            dsimp only [W_half]; rw [← Real.exp_add]; congr 1; ring
          have hpoly := hexp_dec ‖ξ - kVec k‖ (norm_nonneg _)
          have hinv_le1 : ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (ξ - kVec k)]))
          have h1 : W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ≤
              (K * C_exp) * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by
            calc W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖
                ≤ W_half (ξ - kVec k) * (K * Real.exp
                    (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) :=
                  mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
              _ = K * (W_half (ξ - kVec k) * Real.exp
                    (-c * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α)) := by ring
              _ = K * Real.exp (-(c / 2) * ‖ξ - kVec k‖ / (Real.log (2 + ‖ξ - kVec k‖)) ^ α) := by
                  rw [hexp_mul]
              _ ≤ K * (C_exp * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) :=
                  mul_le_mul_of_nonneg_left hpoly hK.le
              _ = (K * C_exp) * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by ring
          have hsq1 : (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖) ^ 2 ≤
              (K * C_exp) ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by
            calc (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖) ^ 2
                ≤ ((K * C_exp) * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h1 2
              _ = (K * C_exp) ^ 2 * (((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
                    ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) := by ring
              _ ≤ (K * C_exp) ^ 2 * (((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ * 1) := by gcongr
              _ = (K * C_exp) ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by ring
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
        calc ∑ k ∈ M_fin, (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
                ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2
            ≤ ∑ k ∈ M_fin, (K * C_exp) ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
                ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
              Finset.sum_le_sum hterm
          _ = (K * C_exp) ^ 2 *
                (∑ k ∈ M_fin, ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) *
                ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (K * C_exp) ^ 2 * C_lat *
                ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
              gcongr; exact hlat M_fin ξ
      · rw [hξ_out hξY]; simp
    calc ∑ k ∈ M_fin, D_of k ≤ ((K * C_exp) ^ 2 * C_lat) * ‖f‖ ^ 2 := hD_le_f
      _ = Λ * ((1 / 4 : ℝ) * ‖f‖ ^ 2) := by dsimp only [Λ]; ring
      _ ≤ Λ * ∑ k ∈ M_fin, E_of k := mul_le_mul_of_nonneg_left hE_sum_lb hΛ_pos.le
  -- Sum 3: Markov selection of good frequency cells `D_of k ≤ 2 * Λ * E_of k` + PLS lower bound
  let M_good : Finset (Fin d → ℤ) := M_fin.filter fun k ↦ D_of k ≤ 2 * Λ * E_of k
  let M_bad : Finset (Fin d → ℤ) := M_fin.filter fun k ↦ ¬ D_of k ≤ 2 * Λ * E_of k
  have hgood_sum : (1 / 8 : ℝ) * ‖f‖ ^ 2 ≤ ∑ k ∈ M_good, E_of k := by
    have hsplit : (∑ k ∈ M_good, E_of k) + (∑ k ∈ M_bad, E_of k) = ∑ k ∈ M_fin, E_of k :=
      Finset.sum_filter_add_sum_filter_not M_fin (fun k ↦ D_of k ≤ 2 * Λ * E_of k) E_of
    have hbad_le : 2 * Λ * ∑ k ∈ M_bad, E_of k ≤ ∑ k ∈ M_fin, D_of k := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ M_bad, 2 * Λ * E_of k
          ≤ ∑ k ∈ M_bad, D_of k := Finset.sum_le_sum fun k hk ↦ by
            have hnot : ¬ D_of k ≤ 2 * Λ * E_of k := (Finset.mem_filter.mp hk).2
            linarith
        _ ≤ ∑ k ∈ M_fin, D_of k := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun k hk _ ↦ by
              simp only [D_of, dite_eq_left hk]
              exact integral_nonneg fun _ ↦ sq_nonneg _
    have hbad_half : ∑ k ∈ M_bad, E_of k ≤ (1 / 2 : ℝ) * ∑ k ∈ M_fin, E_of k := by nlinarith
    linarith
  have hgood_pls : ∀ k ∈ M_good, c_pls ^ 2 * E_of k ≤
      if hk : k ∈ M_fin then ‖hk_lp k hk‖ ^ 2 else 0 := by
    intro k hk_good
    have hk : k ∈ M_fin := (Finset.mem_filter.mp hk_good).1
    have hDk_le : D_of k ≤ 2 * Λ * E_of k := (Finset.mem_filter.mp hk_good).2
    simp only [E_of, D_of, dite_eq_left hk] at hDk_le ⊢
    -- Apply `quasianalytic_pls_balls` to the frequency-shifted `g_sh` of `gk k hk`
    obtain ⟨hmod_mem, hF_sh⟩ := fourier_mod_eq (kVec k) (gk k hk)
    let g_sh : Lp ℂ 2 (volume : Measure ℝᵈ) := hmod_mem.toLp _
    have hgsh_norm_sq : ‖g_sh‖ ^ 2 = ‖gk k hk‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral g_sh, lp_norm_sq_eq_integral (gk k hk)]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmod_mem] with z hz
      rw [hz, norm_mul, Circle.norm_coe, one_mul]
    have hgsh_U'_sq : (eLpNorm (U'.indicator (g_sh : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 =
        (eLpNorm (U'.indicator ((gk k hk : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ))
          2 volume).toReal ^ 2 := by
      rw [eLpNorm_toReal_sq_eq_integral ((Lp.memLp g_sh).indicator hU'_meas.nullMeasurableSet),
        eLpNorm_toReal_sq_eq_integral ((Lp.memLp (gk k hk)).indicator hU'_meas.nullMeasurableSet)]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmod_mem] with z hz
      by_cases hzU' : z ∈ U'
      · simp only [g_sh, Set.indicator_of_mem hzU', hz, norm_mul, Circle.norm_coe, one_mul]
      · simp [hzU']
    have hF_sh_eq : ((𝓕 g_sh : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
        fun ζ ↦ 𝓕 (ψ_of k) ζ *
          ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (ζ + kVec k) := by
      have hmp_k := MeasureTheory.measurePreserving_add_right (volume : Measure ℝᵈ) (kVec k)
      have hcomp := hmp_k.quasiMeasurePreserving.ae_eq_comp (hF_gk k hk)
      filter_upwards [hF_sh, hcomp] with ζ h1 h2
      dsimp only [g_sh]
      dsimp only [Function.comp_apply] at h2
      rw [h1, h2, add_sub_cancel_right]
    have hwt_comp := integral_add_right_eq_self (μ := (volume : Measure ℝᵈ))
      (fun ξ : ℝᵈ ↦ (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
        ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) (kVec k)
    have hwt_int_sh : Integrable (fun ζ : ℝᵈ ↦
        (Real.exp ((c / 2) * ‖ζ‖ / (Real.log (2 + ‖ζ‖)) ^ α) *
          ‖((𝓕 g_sh : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ‖) ^ 2) volume := by
      have h1 := (MeasureTheory.measurePreserving_add_right volume
        (kVec k)).integrable_comp_of_integrable (hD_int_k k hk)
      refine h1.congr ?_
      filter_upwards [hF_sh_eq] with ζ hζ
      dsimp only [W_half, Function.comp_apply]
      rw [hζ, add_sub_cancel_right, norm_mul, mul_assoc]
    have hwt_eq_sh : (∫ ζ : ℝᵈ,
        (Real.exp ((c / 2) * ‖ζ‖ / (Real.log (2 + ‖ζ‖)) ^ α) *
          ‖((𝓕 g_sh : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ‖) ^ 2) =
        ∫ ξ : ℝᵈ, (W_half (ξ - kVec k) * ‖𝓕 (ψ_of k) (ξ - kVec k)‖ *
          ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2 := by
      rw [← hwt_comp]
      refine integral_congr_ae ?_
      filter_upwards [hF_sh_eq] with ζ hζ
      dsimp only [W_half]
      rw [hζ, add_sub_cancel_right, norm_mul, mul_assoc]
    have hwt_bd_sh : (∫ ζ : ℝᵈ,
        (Real.exp ((c / 2) * ‖ζ‖ / (Real.log (2 + ‖ζ‖)) ^ α) *
          ‖((𝓕 g_sh : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ‖) ^ 2) ≤
        M_wt ^ 2 * ‖g_sh‖ ^ 2 := by
      rw [hwt_eq_sh, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Λ), hgsh_norm_sq]
      exact hDk_le
    have hx_half : ∀ n : Fin d → ℤ,
        closedBall (x n) (w / 2) ⊆ box (fun i ↦ (n i : ℝ)) 1 := fun n ↦
      (closedBall_subset_closedBall (by linarith)).trans (hx_box n)
    have hpls_lb := hpls x hx_half g_sh hwt_int_sh hwt_bd_sh
    have hsq_pls : c_pls ^ 2 * ‖g_sh‖ ^ 2 ≤
        (eLpNorm (U'.indicator (g_sh : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 := by
      calc c_pls ^ 2 * ‖g_sh‖ ^ 2 = (c_pls * ‖g_sh‖) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ (eLpNorm (U'.indicator (g_sh : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpls_lb 2
    rw [hgsh_norm_sq, hgsh_U'_sq] at hsq_pls
    exact hsq_pls.trans (hgk_le_hk k hk)
  -- Sum 4: Upper bound `∑ k ∈ M_fin, ‖hk_lp k‖² ≤ K² * C_lat * ‖uU‖²`
  let H_of : (Fin d → ℤ) → ℝ := fun k ↦ if hk : k ∈ M_fin then ‖hk_lp k hk‖ ^ 2 else 0
  have hH_sum_ub : ∑ k ∈ M_fin, H_of k ≤ (K ^ 2 * C_lat) * ‖uU‖ ^ 2 := by
    have hH_int_k : ∀ k (hk : k ∈ M_fin),
        Integrable (fun ξ : ℝᵈ ↦ ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
          ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2) volume := by
      intro k hk
      refine (integrable_norm_sq_of_memLp (Lp.memLp (𝓕 (hk_lp k hk)))).congr ?_
      filter_upwards [hF_hk k hk] with ξ hξ; rw [hξ, norm_mul, mul_pow]
    have hsum_int : ∑ k ∈ M_fin, H_of k = ∫ ξ : ℝᵈ, ∑ k ∈ M_fin,
        ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
          ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
      rw [MeasureTheory.integral_finsetSum M_fin fun k hk ↦ hH_int_k k hk]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [H_of, dite_eq_left hk, hhk_norm_sq k hk]
    rw [hsum_int, ← Lp.norm_fourier_eq uU, lp_norm_sq_eq_integral,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hFuU_sq_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
    have hterm : ∀ k ∈ M_fin,
        ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
          ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 ≤
        K ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
          ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
      intro k hk
      have hdec := (hψ_spec k hk).2.2.2.2.1 (ξ - kVec k)
      have hinv_le1 : ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (ξ - kVec k)]))
      have hsq : ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 ≤
          K ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by
        calc ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2
            ≤ (K * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdec 2
          _ = K ^ 2 * (((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
                ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) := by ring
          _ ≤ K ^ 2 * (((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ * 1) := by gcongr
          _ = K ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ := by ring
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc ∑ k ∈ M_fin, ‖𝓕 (ψ_of k) (ξ - kVec k)‖ ^ 2 *
            ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2
        ≤ ∑ k ∈ M_fin, K ^ 2 * ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹ *
            ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = K ^ 2 * (∑ k ∈ M_fin, ((1 + ‖ξ - kVec k‖) ^ (2 * d))⁻¹) *
            ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ K ^ 2 * C_lat *
            ‖((𝓕 uU : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖ ^ 2 := by
          gcongr; exact hlat M_fin ξ
  -- Final chain: `(c_pls² / 8) ‖f‖² ≤ K² C_lat ‖uU‖²`
  have hsq_chain : c_pls ^ 2 * ((1 / 8 : ℝ) * ‖f‖ ^ 2) ≤ (K ^ 2 * C_lat) * ‖uU‖ ^ 2 := by
    calc c_pls ^ 2 * ((1 / 8 : ℝ) * ‖f‖ ^ 2)
        ≤ c_pls ^ 2 * ∑ k ∈ M_good, E_of k := mul_le_mul_of_nonneg_left hgood_sum (sq_nonneg _)
      _ = ∑ k ∈ M_good, c_pls ^ 2 * E_of k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ M_good, H_of k := Finset.sum_le_sum hgood_pls
      _ ≤ ∑ k ∈ M_fin, H_of k := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun k hk _ ↦ by
            simp only [H_of, dite_eq_left hk]; positivity
      _ ≤ (K ^ 2 * C_lat) * ‖uU‖ ^ 2 := hH_sum_ub
  have hsq_final : (c₁ * ‖f‖) ^ 2 ≤ ‖uU‖ ^ 2 := by
    rw [mul_pow]
    have hc₁_sq : c₁ ^ 2 = c_pls ^ 2 / (8 * K ^ 2 * C_lat) := by
      dsimp only [c₁]; rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hc₁_sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8 * K ^ 2 * C_lat)]
    linarith
  rw [← huU_norm]
  nlinarith [mul_nonneg hc₁_pos.le (norm_nonneg f), norm_nonneg uU]

end MathlibExt.Analysis.Fourier.FractalUncertaintyTransference
