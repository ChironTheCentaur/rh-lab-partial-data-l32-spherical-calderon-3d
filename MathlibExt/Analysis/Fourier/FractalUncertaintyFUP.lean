/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.Fourier.FractalUncertaintyTransference

/-!
# Cohen's Higher-Dimensional Fractal Uncertainty Principle (Annals of Math. 202 (1), 2025)

This file completes the proof of Theorem 1.1 of A. Cohen, *Fractal uncertainty in higher
dimensions*, Annals of Math. 202 (1), 2025, from the single-scale unique continuation theorem
`fup_uqc_of_porousOnLines` via multiscale smoothed-weight energy contraction:

1. **Bandlimited nonnegative probability kernel** (`exists_bandlimited_prob_kernel`): built from a
   `ContDiffBump` on `ℝᵈ` with support in `closedBall 0 (1 / 3)`, giving `η(z) = c_η ‖G(z)‖²` with
   `∫ η = 1`, `0 < c_lo = ∫ (1 + ‖z‖)⁻² η(z)`, `C_hi = ∫ (1 + ‖z‖)² η(z) < ∞`, and scaled/shifted
   Schwartz factors `G_{R, y}` satisfying `‖G_{R, y}(x)‖² = R⁻ᵈ η(R⁻¹ (x - y))` and
   `tsupport (𝓕 G_{R, y}) ⊆ closedBall 0 (1 / (3 R))`.
2. **Fourier support of smoothed-weight products** (`fourier_smoothed_weight_vanish`): for
   `W_R = w_R * η_R` and `𝓕 f = 0` a.e. outside `Y`, `𝓕 (W_R · f) = 0` a.e. outside the open
   thickening `Metric.thickening R⁻¹ Y`, proved by Fubini + Plancherel + `fourier_mul_schwartz_ae`.
3. **Multiscale energy contraction and main theorem** (`fractal_uncertainty_principle`): tracking
   `E(R) := ∫ (1 + infDist x X / R)⁻⁴ ‖f x‖²` across geometric scales `R_k = L⁻ᵏ` yields
   `E(R / L) ≤ (1 - c₀) E(R)` at every step with `100 h < R ≤ 1`, hence
   `‖1_X f‖₂ ≤ C h^β ‖f‖₂` for explicit constants `β, C > 0` depending only on `d` and `ν`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyFUP

open MeasureTheory FourierTransform Metric Set Filter Topology Function SchwartzMap
open scoped ENNReal Pointwise InnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.QuasianalyticPLS
open MathlibExt.Analysis.Fourier.FractalUncertaintyTransference

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Bandlimited nonnegative probability kernel and Schwartz factorization -/

/-- Downward monotonicity of `PorousOnLines` under set inclusion. -/
private lemma porousOnLines_mono {ν α₀ α₁ : ℝ} {A B : Set ℝᵈ} (hAB : A ⊆ B)
    (hB : PorousOnLines ν α₀ α₁ B) : PorousOnLines ν α₀ α₁ A := by
  intro R hR y₁ y₂ hdist
  obtain ⟨x, hx_seg, hx_disj⟩ := hB R hR y₁ y₂ hdist
  refine ⟨x, hx_seg, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem] at hx_disj ⊢
  rintro z ⟨hz_b, hz_A⟩
  exact hx_disj z ⟨hz_b, hAB hz_A⟩

/-- Construction of a smooth, nonnegative, integrable probability kernel `η : ℝᵈ → ℝ` with finite
second moment, strictly positive inverse-quadratic moment, and exact Schwartz factorization
`R⁻ᵈ η(R⁻¹ (x - y)) = ‖G_{R, y}(x)‖²` with `𝓕 G_{R, y}` supported in `closedBall 0 (1 / (3 R))`. -/
lemma exists_bandlimited_prob_kernel :
    ∃ (η : ℝᵈ → ℝ) (c_lo C_hi : ℝ),
      Continuous η ∧
      (∀ z : ℝᵈ, 0 ≤ η z) ∧
      Integrable η volume ∧
      (∫ z : ℝᵈ, η z) = 1 ∧
      0 < c_lo ∧
      0 < C_hi ∧
      Integrable (fun z : ℝᵈ ↦ (1 + ‖z‖) ^ 2 * η z) volume ∧
      (∫ z : ℝᵈ, ((1 + ‖z‖) ^ 2)⁻¹ * η z) = c_lo ∧
      (∫ z : ℝᵈ, (1 + ‖z‖) ^ 2 * η z) = C_hi ∧
      (∀ (R : ℝ), 0 < R → ∀ y : ℝᵈ,
        ∃ G : 𝓢(ℝᵈ, ℂ),
          (∀ x : ℝᵈ, (R ^ d)⁻¹ * η (R⁻¹ • (x - y)) = ‖G x‖ ^ 2) ∧
          (∀ ζ : ℝᵈ, (1 / (3 * R)) < ‖ζ‖ → (𝓕 G) ζ = 0)) := by
  let b : ContDiffBump (0 : ℝᵈ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  let gFun : ℝᵈ → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hg_cs : HasCompactSupport gFun := b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) gFun := Complex.ofRealCLM.contDiff.comp b.contDiff
  let gS : 𝓢(ℝᵈ, ℂ) := hg_cs.toSchwartzMap hg_sm
  let G₀ : 𝓢(ℝᵈ, ℂ) := 𝓕⁻ gS
  -- Strictly positive `L²` energy of `G₀`
  have hG₀_L2_eq : ∫ z : ℝᵈ, ‖G₀ z‖ ^ 2 = ∫ ξ : ℝᵈ, ‖gS ξ‖ ^ 2 := by
    have h1 : ∫ z : ℝᵈ, ‖G₀ z‖ ^ 2 = ‖G₀.toLp 2 volume‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral (G₀.toLp 2 volume)]
      refine integral_congr_ae ?_
      filter_upwards [G₀.coeFn_toLp 2 volume] with z hz; rw [hz]
    have h2 : ∫ ξ : ℝᵈ, ‖gS ξ‖ ^ 2 = ‖gS.toLp 2 volume‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral (gS.toLp 2 volume)]
      refine integral_congr_ae ?_
      filter_upwards [gS.coeFn_toLp 2 volume] with ξ hξ; rw [hξ]
    have h3 : ‖G₀.toLp 2 volume‖ = ‖gS.toLp 2 volume‖ := by
      rw [← Lp.norm_fourier_eq (G₀.toLp 2 volume), SchwartzMap.toLp_fourier_eq]
      dsimp only [G₀]; rw [fourier_fourierInv_eq]
    rw [h1, h2, h3]
  have hG₀_pos : 0 < ∫ z : ℝᵈ, ‖G₀ z‖ ^ 2 := by
    rw [hG₀_L2_eq]
    have hball_pos : 0 < volume.real (ball (0 : ℝᵈ) (1 / 6)) := by
      have hne : (ball (0 : ℝᵈ) (1 / 6)).Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
      have hpos : 0 < volume (ball (0 : ℝᵈ) (1 / 6)) := isOpen_ball.measure_pos volume hne
      have hfin : volume (ball (0 : ℝᵈ) (1 / 6)) < ⊤ :=
        (isCompact_closedBall (0 : ℝᵈ) (1 / 6)).measure_lt_top.trans_le'
          (measure_mono ball_subset_closedBall)
      exact ENNReal.toReal_pos hpos.ne' hfin.ne
    have hpt : ∀ ξ ∈ ball (0 : ℝᵈ) (1 / 6), (1 : ℝ) ≤ ‖gS ξ‖ ^ 2 := by
      intro ξ hξ
      have h1 : b ξ = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hξ)
      change (1 : ℝ) ≤ ‖(b ξ : ℂ)‖ ^ 2
      rw [h1]; norm_num
    have hmono :
        volume.real (ball (0 : ℝᵈ) (1 / 6)) ≤ ∫ ξ in ball (0 : ℝᵈ) (1 / 6), ‖gS ξ‖ ^ 2 := by
      have hfin : volume (ball (0 : ℝᵈ) (1 / 6)) ≠ ⊤ :=
        ((isCompact_closedBall (0 : ℝᵈ) (1 / 6)).measure_lt_top.trans_le'
          (measure_mono ball_subset_closedBall)).ne
      have h1 := MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := hfin))
        (integrable_norm_sq_of_memLp (gS.memLp 2 volume)).integrableOn measurableSet_ball hpt
      simpa [setIntegral_const] using h1
    have hle : ∫ ξ in ball (0 : ℝᵈ) (1 / 6), ‖gS ξ‖ ^ 2 ≤ ∫ ξ : ℝᵈ, ‖gS ξ‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral (integrable_norm_sq_of_memLp (gS.memLp 2 volume))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith
  let c_η : ℝ := (∫ z : ℝᵈ, ‖G₀ z‖ ^ 2)⁻¹
  have hc_η_pos : 0 < c_η := inv_pos.mpr hG₀_pos
  let η : ℝᵈ → ℝ := fun z ↦ c_η * ‖G₀ z‖ ^ 2
  have hη_cont : Continuous η := continuous_const.mul (G₀.continuous.norm.pow 2)
  have hη_nn : ∀ z : ℝᵈ, 0 ≤ η z := fun z ↦ mul_nonneg hc_η_pos.le (sq_nonneg _)
  have hη_int : Integrable η volume :=
    (integrable_norm_sq_of_memLp (G₀.memLp 2 volume)).const_mul c_η
  have hη_one : ∫ z : ℝᵈ, η z = 1 := by
    dsimp only [η, c_η]
    rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hG₀_pos.ne']
  -- Integrability of `(1 + ‖z‖)² η(z)` via `SchwartzMap.integrable_pow_mul`
  have hη_mom2 : Integrable (fun z : ℝᵈ ↦ (1 + ‖z‖) ^ 2 * η z) volume := by
    obtain ⟨CG, _hCG_pos, hCG⟩ := G₀.decay 0 0
    have hCG_bd : ∀ z : ℝᵈ, ‖G₀ z‖ ≤ CG := fun z ↦ by
      simpa [norm_iteratedFDeriv_zero] using hCG z
    have h0 : Integrable (fun z : ℝᵈ ↦ ‖G₀ z‖) volume := G₀.integrable.norm
    have h2 : Integrable (fun z : ℝᵈ ↦ ‖z‖ ^ 2 * ‖G₀ z‖) volume :=
      G₀.integrable_pow_mul volume 2
    refine ((h0.add h2).const_mul (2 * c_η * CG)).mono'
      (((continuous_const.add continuous_norm).pow 2).mul hη_cont).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hη_nn z))]
    dsimp only [Pi.add_apply]
    have hsq1 : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    have hGsq : ‖G₀ z‖ ^ 2 ≤ CG * ‖G₀ z‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hCG_bd z) (norm_nonneg _)
    have h1 : (1 + ‖z‖) ^ 2 * η z ≤ (2 * (1 + ‖z‖ ^ 2)) * (c_η * (CG * ‖G₀ z‖)) := by
      dsimp only [η]
      exact mul_le_mul hsq1 (mul_le_mul_of_nonneg_left hGsq hc_η_pos.le)
        (mul_nonneg hc_η_pos.le (sq_nonneg _)) (by positivity)
    linarith
  let c_lo : ℝ := ∫ z : ℝᵈ, ((1 + ‖z‖) ^ 2)⁻¹ * η z
  let C_hi : ℝ := ∫ z : ℝᵈ, (1 + ‖z‖) ^ 2 * η z
  have hη_lo_int : Integrable (fun z : ℝᵈ ↦ ((1 + ‖z‖) ^ 2)⁻¹ * η z) volume := by
    refine hη_int.mono'
      ((((continuous_const.add continuous_norm).pow 2).inv₀
        (fun z ↦ pow_ne_zero 2 (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]))).mul
        hη_cont).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hη_nn z))]
    have hinv : ((1 + ‖z‖) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg z]))
    calc ((1 + ‖z‖) ^ 2)⁻¹ * η z ≤ 1 * η z := mul_le_mul_of_nonneg_right hinv (hη_nn z)
      _ = η z := one_mul _
  have hc_lo_pos : 0 < c_lo := by
    have hex_pos : ∃ z₀ : ℝᵈ, 0 < η z₀ := by
      by_contra h
      push Not at h
      have h0 : ∫ z : ℝᵈ, η z = 0 := by
        have hzero : η = fun _ ↦ 0 := funext fun z ↦ le_antisymm (h z) (hη_nn z)
        rw [hzero, integral_zero]
      linarith
    rcases hex_pos with ⟨z₀, hz₀⟩
    let φ : ℝᵈ → ℝ := fun z ↦ ((1 + ‖z‖) ^ 2)⁻¹ * η z
    have hφ_cont : Continuous φ :=
      (((continuous_const.add continuous_norm).pow 2).inv₀
        (fun z ↦ pow_ne_zero 2 (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]))).mul
        hη_cont
    have hφ_z₀ : 0 < φ z₀ := mul_pos (by positivity) hz₀
    have hnhds : ∀ᶠ z in 𝓝 z₀, φ z₀ / 2 < φ z :=
      hφ_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hφ_z₀))
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε_pos, hball⟩
    have hvol_pos : 0 < volume.real (ball z₀ ε) := by
      have hpos : 0 < volume (ball z₀ ε) :=
        isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self hε_pos⟩
      have hfin : volume (ball z₀ ε) < ⊤ :=
        (isCompact_closedBall z₀ ε).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)
      exact ENNReal.toReal_pos hpos.ne' hfin.ne
    have hfin : volume (ball z₀ ε) ≠ ⊤ :=
      ((isCompact_closedBall z₀ ε).measure_lt_top.trans_le'
        (measure_mono ball_subset_closedBall)).ne
    have h1 := MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := hfin))
      hη_lo_int.integrableOn measurableSet_ball (fun z hz ↦ (hball hz).le)
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ z in ball z₀ ε, φ z ≤ c_lo :=
      MeasureTheory.setIntegral_le_integral hη_lo_int
        (Eventually.of_forall fun z ↦ mul_nonneg (by positivity) (hη_nn z))
    have hprod_pos : 0 < volume.real (ball z₀ ε) * (φ z₀ / 2) :=
      mul_pos hvol_pos (half_pos hφ_z₀)
    linarith
  have hC_hi_pos : 0 < C_hi := by
    have hle : 1 ≤ C_hi := by
      rw [← hη_one]
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall hη_nn) hη_mom2
        (Eventually.of_forall fun z ↦ ?_)
      have h1 : 1 ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
      calc η z = 1 * η z := (one_mul _).symm
        _ ≤ (1 + ‖z‖) ^ 2 * η z := mul_le_mul_of_nonneg_right h1 (hη_nn z)
    linarith
  refine ⟨η, c_lo, C_hi, hη_cont, hη_nn, hη_int, hη_one, hc_lo_pos, hC_hi_pos,
    hη_mom2, rfl, rfl, fun R hR y ↦ ?_⟩
  -- Build scaled/shifted Schwartz factor `G := 𝓕⁻ g_{R, y}`
  have hRd_pos : 0 < R ^ d := pow_pos hR d
  have hsqR_pos : 0 < Real.sqrt (R ^ d) := Real.sqrt_pos.mpr hRd_pos
  let coef : ℂ := ((Real.sqrt c_η * Real.sqrt (R ^ d) : ℝ) : ℂ)
  let gRyFun : ℝᵈ → ℂ := fun ζ ↦
    coef * ((Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) * (b (R • ζ) : ℂ))
  have hgRy_sm : ContDiff ℝ (⊤ : ℕ∞) gRyFun := by
    have hchar_sm : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : ℝᵈ ↦ (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ)) := by
      have heq : (fun ζ : ℝᵈ ↦ (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ)) =
          fun ζ ↦ Complex.exp ((2 * Real.pi * Complex.I) * ((-⟪y, ζ⟫_ℝ : ℝ) : ℂ)) := by
        ext ζ; simp [Real.fourierChar_apply]; congr 1; ring
      rw [heq]
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : ℝᵈ ↦ -⟪y, ζ⟫_ℝ) :=
        (innerSL ℝ y).contDiff.neg
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin)).cexp
    have hbR_sm : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : ℝᵈ ↦ (b (R • ζ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_const_smul R))
    exact contDiff_const.mul (hchar_sm.mul hbR_sm)
  have hgRy_supp : ∀ ζ : ℝᵈ, (1 / (3 * R)) < ‖ζ‖ → gRyFun ζ = 0 := by
    intro ζ hζ
    have hRζ : (1 / 3 : ℝ) < ‖R • ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      have hmul := mul_lt_mul_of_pos_left hζ hR
      have hcancel : R * (1 / (3 * R)) = 1 / 3 := by field_simp [hR.ne']
      linarith
    have hnot : R • ζ ∉ closedBall (0 : ℝᵈ) (1 / 3) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hb0 : b (R • ζ) = 0 := by
      by_contra hne
      have hmem : R • ζ ∈ tsupport b := subset_tsupport b hne
      rw [b.tsupport_eq] at hmem
      exact hnot hmem
    simp [gRyFun, hb0]
  have hgRy_cs : HasCompactSupport gRyFun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝᵈ) (1 / (3 * R))) fun ζ hζ ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hζ (hgRy_supp ζ hlt)
  let gRy : 𝓢(ℝᵈ, ℂ) := hgRy_cs.toSchwartzMap hgRy_sm
  let G : 𝓢(ℝᵈ, ℂ) := 𝓕⁻ gRy
  refine ⟨G, fun x ↦ ?_, fun ζ hζ ↦ ?_⟩
  · -- Compute `G x = √c_η * (√(R^d))⁻¹ * G₀ (R⁻¹ • (x - y))`
    have hGx : G x = ((Real.sqrt c_η * (Real.sqrt (R ^ d))⁻¹ : ℝ) : ℂ) *
        G₀ (R⁻¹ • (x - y)) := by
      change (𝓕⁻ gRy) x = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      have h1 : ∫ ζ : ℝᵈ, (Real.fourierChar (⟪ζ, x⟫_ℝ)) • (gRy : ℝᵈ → ℂ) ζ =
          coef * ∫ ζ : ℝᵈ, (Real.fourierChar (⟪R • ζ, R⁻¹ • (x - y)⟫_ℝ)) • (b (R • ζ) : ℂ) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        change (Real.fourierChar (⟪ζ, x⟫_ℝ)) • gRyFun ζ = _
        dsimp only [gRyFun]
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
        have hinner : ⟪R • ζ, R⁻¹ • (x - y)⟫_ℝ = ⟪ζ, x⟫_ℝ + -⟪y, ζ⟫_ℝ := by
          rw [inner_smul_left, inner_smul_right, inner_sub_right]
          simp only [conj_trivial]
          have hcancel : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
          rw [← mul_assoc, hcancel, one_mul, real_inner_comm y ζ]
          ring
        rw [hinner, AddChar.map_add_eq_mul]
        push_cast; ring
      rw [h1]
      have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝᵈ)
        (fun ξ : ℝᵈ ↦ (Real.fourierChar (⟪ξ, R⁻¹ • (x - y)⟫_ℝ)) • (b ξ : ℂ)) R (hR := hR.le)
      rw [finrank_euclideanSpace_fin] at hcomp
      rw [hcomp, Complex.real_smul, Complex.ofReal_inv]
      have hG₀_eval : ∫ ξ : ℝᵈ, (Real.fourierChar (⟪ξ, R⁻¹ • (x - y)⟫_ℝ)) • (b ξ : ℂ) =
          G₀ (R⁻¹ • (x - y)) := by
        change _ = (𝓕⁻ gS) (R⁻¹ • (x - y))
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        rfl
      rw [hG₀_eval, ← mul_assoc]
      congr 1
      dsimp only [coef]
      have hreal : Real.sqrt c_η * Real.sqrt (R ^ d) * (R ^ d)⁻¹ =
          Real.sqrt c_η * (Real.sqrt (R ^ d))⁻¹ := by
        have h1 : Real.sqrt (R ^ d) * (R ^ d)⁻¹ = (Real.sqrt (R ^ d))⁻¹ := by
          have hprod : Real.sqrt (R ^ d) * (R ^ d)⁻¹ * Real.sqrt (R ^ d) = 1 := by
            rw [mul_right_comm, Real.mul_self_sqrt hRd_pos.le, mul_inv_cancel₀ hRd_pos.ne']
          exact eq_inv_of_mul_eq_one_left hprod
        rw [mul_assoc, h1]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hreal]
    rw [hGx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      inv_pow, Real.sq_sqrt hc_η_pos.le, Real.sq_sqrt hRd_pos.le]
    dsimp only [η]; ring
  · have hFG : (𝓕 G : 𝓢(ℝᵈ, ℂ)) = gRy := fourier_fourierInv_eq gRy
    rw [hFG]
    exact hgRy_supp ζ hζ

/-! ### 2. Fourier localization of smoothed-weight products -/

/-- If `f ∈ L²(ℝᵈ)` has `𝓕 f = 0` a.e. outside `Y`, and `W_R = w_R * η_R` is the convolution of a
continuous bounded weight `0 ≤ w_R ≤ 1` with the scaled bandlimited probability kernel `η_R`, then
`𝓕 (W_R · f) = 0` a.e. outside the open thickening `Metric.thickening R⁻¹ Y`. -/
lemma fourier_smoothed_weight_vanish
    {η : ℝᵈ → ℝ} (hη_cont : Continuous η) (hη_nn : ∀ z, 0 ≤ η z)
    (hη_int : Integrable η volume) (hη_one : ∫ z : ℝᵈ, η z = 1)
    {R : ℝ} (hR : 0 < R)
    (hfact : ∀ y : ℝᵈ, ∃ G : 𝓢(ℝᵈ, ℂ),
      (∀ x : ℝᵈ, (R ^ d)⁻¹ * η (R⁻¹ • (x - y)) = ‖G x‖ ^ 2) ∧
      (∀ ζ : ℝᵈ, (1 / (3 * R)) < ‖ζ‖ → (𝓕 G) ζ = 0))
    {w_R : ℝᵈ → ℝ} (hw_cont : Continuous w_R) (hw_bd : ∀ x, 0 ≤ w_R x ∧ w_R x ≤ 1)
    {Y : Set ℝᵈ} (hY_meas : MeasurableSet Y)
    {f : Lp ℂ 2 (volume : Measure ℝᵈ)}
    (hF_van : (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0) :
    let W_R : ℝᵈ → ℝ := fun x ↦ ∫ z : ℝᵈ, w_R (x - R • z) * η z
    ∃ hW_mem : MemLp (fun x : ℝᵈ ↦ (W_R x : ℂ) * (f : ℝᵈ → ℂ) x) 2 volume,
      (𝓕 (hW_mem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict
        (Metric.thickening R⁻¹ Y)ᶜ] 0 := by
  intro W_R
  have hRd_pos : 0 < R ^ d := pow_pos hR d
  have hW_bd : ∀ x : ℝᵈ, 0 ≤ W_R x ∧ W_R x ≤ 1 := by
    intro x
    refine ⟨integral_nonneg fun z ↦ mul_nonneg (hw_bd _).1 (hη_nn z), ?_⟩
    calc W_R x ≤ ∫ z : ℝᵈ, η z :=
          MeasureTheory.integral_mono_of_nonneg
            (Eventually.of_forall fun z ↦ mul_nonneg (hw_bd _).1 (hη_nn z)) hη_int
            (Eventually.of_forall fun z ↦ by
              calc w_R (x - R • z) * η z ≤ 1 * η z :=
                    mul_le_mul_of_nonneg_right (hw_bd _).2 (hη_nn z)
                _ = η z := one_mul _)
      _ = 1 := hη_one
  have hW_meas : AEStronglyMeasurable W_R volume := by
    have hcont : Continuous (fun p : ℝᵈ × ℝᵈ ↦ w_R (p.1 - R • p.2) * η p.2) :=
      (hw_cont.comp (continuous_fst.sub (continuous_snd.const_smul R))).mul
        (hη_cont.comp continuous_snd)
    exact hcont.aestronglyMeasurable.integral_prod_right'
  have hW_mem : MemLp (fun x : ℝᵈ ↦ (W_R x : ℂ) * (f : ℝᵈ → ℂ) x) 2 volume := by
    refine (Lp.memLp f).mono
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hW_meas).mul
        (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_bd x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW_bd x).2
  refine ⟨hW_mem, ?_⟩
  let Wf : Lp ℂ 2 (volume : Measure ℝᵈ) := hW_mem.toLp _
  let Y_R : Set ℝᵈ := Metric.thickening R⁻¹ Y
  have hYR_meas : MeasurableSet Y_R := Metric.isOpen_thickening.measurableSet
  have hv_mem : MemLp (Y_Rᶜ.indicator ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ)) 2 volume :=
    (Lp.memLp (𝓕 Wf)).indicator hYR_meas.compl.nullMeasurableSet
  let v : Lp ℂ 2 (volume : Measure ℝᵈ) := hv_mem.toLp _
  let u : Lp ℂ 2 (volume : Measure ℝᵈ) := 𝓕⁻ v
  -- Rewrite `W_R x` as `∫ y, w_R y * ((R^d)⁻¹ * η (R⁻¹ • (x - y)))`
  have hW_conv : ∀ x : ℝᵈ,
      W_R x = ∫ y : ℝᵈ, w_R y * ((R ^ d)⁻¹ * η (R⁻¹ • (x - y))) := by
    intro x
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝᵈ)
      (fun t : ℝᵈ ↦ w_R (x - t) * η (R⁻¹ • t)) R (hR := hR.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have h1 : W_R x = (R ^ d)⁻¹ * ∫ t : ℝᵈ, w_R (x - t) * η (R⁻¹ • t) := by
      dsimp only [W_R]
      have heq : (fun z : ℝᵈ ↦ w_R (x - R • z) * η z) =
          fun z ↦ w_R (x - R • z) * η (R⁻¹ • (R • z)) := by
        ext z; rw [inv_smul_smul₀ hR.ne']
      rw [heq, hcomp]
    rw [h1, ← MeasureTheory.integral_const_mul]
    have hsub := integral_sub_left_eq_self
      (fun t : ℝᵈ ↦ (R ^ d)⁻¹ * (w_R (x - t) * η (R⁻¹ • t))) volume x
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [sub_sub_cancel]; ring
  -- Show `⟪𝓕 Wf, v⟫_ℂ = 0` via Fubini + Plancherel on each `G_{R, y}`
  have hinner_zero : ⟪𝓕 Wf, v⟫_ℂ = 0 := by
    have h1 : ⟪𝓕 Wf, v⟫_ℂ = ⟪Wf, u⟫_ℂ := by
      rw [← Lp.inner_fourier_eq Wf u]
      dsimp only [u]; rw [fourier_fourierInv_eq]
    rw [h1, L2.inner_def]
    have h2 : ∫ x : ℝᵈ, ⟪(Wf : ℝᵈ → ℂ) x, (u : ℝᵈ → ℂ) x⟫_ℂ =
        ∫ x : ℝᵈ, (W_R x : ℂ) * (starRingEnd ℂ ((f : ℝᵈ → ℂ) x) * (u : ℝᵈ → ℂ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hW_mem] with x hx
      rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    rw [h2]
    have hpush : ∀ x : ℝᵈ,
        (W_R x : ℂ) * (starRingEnd ℂ ((f : ℝᵈ → ℂ) x) * (u : ℝᵈ → ℂ) x) =
          ∫ y : ℝᵈ, ((w_R y : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (x - y)) : ℝ) : ℂ)) *
            (starRingEnd ℂ ((f : ℝᵈ → ℂ) x) * (u : ℝᵈ → ℂ) x) := by
      intro x
      rw [hW_conv x, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    simp_rw [hpush]
    have hjoint : Integrable (fun p : ℝᵈ × ℝᵈ ↦
        ((w_R p.2 : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2)) : ℝ) : ℂ)) *
          (starRingEnd ℂ ((f : ℝᵈ → ℂ) p.1) * (u : ℝᵈ → ℂ) p.1)) (volume.prod volume) := by
      have hmeas_prod : AEStronglyMeasurable (fun p : ℝᵈ × ℝᵈ ↦
          ((w_R p.2 : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2)) : ℝ) : ℂ)) *
            (starRingEnd ℂ ((f : ℝᵈ → ℂ) p.1) * (u : ℝᵈ → ℂ) p.1)) (volume.prod volume) := by
        have hm1 : Continuous (fun p : ℝᵈ × ℝᵈ ↦
            (w_R p.2 : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2)) : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.comp (hw_cont.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp (continuous_const.mul
              (hη_cont.comp ((continuous_fst.sub continuous_snd).const_smul R⁻¹))))
        have hm2 : AEStronglyMeasurable
            (fun p : ℝᵈ × ℝᵈ ↦ starRingEnd ℂ ((f : ℝᵈ → ℂ) p.1) * (u : ℝᵈ → ℂ) p.1)
            (volume.prod volume) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).mul
            ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)
        exact hm1.aestronglyMeasurable.mul hm2
      have hηR_int : Integrable (fun z : ℝᵈ ↦ (R ^ d)⁻¹ * η (R⁻¹ • z)) volume := by
        have h := (MeasureTheory.integrable_comp_smul_iff volume η (inv_ne_zero hR.ne')).mpr hη_int
        exact h.const_mul (R ^ d)⁻¹
      have hfu_int : Integrable (fun x : ℝᵈ ↦ ‖(f : ℝᵈ → ℂ) x‖ * ‖(u : ℝᵈ → ℂ) x‖) volume :=
        (Lp.memLp f).norm.integrable_mul (Lp.memLp u).norm
      have hdom : Integrable (fun p : ℝᵈ × ℝᵈ ↦
          ((R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2))) * (‖(f : ℝᵈ → ℂ) p.1‖ * ‖(u : ℝᵈ → ℂ) p.1‖))
          (volume.prod volume) := by
        have hcomp : Integrable (fun q : ℝᵈ × ℝᵈ ↦
            ((R ^ d)⁻¹ * η (R⁻¹ • q.2)) * (‖(f : ℝᵈ → ℂ) q.1‖ * ‖(u : ℝᵈ → ℂ) q.1‖))
            (volume.prod volume) :=
          (hfu_int.mul_prod hηR_int).congr (Eventually.of_forall fun q ↦ mul_comm _ _)
        let sh : ℝᵈ × ℝᵈ → ℝᵈ × ℝᵈ := fun p ↦ (p.1, p.1 - p.2)
        have hmp_sh : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
          have h1 := measurePreserving_prod_sub (volume : Measure ℝᵈ) (volume : Measure ℝᵈ)
          have hneg : MeasurePreserving (fun p : ℝᵈ × ℝᵈ ↦ (p.1, -p.2))
              (volume.prod volume) (volume.prod volume) :=
            (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
          have hcomp_eq : sh = (fun p : ℝᵈ × ℝᵈ ↦ (p.1, -p.2)) ∘ (fun p ↦ (p.1, p.2 - p.1)) := by
            ext ⟨a, b⟩ <;> simp [sh]
          rw [hcomp_eq]
          exact hneg.comp h1
        exact hmp_sh.integrable_comp_of_integrable hcomp
      refine hdom.mono' hmeas_prod (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hw_bd _).1,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hRd_pos.le) (hη_nn _)),
        Complex.norm_conj]
      have hle : w_R p.2 * ((R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2))) ≤
          (R ^ d)⁻¹ * η (R⁻¹ • (p.1 - p.2)) :=
        mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hRd_pos.le) (hη_nn _)) (hw_bd _).2
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [MeasureTheory.integral_integral_swap hjoint]
    -- Show the inner `x`-integral vanishes for EVERY `y : ℝᵈ`
    have hinner_y_zero : ∀ y : ℝᵈ,
        ∫ x : ℝᵈ, ((w_R y : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (x - y)) : ℝ) : ℂ)) *
          (starRingEnd ℂ ((f : ℝᵈ → ℂ) x) * (u : ℝᵈ → ℂ) x) = 0 := by
      intro y
      obtain ⟨G, hG_sq, hG_supp⟩ := hfact y
      obtain ⟨hGf_mem, hF_Gf⟩ := fourier_mul_schwartz_ae G f
      obtain ⟨hGu_mem, hF_Gu⟩ := fourier_mul_schwartz_ae G u
      have hpull : (fun x : ℝᵈ ↦ ((w_R y : ℂ) * (((R ^ d)⁻¹ * η (R⁻¹ • (x - y)) : ℝ) : ℂ)) *
          (starRingEnd ℂ ((f : ℝᵈ → ℂ) x) * (u : ℝᵈ → ℂ) x)) =
          fun x ↦ (w_R y : ℂ) * (starRingEnd ℂ (G x * (f : ℝᵈ → ℂ) x) *
            (G x * (u : ℝᵈ → ℂ) x)) := by
        ext x
        rw [hG_sq x, map_mul]
        have hnorm_sq : ((‖G x‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (G x) * G x := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hnorm_sq]; ring
      rw [hpull, MeasureTheory.integral_const_mul]
      have hinner_G : ∫ x : ℝᵈ, starRingEnd ℂ (G x * (f : ℝᵈ → ℂ) x) * (G x * (u : ℝᵈ → ℂ) x) =
          ⟪hGf_mem.toLp _, hGu_mem.toLp _⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hGf_mem, MemLp.coeFn_toLp hGu_mem] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, mul_comm]
      rw [hinner_G, ← Lp.inner_fourier_eq, L2.inner_def]
      have hFf_out : ∀ᵐ ζ : ℝᵈ ∂volume, ζ ∉ Y →
          ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ = 0 := by
        have h := (ae_restrict_iff' hY_meas.compl).mp hF_van
        filter_upwards [h] with ζ hζ hnotY; exact hζ hnotY
      have hFu_ae : ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume]
          Y_Rᶜ.indicator ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) := by
        dsimp only [u]; rw [fourier_fourierInv_eq]
        exact MemLp.coeFn_toLp hv_mem
      have hzero_int : ∫ ξ : ℝᵈ,
          ⟪((𝓕 (hGf_mem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ,
            ((𝓕 (hGu_mem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ⟫_ℂ = 0 := by
        have hzero_ae : (fun ξ : ℝᵈ ↦
            ⟪((𝓕 (hGf_mem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ,
              ((𝓕 (hGu_mem.toLp _) : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ⟫_ℂ) =ᵐ[volume]
            fun _ ↦ (0 : ℂ) := by
          filter_upwards [hF_Gf, hF_Gu] with ξ hξ1 hξ2
          rw [hξ1, hξ2]
          by_cases hnear : ∃ y₀ ∈ Y, dist ξ y₀ ≤ 1 / (3 * R)
          · -- Second convolution vanishes because every contributing `ζ` lies in `Y_R`
            rcases hnear with ⟨y₀, hy₀Y, hdist⟩
            have hconv2 : ∫ ζ : ℝᵈ, (𝓕 G) (ξ - ζ) *
                ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ = 0 := by
              have h0 : (fun ζ : ℝᵈ ↦ (𝓕 G) (ξ - ζ) *
                  ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) =ᵐ[volume]
                  fun _ ↦ (0 : ℂ) := by
                filter_upwards [hFu_ae] with ζ hζ
                rw [hζ]
                by_cases hsmall : ‖ξ - ζ‖ ≤ 1 / (3 * R)
                · have hζYR : ζ ∈ Y_R := by
                    rw [Metric.mem_thickening_iff]
                    refine ⟨y₀, hy₀Y, ?_⟩
                    have htri : dist ζ y₀ ≤ dist ζ ξ + dist ξ y₀ := dist_triangle ζ ξ y₀
                    have h1 : dist ζ ξ = ‖ξ - ζ‖ := by rw [dist_comm, dist_eq_norm]
                    have hlt : 1 / (3 * R) + 1 / (3 * R) < R⁻¹ := by
                      have : R⁻¹ = 3 * (1 / (3 * R)) := by field_simp [hR.ne']
                      have hpos3 : (0 : ℝ) < 1 / (3 * R) :=
                        div_pos zero_lt_one (mul_pos (by norm_num) hR)
                      linarith
                    linarith
                  simp [Set.indicator_of_notMem (show ζ ∉ Y_Rᶜ from not_not.mpr hζYR)]
                · push Not at hsmall
                  rw [hG_supp (ξ - ζ) hsmall, zero_mul]
              rw [integral_congr_ae h0, integral_zero]
            rw [hconv2, inner_zero_right]
          · -- First convolution vanishes because `ξ - ζ` lies outside `closedBall 0 (1 / (3 R))`
            push Not at hnear
            have hconv1 : ∫ ζ : ℝᵈ, (𝓕 G) (ξ - ζ) *
                ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ = 0 := by
              have h0 : (fun ζ : ℝᵈ ↦ (𝓕 G) (ξ - ζ) *
                  ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) =ᵐ[volume]
                  fun _ ↦ (0 : ℂ) := by
                filter_upwards [hFf_out] with ζ hζ
                by_cases hζY : ζ ∈ Y
                · have hgt : 1 / (3 * R) < ‖ξ - ζ‖ := by
                    rw [← dist_eq_norm]; exact hnear ζ hζY
                  rw [hG_supp (ξ - ζ) hgt, zero_mul]
                · rw [hζ hζY, mul_zero]
              rw [integral_congr_ae h0, integral_zero]
            rw [hconv1, inner_zero_left]
        rw [integral_congr_ae hzero_ae, integral_zero]
      rw [hzero_int, mul_zero]
    simp_rw [hinner_y_zero]
    exact integral_zero _ _
  -- Deduce `∫_{Y_Rᶜ} ‖𝓕 Wf‖² = 0`, hence `𝓕 Wf =ᵐ 0` on `Y_Rᶜ`
  have hv_norm_zero : ‖v‖ = 0 := by
    have hinner_v : ⟪v, v⟫_ℂ = 0 := by
      rw [← hinner_zero, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hv_mem] with ξ hξ
      rw [hξ]
      by_cases hξc : ξ ∈ Y_Rᶜ <;> simp [hξc]
    exact norm_eq_zero.mpr (inner_self_eq_zero.mp hinner_v)
  have hv_zero : v = 0 := norm_eq_zero.mp hv_norm_zero
  have hzero_all :
      Y_Rᶜ.indicator ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [MemLp.coeFn_toLp hv_mem, Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ)] with ξ h1 h2
    change (v : ℝᵈ → ℂ) ξ = _ at h1
    rw [← h1, hv_zero, h2]
  change (𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Y_Rᶜ] 0
  refine (ae_restrict_iff' hYR_meas.compl).mpr ?_
  filter_upwards [hzero_all] with ξ hξ hξc
  simpa [Set.indicator_of_mem hξc] using hξ

/-! ### 3. Multiscale energy contraction and Cohen's Theorem 1.1 -/

/-- Pointwise equivalence between the inverse-distance weight `w_R(x) = (1 + infDist(x, X)/R)⁻²`
and its convolution `W_R(x) = ∫ w_R(x - R z) η(z) dz` against a probability kernel `η` with
finite second moment. -/
private lemma smoothed_weight_equiv
    {c_lo C_hi R : ℝ} {η : ℝᵈ → ℝ} {X : Set ℝᵈ}
    (hR_pos : 0 < R) (hη_cont : Continuous η) (hη_nn : ∀ z, 0 ≤ η z)
    (hη_int : Integrable η volume)
    (hη_mom2 : Integrable (fun z : ℝᵈ ↦ (1 + ‖z‖) ^ 2 * η z) volume)
    (hc_lo_eq : ∫ z : ℝᵈ, ((1 + ‖z‖) ^ 2)⁻¹ * η z = c_lo)
    (hC_hi_eq : ∫ z : ℝᵈ, (1 + ‖z‖) ^ 2 * η z = C_hi)
    (x : ℝᵈ) :
    let wR := fun y : ℝᵈ ↦ ((1 + Metric.infDist y X / R) ^ 2)⁻¹
    c_lo * wR x ≤ (∫ z : ℝᵈ, wR (x - R • z) * η z) ∧
      (∫ z : ℝᵈ, wR (x - R • z) * η z) ≤ C_hi * wR x := by
  intro wR
  have hwR_cont : Continuous wR :=
    ((continuous_const.add ((Metric.continuous_infDist_pt X).div_const R)).pow 2).inv₀
      (fun y ↦ pow_ne_zero 2 (by
        dsimp only [Pi.add_apply]
        have : 0 ≤ Metric.infDist y X / R := div_nonneg Metric.infDist_nonneg hR_pos.le
        linarith))
  have hwR_bd : ∀ y : ℝᵈ, 0 ≤ wR y ∧ wR y ≤ 1 := fun y ↦ by
    have hnn : 0 ≤ Metric.infDist y X / R := div_nonneg Metric.infDist_nonneg hR_pos.le
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  have hinf_x_nn : 0 ≤ Metric.infDist x X / R := div_nonneg Metric.infDist_nonneg hR_pos.le
  have hpt_lo : ∀ z : ℝᵈ, ((1 + ‖z‖) ^ 2)⁻¹ * η z * wR x ≤ wR (x - R • z) * η z := by
    intro z
    have hinf_z_nn : 0 ≤ Metric.infDist (x - R • z) X / R :=
      div_nonneg Metric.infDist_nonneg hR_pos.le
    have htri : Metric.infDist (x - R • z) X ≤ Metric.infDist x X + R * ‖z‖ := by
      have h := Metric.infDist_le_infDist_add_dist (x := x - R • z) (y := x) (s := X)
      have hdist : dist (x - R • z) x = R * ‖z‖ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le]
      linarith
    have h1 : 1 + Metric.infDist (x - R • z) X / R ≤
        (1 + Metric.infDist x X / R) * (1 + ‖z‖) := by
      have hdiv : Metric.infDist (x - R • z) X / R ≤ Metric.infDist x X / R + ‖z‖ := by
        have := div_le_div_of_nonneg_right htri hR_pos.le
        rw [add_div, mul_div_cancel_left₀ _ hR_pos.ne'] at this; exact this
      nlinarith [norm_nonneg z]
    have hsq : (1 + Metric.infDist (x - R • z) X / R) ^ 2 ≤
        (1 + Metric.infDist x X / R) ^ 2 * (1 + ‖z‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 2
    have hinv : ((1 + ‖z‖) ^ 2)⁻¹ * wR x ≤ wR (x - R • z) := by
      dsimp only [wR]
      rw [← mul_inv, mul_comm ((1 + ‖z‖) ^ 2)]
      exact inv_anti₀ (pow_pos (by linarith) 2) hsq
    calc ((1 + ‖z‖) ^ 2)⁻¹ * η z * wR x
        = (((1 + ‖z‖) ^ 2)⁻¹ * wR x) * η z := by ring
      _ ≤ wR (x - R • z) * η z := mul_le_mul_of_nonneg_right hinv (hη_nn z)
  have hpt_hi : ∀ z : ℝᵈ, wR (x - R • z) * η z ≤ (1 + ‖z‖) ^ 2 * η z * wR x := by
    intro z
    have hinf_z_nn : 0 ≤ Metric.infDist (x - R • z) X / R :=
      div_nonneg Metric.infDist_nonneg hR_pos.le
    have htri : Metric.infDist x X ≤ Metric.infDist (x - R • z) X + R * ‖z‖ := by
      have h := Metric.infDist_le_infDist_add_dist (x := x) (y := x - R • z) (s := X)
      have hdist : dist x (x - R • z) = R * ‖z‖ := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR_pos.le]
      linarith
    have h1 : 1 + Metric.infDist x X / R ≤
        (1 + Metric.infDist (x - R • z) X / R) * (1 + ‖z‖) := by
      have hdiv : Metric.infDist x X / R ≤ Metric.infDist (x - R • z) X / R + ‖z‖ := by
        have := div_le_div_of_nonneg_right htri hR_pos.le
        rw [add_div, mul_div_cancel_left₀ _ hR_pos.ne'] at this; exact this
      nlinarith [norm_nonneg z]
    have hsq : (1 + Metric.infDist x X / R) ^ 2 ≤
        (1 + Metric.infDist (x - R • z) X / R) ^ 2 * (1 + ‖z‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 2
    have hinv : wR (x - R • z) ≤ (1 + ‖z‖) ^ 2 * wR x := by
      dsimp only [wR]
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) 2),
        inv_mul_le_iff₀ (pow_pos (by linarith) 2)]
      exact hsq
    calc wR (x - R • z) * η z ≤ ((1 + ‖z‖) ^ 2 * wR x) * η z :=
          mul_le_mul_of_nonneg_right hinv (hη_nn z)
      _ = (1 + ‖z‖) ^ 2 * η z * wR x := by ring
  have hint_W : Integrable (fun z : ℝᵈ ↦ wR (x - R • z) * η z) volume := by
    refine hη_int.mono' ((hwR_cont.comp
      (continuous_const.sub (continuous_id.const_smul R))).mul
      hη_cont).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwR_bd _).1 (hη_nn z))]
    exact mul_le_of_le_one_left (hη_nn z) (hwR_bd _).2
  constructor
  · rw [← hc_lo_eq, ← MeasureTheory.integral_mul_const]
    exact MeasureTheory.integral_mono_of_nonneg
      (Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg (by positivity) (hη_nn z)) (hwR_bd x).1)
      hint_W (Eventually.of_forall hpt_lo)
  · rw [← hC_hi_eq, ← MeasureTheory.integral_mul_const]
    exact MeasureTheory.integral_mono_of_nonneg
      (Eventually.of_forall fun z ↦ mul_nonneg (hwR_bd _).1 (hη_nn z))
      (hη_mom2.mul_const (wR x)) (Eventually.of_forall hpt_hi)

/-- Pointwise drop of the squared inverse-distance weight when refining scale `R` to `R / L`:
always nonincreasing, and at most `1 / 2` on `R • ⋃ n, closedBall (x_n n) (w / 2)` when every
`closedBall (x_n n) w` is disjoint from `R⁻¹ • X` and `L ≥ 2 + 8 / w`. -/
private lemma wScale_drop_on_balls
    {w L R : ℝ} {X : Set ℝᵈ} {x_n : (Fin d → ℤ) → ℝᵈ}
    (hw_pos : 0 < w) (hL_gt1 : 1 < L) (hL_ge_w : 2 + 8 / w ≤ L) (hR_pos : 0 < R)
    (hX_ne : X.Nonempty)
    (hx_disj : ∀ n : Fin d → ℤ, closedBall (x_n n) w ∩ (R⁻¹ • X) = ∅) :
    let wScale := fun r (x : ℝᵈ) ↦ ((1 + Metric.infDist x X / r) ^ 2)⁻¹
    let U' := ⋃ n : Fin d → ℤ, closedBall (x_n n) (w / 2)
    (∀ x : ℝᵈ, (wScale (R / L) x) ^ 2 ≤ (wScale R x) ^ 2) ∧
    (∀ x ∈ R • U', (wScale (R / L) x) ^ 2 ≤ (1 / 2 : ℝ) * (wScale R x) ^ 2) := by
  intro wScale U'
  have hL_pos : 0 < L := by linarith
  have hRL_pos : 0 < R / L := div_pos hR_pos hL_pos
  have hwScale_nn : ∀ r : ℝ, 0 < r → ∀ x : ℝᵈ, 0 ≤ wScale r x := fun r hr x ↦ by
    have : 0 ≤ Metric.infDist x X / r := div_nonneg Metric.infDist_nonneg hr.le
    dsimp only [wScale]; positivity
  constructor
  · intro x
    have hinf_nn : 0 ≤ Metric.infDist x X / R := div_nonneg Metric.infDist_nonneg hR_pos.le
    refine pow_le_pow_left₀ (hwScale_nn (R / L) hRL_pos x) ?_ 2
    dsimp only [wScale]
    refine inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) ?_ 2)
    have h1 : Metric.infDist x X / R ≤ Metric.infDist x X / (R / L) := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      exact le_mul_of_one_le_left hinf_nn hL_gt1.le
    linarith
  · rintro _ ⟨z, hzU', rfl⟩
    rcases Set.mem_iUnion.mp hzU' with ⟨n, hzn⟩
    have hdist_ge : (w / 2) * R ≤ Metric.infDist (R • z) X := by
      rw [Metric.le_infDist hX_ne]
      intro p hpX
      have hp_not : R⁻¹ • p ∉ closedBall (x_n n) w := fun hmem ↦
        Set.eq_empty_iff_forall_notMem.mp (hx_disj n) (R⁻¹ • p)
          ⟨hmem, Set.smul_mem_smul_set hpX⟩
      rw [mem_closedBall, dist_eq_norm] at hzn hp_not
      push Not at hp_not
      have htri : ‖R⁻¹ • p - x_n n‖ ≤ ‖R⁻¹ • p - z‖ + ‖z - x_n n‖ := by
        have : R⁻¹ • p - x_n n = (R⁻¹ • p - z) + (z - x_n n) := by abel
        rw [this]; exact norm_add_le _ _
      have hdiff_gt : w / 2 < ‖R⁻¹ • p - z‖ := by linarith
      have hscale : dist (R • z) p = R * ‖R⁻¹ • p - z‖ := by
        rw [dist_comm, dist_eq_norm]
        have h1 : p - R • z = R • (R⁻¹ • p - z) := by
          rw [smul_sub, smul_inv_smul₀ hR_pos.ne']
        rw [h1, norm_smul, Real.norm_of_nonneg hR_pos.le]
      rw [hscale]; nlinarith
    let t : ℝ := Metric.infDist (R • z) X / R
    have ht_ge : w / 2 ≤ t := (le_div_iff₀ hR_pos).mpr hdist_ge
    have ht_nn : 0 ≤ t := by linarith
    have hLt : Metric.infDist (R • z) X / (R / L) = L * t := by
      dsimp only [t]; field_simp [hR_pos.ne', hL_pos.ne']
    have h2x : 2 * (1 + t) ≤ 1 + L * t := by
      have h1 : (2 + 8 / w) * t ≤ L * t := mul_le_mul_of_nonneg_right hL_ge_w ht_nn
      have h2 : (8 / w) * (w / 2) ≤ (8 / w) * t :=
        mul_le_mul_of_nonneg_left ht_ge (by positivity)
      have h3 : (8 / w) * (w / 2) = 4 := by field_simp [hw_pos.ne']; ring
      linarith
    have hinv_le : wScale (R / L) (R • z) ≤ (1 / 4 : ℝ) * wScale R (R • z) := by
      dsimp only [wScale]
      rw [hLt]
      have hsq : 4 * (1 + t) ^ 2 ≤ (1 + L * t) ^ 2 := by
        have : (2 * (1 + t)) ^ 2 ≤ (1 + L * t) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h2x 2
        linarith
      have h1 : ((1 + L * t) ^ 2)⁻¹ ≤ (4 * (1 + t) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq
      rw [mul_inv] at h1; linarith
    have hsq_le : (wScale (R / L) (R • z)) ^ 2 ≤ (1 / 16 : ℝ) * (wScale R (R • z)) ^ 2 := by
      calc (wScale (R / L) (R • z)) ^ 2
          ≤ ((1 / 4 : ℝ) * wScale R (R • z)) ^ 2 :=
            pow_le_pow_left₀ (hwScale_nn (R / L) hRL_pos _) hinv_le 2
        _ = (1 / 16 : ℝ) * (wScale R (R • z)) ^ 2 := by ring
    nlinarith [sq_nonneg (wScale R (R • z))]

/-- Single-scale energy contraction: for `100 h < R ≤ 1`, smoothing the inverse-distance weight
`w_R(x) = (1 + infDist(x, X) / R)⁻²` by `η_R` and applying the rescaled single-scale unique
continuation estimate contracts the weighted energy `E(R)` by `(1 - c₀)` at scale `R / L`. -/
private lemma multiscale_energy_step
    {ν w c₁ c_lo C_hi c₀ L h R : ℝ} {η : ℝᵈ → ℝ} {X Y : Set ℝᵈ}
    {f : Lp ℂ 2 (volume : Measure ℝᵈ)}
    (hν₀ : 0 < ν) (hw_pos : 0 < w) (hw_le14 : w ≤ 1 / 4) (hw_leν2 : w ≤ ν / 2)
    (hc₁_pos : 0 < c₁)
    (huqc : ∀ (h' : ℝ) (Y' : Set ℝᵈ), h' ∈ Set.Ioo (0 : ℝ) (1 / 100) →
      MeasurableSet Y' → Y' ⊆ cube (-2 * h'⁻¹) (2 * h'⁻¹) →
      PorousOnLines (ν / 2) (max 2 (4 / ν)) h'⁻¹ Y' →
      ∀ (x : (Fin d → ℤ) → ℝᵈ),
        (∀ n : Fin d → ℤ, closedBall (x n) (w / 2) ⊆ box (fun i ↦ (n i : ℝ)) 1) →
        ∀ (g : Lp ℂ 2 (volume : Measure ℝᵈ)),
          (𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Y'ᶜ] 0 →
          c₁ * ‖g‖ ≤
            (eLpNorm ((⋃ n : Fin d → ℤ, closedBall (x n) (w / 2)).indicator (g : ℝᵈ → ℂ))
              2 volume).toReal)
    (hη_cont : Continuous η) (hη_nn : ∀ z, 0 ≤ η z)
    (hη_int : Integrable η volume) (hη_one : ∫ z : ℝᵈ, η z = 1)
    (hc_lo_pos : 0 < c_lo) (hC_hi_pos : 0 < C_hi)
    (hη_mom2 : Integrable (fun z : ℝᵈ ↦ (1 + ‖z‖) ^ 2 * η z) volume)
    (hc_lo_eq : ∫ z : ℝᵈ, ((1 + ‖z‖) ^ 2)⁻¹ * η z = c_lo)
    (hC_hi_eq : ∫ z : ℝᵈ, (1 + ‖z‖) ^ 2 * η z = C_hi)
    (hfact : ∀ y : ℝᵈ, ∃ G : 𝓢(ℝᵈ, ℂ),
      (∀ x : ℝᵈ, (R ^ d)⁻¹ * η (R⁻¹ • (x - y)) = ‖G x‖ ^ 2) ∧
      (∀ ζ : ℝᵈ, (1 / (3 * R)) < ‖ζ‖ → (𝓕 G) ζ = 0))
    (hc₀_le_rat : c₀ ≤ (1 / 2) * (c₁ * c_lo / C_hi) ^ 2)
    (hL_gt1 : 1 < L) (hL_ge_w : 2 + 8 / w ≤ L)
    (hh_pos : 0 < h) (hR_gt : 100 * h < R) (hR_le1 : R ≤ 1)
    (hX_ne : X.Nonempty) (hXpor : PorousOnBalls ν h 1 X)
    (hY : MeasurableSet Y) (hYcube : Y ⊆ cube (-h⁻¹) h⁻¹) (hYpor : PorousOnLines ν 1 h⁻¹ Y)
    (hF_van : (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0) :
    (∫ x : ℝᵈ, ((1 + Metric.infDist x X / (R / L)) ^ 2)⁻¹ ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2) ≤
      (1 - c₀) *
        (∫ x : ℝᵈ, ((1 + Metric.infDist x X / R) ^ 2)⁻¹ ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2) := by
  classical
  have hL_pos : 0 < L := by linarith
  have hR_pos : 0 < R := by linarith
  have hRL_pos : 0 < R / L := div_pos hR_pos hL_pos
  let wScale : ℝ → ℝᵈ → ℝ := fun r x ↦ ((1 + Metric.infDist x X / r) ^ 2)⁻¹
  let E : ℝ → ℝ := fun r ↦ ∫ x : ℝᵈ, (wScale r x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2
  have hwScale_cont : ∀ r : ℝ, 0 < r → Continuous (wScale r) := fun r hr ↦
    ((continuous_const.add ((Metric.continuous_infDist_pt X).div_const r)).pow 2).inv₀
      (fun x ↦ pow_ne_zero 2 (by
        dsimp only [Pi.add_apply]
        have : 0 ≤ Metric.infDist x X / r := div_nonneg Metric.infDist_nonneg hr.le
        linarith))
  have hwScale_bd : ∀ r : ℝ, 0 < r → ∀ x : ℝᵈ, 0 ≤ wScale r x ∧ wScale r x ≤ 1 := by
    intro r hr x
    have hnonneg : 0 ≤ Metric.infDist x X / r := div_nonneg Metric.infDist_nonneg hr.le
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  have hE_int : ∀ r : ℝ, 0 < r →
      Integrable (fun x : ℝᵈ ↦ (wScale r x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2) volume := by
    intro r hr
    refine (integrable_norm_sq_of_memLp (Lp.memLp f)).mono'
      (((hwScale_cont r hr).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq_le1 : (wScale r x) ^ 2 ≤ 1 := by
      have := hwScale_bd r hr x; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq_le1
  change E (R / L) ≤ (1 - c₀) * E R
  let W_R : ℝᵈ → ℝ := fun x ↦ ∫ z : ℝᵈ, wScale R (x - R • z) * η z
  have hW_equiv : ∀ x : ℝᵈ, c_lo * wScale R x ≤ W_R x ∧ W_R x ≤ C_hi * wScale R x := fun x ↦
    smoothed_weight_equiv hR_pos hη_cont hη_nn hη_int hη_mom2 hc_lo_eq hC_hi_eq x
  -- Construct `Wf = W_R · f` and its Fourier support in `Y_R := Metric.thickening R⁻¹ Y`
  obtain ⟨hWf_mem, hWf_van⟩ := fourier_smoothed_weight_vanish hη_cont hη_nn hη_int hη_one hR_pos
    hfact (hwScale_cont R hR_pos) (hwScale_bd R hR_pos) hY hF_van
  let Wf : Lp ℂ 2 (volume : Measure ℝᵈ) := hWf_mem.toLp _
  -- Build balls `closedBall (x_n) (w / 2)` in every unit cube `box n 1` disjoint from `R⁻¹ • X`
  have hXR_por : PorousOnBalls ν (h / R) (1 / R) (R⁻¹ • X) := by
    have h1 := porousOnBalls_smul (inv_pos.mpr hR_pos) hXpor
    simpa [inv_mul_eq_div] using h1
  have hball_exists : ∀ n : Fin d → ℤ,
      ∃ xn : ℝᵈ, closedBall xn w ⊆ box (fun i ↦ (n i : ℝ)) 1 ∧
        closedBall xn w ∩ (R⁻¹ • X) = ∅ := by
    intro n
    let yn : ℝᵈ := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (n i : ℝ) + 1 / 2)
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (h / R) (1 / R) := by
      constructor
      · rw [div_lt_iff₀ hR_pos]; linarith
      · rw [lt_div_iff₀ hR_pos]; linarith
    obtain ⟨xn, hxn_ball, hxn_disj⟩ := hXR_por yn (1 / 2) hhalf_mem
    refine ⟨xn, fun z hz i _ ↦ ?_, ?_⟩
    · have hdist : ‖z - yn‖ ≤ 1 / 2 := by
        rw [mem_closedBall, dist_eq_norm] at hxn_ball hz
        have htri : ‖z - yn‖ ≤ ‖z - xn‖ + ‖xn - yn‖ := by
          have : z - yn = (z - xn) + (xn - yn) := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      have hi : |z.ofLp i - ((n i : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        have hcoord : (z - yn).ofLp i = z.ofLp i - ((n i : ℝ) + 1 / 2) := rfl
        rw [← hcoord]
        exact (PiLp.norm_apply_le (z - yn) i).trans hdist
      rw [abs_le] at hi
      change (n i : ℝ) ≤ z.ofLp i ∧ z.ofLp i ≤ (n i : ℝ) + 1
      exact ⟨by linarith, by linarith⟩
    · rw [Set.eq_empty_iff_forall_notMem] at hxn_disj ⊢
      rintro z ⟨hz_w, hz_X⟩
      exact hxn_disj z ⟨closedBall_subset_closedBall (by linarith : w ≤ ν * (1 / 2)) hz_w, hz_X⟩
  let x_n : (Fin d → ℤ) → ℝᵈ := fun n ↦ (hball_exists n).choose
  have hx_box : ∀ n : Fin d → ℤ, closedBall (x_n n) (w / 2) ⊆ box (fun i ↦ (n i : ℝ)) 1 :=
    fun n ↦ (closedBall_subset_closedBall (by linarith)).trans (hball_exists n).choose_spec.1
  have hx_disj : ∀ n : Fin d → ℤ, closedBall (x_n n) w ∩ (R⁻¹ • X) = ∅ :=
    fun n ↦ (hball_exists n).choose_spec.2
  let U' : Set ℝᵈ := ⋃ n : Fin d → ℤ, closedBall (x_n n) (w / 2)
  have hU'_meas : MeasurableSet U' :=
    MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet
  -- Apply rescaled `fup_uqc_of_porousOnLines` to `g(z) = R^(d/2) * Wf(R • z)`
  obtain ⟨hg_mem, hg_norm, hg_ind, hg_F⟩ := lp_dilation_fourier hR_pos Wf
  let g : Lp ℂ 2 (volume : Measure ℝᵈ) := hg_mem.toLp _
  let Y_eff : Set ℝᵈ := R • Metric.thickening R⁻¹ Y
  have hY_eff_meas : MeasurableSet Y_eff := by
    have hpre : Y_eff = (fun ξ : ℝᵈ ↦ R⁻¹ • ξ) ⁻¹' Metric.thickening R⁻¹ Y := by
      ext ξ; simp only [Y_eff, Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [inv_smul_smul₀ hR_pos.ne']
      · intro hξ; exact ⟨R⁻¹ • ξ, hξ, smul_inv_smul₀ hR_pos.ne' ξ⟩
    rw [hpre]; exact measurable_const_smul R⁻¹ Metric.isOpen_thickening.measurableSet
  have hh_eff : h / R ∈ Set.Ioo (0 : ℝ) (1 / 100) := by
    refine ⟨div_pos hh_pos hR_pos, ?_⟩
    rw [div_lt_iff₀ hR_pos]; linarith
  have hY_eff_sub_add : Y_eff ⊆ (R • Y) + closedBall (0 : ℝᵈ) 1 := by
    rintro _ ⟨ξ, hξ_th, rfl⟩
    rcases Metric.mem_thickening_iff.mp hξ_th with ⟨y₀, hy₀Y, hdist⟩
    refine Set.mem_add.mpr ⟨R • y₀, Set.smul_mem_smul_set hy₀Y, R • (ξ - y₀), ?_, by module⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le,
      ← dist_eq_norm]
    have hmul := mul_lt_mul_of_pos_left hdist hR_pos
    rw [mul_inv_cancel₀ hR_pos.ne'] at hmul
    exact hmul.le
  have hY_eff_cube : Y_eff ⊆ cube (-2 * (h / R)⁻¹) (2 * (h / R)⁻¹) := by
    intro z hz i _
    rcases Set.mem_add.mp (hY_eff_sub_add hz) with ⟨_, ⟨y₀, hy₀Y, rfl⟩, u, hu_b, rfl⟩
    have hy₀i : -h⁻¹ ≤ y₀.ofLp i ∧ y₀.ofLp i ≤ h⁻¹ := hYcube hy₀Y i (mem_univ i)
    have hui : |u.ofLp i| ≤ 1 := by
      have h1 : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu_b
      exact (PiLp.norm_apply_le u i).trans h1
    rw [abs_le] at hui
    have hinv : (h / R)⁻¹ = R * h⁻¹ := by field_simp [hR_pos.ne', hh_pos.ne']
    have h100 : (1 : ℝ) ≤ R * h⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hh_pos]; linarith
    have hcoord : (R • y₀ + u).ofLp i = R * y₀.ofLp i + u.ofLp i := rfl
    change -2 * (h / R)⁻¹ ≤ (R • y₀ + u).ofLp i ∧ (R • y₀ + u).ofLp i ≤ 2 * (h / R)⁻¹
    rw [hcoord, hinv]
    have hRy_lo : -(R * h⁻¹) ≤ R * y₀.ofLp i := by
      have := mul_le_mul_of_nonneg_left hy₀i.1 hR_pos.le; linarith
    have hRy_hi : R * y₀.ofLp i ≤ R * h⁻¹ := mul_le_mul_of_nonneg_left hy₀i.2 hR_pos.le
    constructor <;> linarith
  have hY_eff_por : PorousOnLines (ν / 2) (max 2 (4 / ν)) (h / R)⁻¹ Y_eff := by
    have hinv : (h / R)⁻¹ = R * h⁻¹ := by field_simp [hR_pos.ne', hh_pos.ne']
    rw [hinv]
    exact porousOnLines_mono hY_eff_sub_add (porousOnLines_add_closedBall hν₀ hR_pos hR_le1 hYpor)
  have hg_F_van : (𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Y_effᶜ] 0 := by
    refine (ae_restrict_iff' hY_eff_meas.compl).mpr ?_
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝᵈ ↦ R⁻¹ • ξ) volume volume := by
      refine ⟨(measurable_const_smul R⁻¹).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul (volume : Measure ℝᵈ) (inv_ne_zero hR_pos.ne')]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have hWf_out : ∀ᵐ ζ : ℝᵈ ∂volume, ζ ∉ Metric.thickening R⁻¹ Y →
        ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ = 0 := by
      have h1 := (ae_restrict_iff' Metric.isOpen_thickening.measurableSet.compl).mp hWf_van
      filter_upwards [h1] with ζ hζ hnot; exact hζ hnot
    have hcomp := hqmp.ae_eq_comp (show (fun ζ : ℝᵈ ↦
        if ζ ∈ Metric.thickening R⁻¹ Y then (0 : ℂ) else
          ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ζ) =ᵐ[volume] 0 by
      filter_upwards [hWf_out] with ζ hζ
      by_cases hmem : ζ ∈ Metric.thickening R⁻¹ Y <;> simp [hmem, hζ])
    filter_upwards [hg_F, hcomp] with ξ hξ1 hξ2 hnot
    have hRinv_not : R⁻¹ • ξ ∉ Metric.thickening R⁻¹ Y := fun hmem ↦
      hnot ⟨R⁻¹ • ξ, hmem, smul_inv_smul₀ hR_pos.ne' ξ⟩
    have hFWf0 : ((𝓕 Wf : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) (R⁻¹ • ξ) = 0 := by
      simpa [hRinv_not] using hξ2
    rw [hξ1, hFWf0, mul_zero]; rfl
  have huqc_g :=
    huqc (h / R) Y_eff hh_eff hY_eff_meas hY_eff_cube hY_eff_por x_n hx_box g hg_F_van
  -- Translate `c₁ * ‖g‖ ≤ ‖1_{U'} g‖₂` back to `Wf` on `R • U'` and then to `wScale R`
  rw [hg_norm, hg_ind U' hU'_meas] at huqc_g
  have hRU'_meas : MeasurableSet (R • U') := by
    have hpre : R • U' = (fun x : ℝᵈ ↦ R⁻¹ • x) ⁻¹' U' := by
      ext x; simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [inv_smul_smul₀ hR_pos.ne']
      · intro hx; exact ⟨R⁻¹ • x, hx, smul_inv_smul₀ hR_pos.ne' x⟩
    rw [hpre]; exact measurable_const_smul R⁻¹ hU'_meas
  have hWf_ae_norm : ∀ᵐ x : ℝᵈ ∂volume,
      ‖(Wf : ℝᵈ → ℂ) x‖ ^ 2 = (W_R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp hWf_mem] with x hx
    change (Wf : ℝᵈ → ℂ) x = (W_R x : ℂ) * (f : ℝᵈ → ℂ) x at hx
    rw [hx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (mul_nonneg hc_lo_pos.le (hwScale_bd R hR_pos x).1)
        (hW_equiv x).1), mul_pow]
  have hWf_RU'_sq : c₁ ^ 2 * ‖Wf‖ ^ 2 ≤
      ∫ x in R • U', (W_R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
    have h1 : (c₁ * ‖Wf‖) ^ 2 ≤
        (eLpNorm ((R • U').indicator (Wf : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 :=
      pow_le_pow_left₀ (by positivity) huqc_g 2
    rw [mul_pow, eLpNorm_toReal_sq_eq_integral
      ((Lp.memLp Wf).indicator hRU'_meas.nullMeasurableSet)] at h1
    refine h1.trans_eq ?_
    rw [← MeasureTheory.integral_indicator hRU'_meas]
    refine integral_congr_ae ?_
    filter_upwards [hWf_ae_norm] with x hx
    by_cases hxU : x ∈ R • U'
    · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU, hx]
    · simp [Set.indicator_of_notMem hxU]
  have hE_to_Wf : c_lo ^ 2 * E R ≤ ‖Wf‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral Wf]
    dsimp only [E]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (integrable_norm_sq_of_memLp (Lp.memLp Wf)) ?_
    filter_upwards [hWf_ae_norm] with x hx
    rw [hx]
    have hsq : c_lo ^ 2 * (wScale R x) ^ 2 ≤ (W_R x) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hc_lo_pos.le (hwScale_bd R hR_pos x).1) (hW_equiv x).1 2
    calc c_lo ^ 2 * ((wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2)
        = (c_lo ^ 2 * (wScale R x) ^ 2) * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by ring
      _ ≤ (W_R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hWf_to_E : ∫ x in R • U', (W_R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 ≤
      C_hi ^ 2 * ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (((integrable_norm_sq_of_memLp (Lp.memLp Wf)).congr hWf_ae_norm).integrableOn)
      ((hE_int R hR_pos).integrableOn.const_mul (C_hi ^ 2)) hRU'_meas fun x _ ↦ ?_
    have hsq : (W_R x) ^ 2 ≤ C_hi ^ 2 * (wScale R x) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀
        (le_trans (mul_nonneg hc_lo_pos.le (hwScale_bd R hR_pos x).1) (hW_equiv x).1)
        (hW_equiv x).2 2
    calc (W_R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2
        ≤ (C_hi ^ 2 * (wScale R x) ^ 2) * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = C_hi ^ 2 * ((wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2) := by ring
  have hRU'_lb : (c₁ * c_lo / C_hi) ^ 2 * E R ≤
      ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
    have h1 : c₁ ^ 2 * (c_lo ^ 2 * E R) ≤
        C_hi ^ 2 * ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hE_to_Wf (sq_nonneg c₁)).trans (hWf_RU'_sq.trans hWf_to_E)
    have hrat : (c₁ * c_lo / C_hi) ^ 2 = (c₁ ^ 2 * c_lo ^ 2) / C_hi ^ 2 := by ring
    rw [hrat, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hC_hi_pos)]
    linarith
  -- Combine pointwise drop on `R • U'` and monotonicity on `(R • U')ᶜ`
  obtain ⟨hdrop_all, hdrop_U'⟩ :=
    wScale_drop_on_balls hw_pos hL_gt1 hL_ge_w hR_pos hX_ne hx_disj
  have hE_split : E (R / L) + (1 / 2 : ℝ) *
      ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 ≤ E R := by
    have hdiff_nn : ∀ x : ℝᵈ,
        (R • U').indicator (fun x ↦ (1 / 2 : ℝ) * ((wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2)) x ≤
          (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 -
            (wScale (R / L) x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
      intro x
      by_cases hxU : x ∈ R • U'
      · rw [Set.indicator_of_mem hxU]
        have hd := mul_le_mul_of_nonneg_right (hdrop_U' x hxU) (sq_nonneg ‖(f : ℝᵈ → ℂ) x‖)
        linarith
      · rw [Set.indicator_of_notMem hxU]
        have hd := mul_le_mul_of_nonneg_right (hdrop_all x) (sq_nonneg ‖(f : ℝᵈ → ℂ) x‖)
        linarith
    have hint_ind : Integrable
        ((R • U').indicator (fun x ↦ (1 / 2 : ℝ) * ((wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2)))
        volume := ((hE_int R hR_pos).const_mul (1 / 2)).indicator hRU'_meas
    have hmono := MeasureTheory.integral_mono hint_ind
      ((hE_int R hR_pos).sub (hE_int (R / L) hRL_pos)) hdiff_nn
    simp only [Pi.sub_apply] at hmono
    rw [MeasureTheory.integral_indicator hRU'_meas, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hE_int R hR_pos) (hE_int (R / L) hRL_pos)] at hmono
    dsimp only [E]; linarith
  have hE_nn : 0 ≤ E R := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdrop_E : c₀ * E R ≤ (1 / 2 : ℝ) *
      ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
    calc c₀ * E R ≤ ((1 / 2 : ℝ) * (c₁ * c_lo / C_hi) ^ 2) * E R :=
          mul_le_mul_of_nonneg_right hc₀_le_rat hE_nn
      _ = (1 / 2 : ℝ) * ((c₁ * c_lo / C_hi) ^ 2 * E R) := by ring
      _ ≤ (1 / 2 : ℝ) * ∫ x in R • U', (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hRU'_lb (by norm_num)
  linarith

/-- **Cohen's higher-dimensional fractal uncertainty principle (Theorem 1.1, Ann. of Math. 202
(1), 2025):** for every dimension `d : ℕ` and porosity `ν > 0`, there exist `β > 0` and `C > 0`
(depending only on `d` and `ν`) such that for every `h ∈ (0, 1/100)` and all measurable sets
`X ⊆ [-1, 1]^d` (`ν`-ball-porous from `h` to `1`) and `Y ⊆ [-h⁻¹, h⁻¹]^d` (`ν`-line-porous from
`1` to `h⁻¹`), every `f ∈ L²(ℝᵈ)` whose Fourier transform vanishes a.e. outside `Y` satisfies
`‖1_X f‖₂ ≤ C h^β ‖f‖₂`. -/
theorem fractal_uncertainty_principle (ν : ℝ) (hν₀ : 0 < ν) :
    ∃ (β C : ℝ), β > 0 ∧ C > 0 ∧ ∀ (h : ℝ) (X Y : Set ℝᵈ),
      MeasurableSet X → MeasurableSet Y → h ∈ Set.Ioo 0 (1 / 100) →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X → Y ⊆ cube (-h⁻¹) h⁻¹ →
          PorousOnLines ν 1 h⁻¹ Y → ∀ (f : Lp ℂ 2 (volume : Measure ℝᵈ)),
            (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0 →
            (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤ C * h ^ β * ‖f‖ := by
  classical
  -- Degenerate `d = 0` case: `PorousOnBalls` forces `X = ∅`
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one,
      fun h X _ _ _ hh _ hXpor _ _ f _ ↦ ?_⟩
    have hX_empty : X = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hzX
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo h 1 := ⟨by linarith [hh.2], by norm_num⟩
      obtain ⟨x, _, hx_disj⟩ := hXpor 0 (1 / 2) hhalf
      have hzx : z = x := Subsingleton.elim z x
      subst hzx
      exact Set.eq_empty_iff_forall_notMem.mp hx_disj z
        ⟨mem_closedBall_self (by positivity), hzX⟩
    rw [hX_empty, Set.indicator_empty]
    change (eLpNorm (0 : EuclideanSpace ℝ (Fin 0) → ℂ) 2 volume).toReal ≤ _
    rw [eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hh.1.le _)) (norm_nonneg f)
  -- Dimension `d ≥ 1`
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  let w : ℝ := min (1 / 4) (ν / 2)
  have hw_pos : 0 < w := lt_min (by norm_num) (half_pos hν₀)
  have hw_le14 : w ≤ 1 / 4 := min_le_left _ _
  have hw_leν2 : w ≤ ν / 2 := min_le_right _ _
  have hμ_gt1 : (1 : ℝ) < max 2 (4 / ν) := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  obtain ⟨c₁, hc₁_pos, huqc⟩ :=
    fup_uqc_of_porousOnLines (d := d) hd (half_pos hν₀) hμ_gt1 (half_pos hw_pos)
  obtain ⟨η, c_lo, C_hi, hη_cont, hη_nn, hη_int, hη_one, hc_lo_pos, hC_hi_pos,
    hη_mom2, hc_lo_eq, hC_hi_eq, hfact⟩ := exists_bandlimited_prob_kernel (d := d)
  let c₀ : ℝ := min (1 / 2) ((1 / 2) * (c₁ * c_lo / C_hi) ^ 2)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_le_rat : c₀ ≤ (1 / 2) * (c₁ * c_lo / C_hi) ^ 2 := min_le_right _ _
  let L : ℝ := max 2 (2 + 8 / w)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL_ge_w : 2 + 8 / w ≤ L := le_max_right _ _
  let β : ℝ := -Real.log (1 - c₀) / (2 * Real.log L)
  have h1mc₀_pos : 0 < 1 - c₀ := by linarith
  have h1mc₀_lt1 : 1 - c₀ < 1 := by linarith
  have hlog_neg : Real.log (1 - c₀) < 0 := Real.log_neg h1mc₀_pos h1mc₀_lt1
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hβ_pos : 0 < β := div_pos (neg_pos.mpr hlog_neg) (mul_pos zero_lt_two hlogL_pos)
  let C : ℝ := (100 * L) ^ β
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) β
  refine ⟨β, C, hβ_pos, hC_pos, fun h X Y hX hY hh _ hXpor hYcube hYpor f hF_van ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_lt : h < 1 / 100 := hh.2
  -- Handle `X = ∅` directly
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · rw [Set.indicator_empty]
    change (eLpNorm (0 : ℝᵈ → ℂ) 2 volume).toReal ≤ _
    rw [eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hh_pos.le _)) (norm_nonneg f)
  -- Handle moderate `h ≥ 1 / (100 * L)` trivially since `C * h ^ β ≥ 1`
  by_cases hmod : 1 / (100 * L) ≤ h
  · have hCh_ge1 : 1 ≤ C * h ^ β := by
      dsimp only [C]
      rw [← Real.mul_rpow (by positivity) hh_pos.le]
      refine Real.one_le_rpow ?_ hβ_pos.le
      have := mul_le_mul_of_nonneg_left hmod (show (0 : ℝ) ≤ 100 * L by positivity)
      have hcancel : (100 * L) * (1 / (100 * L)) = 1 := by field_simp [hL_pos.ne']
      linarith
    have htriv : (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤ ‖f‖ := by
      have hX_mem : MemLp (X.indicator (f : ℝᵈ → ℂ)) 2 volume :=
        (Lp.memLp f).indicator hX.nullMeasurableSet
      have hsq : (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [eLpNorm_toReal_sq_eq_integral hX_mem, lp_norm_sq_eq_integral f]
        refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_norm_sq_of_memLp (Lp.memLp f)) (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ X <;> simp [hx]
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume),
        norm_nonneg f]
    calc (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤ ‖f‖ := htriv
      _ = 1 * ‖f‖ := (one_mul _).symm
      _ ≤ (C * h ^ β) * ‖f‖ := mul_le_mul_of_nonneg_right hCh_ge1 (norm_nonneg f)
  push Not at hmod
  -- Small-scale regime `0 < h < 1 / (100 * L)`: define scale-`R` weighted energy `E(R)`
  let wScale : ℝ → ℝᵈ → ℝ := fun R x ↦ ((1 + Metric.infDist x X / R) ^ 2)⁻¹
  let E : ℝ → ℝ := fun R ↦ ∫ x : ℝᵈ, (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2
  have hwScale_cont : ∀ R : ℝ, 0 < R → Continuous (wScale R) := fun R hR ↦
    ((continuous_const.add ((Metric.continuous_infDist_pt X).div_const R)).pow 2).inv₀
      (fun x ↦ pow_ne_zero 2 (by
        dsimp only [Pi.add_apply]
        have : 0 ≤ Metric.infDist x X / R := div_nonneg Metric.infDist_nonneg hR.le
        linarith))
  have hwScale_bd : ∀ R : ℝ, 0 < R → ∀ x : ℝᵈ, 0 ≤ wScale R x ∧ wScale R x ≤ 1 := by
    intro R hR x
    have hnonneg : 0 ≤ Metric.infDist x X / R := div_nonneg Metric.infDist_nonneg hR.le
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  have hE_int : ∀ R : ℝ, 0 < R →
      Integrable (fun x : ℝᵈ ↦ (wScale R x) ^ 2 * ‖(f : ℝᵈ → ℂ) x‖ ^ 2) volume := by
    intro R hR
    refine (integrable_norm_sq_of_memLp (Lp.memLp f)).mono'
      (((hwScale_cont R hR).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq_le1 : (wScale R x) ^ 2 ≤ 1 := by
      have := hwScale_bd R hR x; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq_le1
  -- Single-step contraction `E(R / L) ≤ (1 - c₀) * E(R)` for every `100 * h < R ≤ 1`
  have hstep : ∀ R : ℝ, 100 * h < R → R ≤ 1 → E (R / L) ≤ (1 - c₀) * E R := fun R hR_gt hR_le1 ↦
    multiscale_energy_step hν₀ hw_pos hw_le14 hw_leν2 hc₁_pos huqc hη_cont hη_nn hη_int hη_one
      hc_lo_pos hC_hi_pos hη_mom2 hc_lo_eq hC_hi_eq (hfact R (by linarith)) hc₀_le_rat
      hL_gt1 hL_ge_w hh_pos hR_gt hR_le1 hX_ne hXpor hY hYcube hYpor hF_van
  -- Iterate `K := ⌊log((100 h)⁻¹) / log L⌋₊` times from `R = 1` down to `L⁻ᴷ`
  let K : ℕ := Nat.floor (Real.log ((100 * h)⁻¹) / Real.log L)
  have h100h_gtL : L < (100 * h)⁻¹ := by
    rw [lt_inv_comm₀ hL_pos (by positivity)]
    have h1 : (100 * L)⁻¹ = 1 / (100 * L) := (one_div _).symm
    have h2 : h < (100 * L)⁻¹ := by rwa [h1]
    have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < 100 by norm_num)
    have hcancel : 100 * (100 * L)⁻¹ = L⁻¹ := by field_simp [hL_pos.ne']
    linarith
  have hratio_pos : 0 < Real.log ((100 * h)⁻¹) / Real.log L :=
    div_pos (Real.log_pos (by linarith)) hlogL_pos
  have hLK_le : L ^ K ≤ (100 * h)⁻¹ := by
    have h1 : (K : ℝ) ≤ Real.log ((100 * h)⁻¹) / Real.log L := Nat.floor_le hratio_pos.le
    have h2 : (K : ℝ) * Real.log L ≤ Real.log ((100 * h)⁻¹) := (le_div_iff₀ hlogL_pos).mp h1
    have h3 : Real.exp ((K : ℝ) * Real.log L) ≤ (100 * h)⁻¹ := by
      calc Real.exp ((K : ℝ) * Real.log L) ≤ Real.exp (Real.log ((100 * h)⁻¹)) :=
            Real.exp_le_exp.mpr h2
        _ = (100 * h)⁻¹ := Real.exp_log (by positivity)
    rwa [Real.exp_nat_mul, Real.exp_log hL_pos] at h3
  have hLK1_gt : (100 * h)⁻¹ < L ^ (K + 1) := by
    have h1 : Real.log ((100 * h)⁻¹) / Real.log L < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log ((100 * h)⁻¹) < ((K + 1 : ℕ) : ℝ) * Real.log L := by
      push_cast; exact (div_lt_iff₀ hlogL_pos).mp h1
    have h3 : (100 * h)⁻¹ < Real.exp (((K + 1 : ℕ) : ℝ) * Real.log L) := by
      calc (100 * h)⁻¹ = Real.exp (Real.log ((100 * h)⁻¹)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (((K + 1 : ℕ) : ℝ) * Real.log L) := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_nat_mul, Real.exp_log hL_pos] at h3
  have hiter : ∀ k : ℕ, k ≤ K → E ((L ^ k)⁻¹) ≤ (1 - c₀) ^ k * E 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K := hk
      have hLk_lt : L ^ k < (100 * h)⁻¹ := by
        have h1 : L ^ k < L ^ K := pow_lt_pow_right₀ hL_gt1 hk_lt
        exact h1.trans_le hLK_le
      have hR_gt : 100 * h < (L ^ k)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) (pow_pos hL_pos k)]; exact hLk_lt
      have hR_le1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL_gt1.le)
      have hdiv_eq : (L ^ (k + 1))⁻¹ = (L ^ k)⁻¹ / L := by
        rw [pow_succ, mul_inv, div_eq_mul_inv]
      rw [hdiv_eq, pow_succ']
      calc E ((L ^ k)⁻¹ / L) ≤ (1 - c₀) * E ((L ^ k)⁻¹) := hstep _ hR_gt hR_le1
        _ ≤ (1 - c₀) * ((1 - c₀) ^ k * E 1) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) h1mc₀_pos.le
        _ = (1 - c₀) * (1 - c₀) ^ k * E 1 := by ring
  -- Bound `‖1_X f‖₂² ≤ E(L⁻ᴷ) ≤ (1 - c₀)^K * E(1) ≤ (1 - c₀)^K * ‖f‖² ≤ (C h^β)² * ‖f‖²`
  have hX_le_E : (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 ≤ E ((L ^ K)⁻¹) := by
    have hX_mem : MemLp (X.indicator (f : ℝᵈ → ℂ)) 2 volume :=
      (Lp.memLp f).indicator hX.nullMeasurableSet
    rw [eLpNorm_toReal_sq_eq_integral hX_mem]
    refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hE_int _ (inv_pos.mpr (pow_pos hL_pos K))) (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
      have hw1 : wScale ((L ^ K)⁻¹) x = 1 := by
        dsimp only [wScale]
        rw [Metric.infDist_zero_of_mem hx]; norm_num
      rw [hw1, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE1_le : E 1 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral f]
    refine MeasureTheory.integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrable_norm_sq_of_memLp (Lp.memLp f)) (Eventually.of_forall fun x ↦ ?_)
    have hsq1 : (wScale 1 x) ^ 2 ≤ 1 := by
      have := hwScale_bd 1 zero_lt_one x; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hpow_le : (1 - c₀) ^ K ≤ (C * h ^ β) ^ 2 := by
    have h1mc₀_rpow : 1 - c₀ = L ^ (-(2 * β)) := by
      rw [Real.rpow_def_of_pos hL_pos]
      have harg : Real.log L * -(2 * β) = Real.log (1 - c₀) := by
        dsimp only [β]; field_simp [hlogL_pos.ne']
      rw [harg, Real.exp_log h1mc₀_pos]
    have hLHS : (1 - c₀) ^ K = (L ^ (K + 1)) ^ (-(2 * β)) * L ^ (2 * β) := by
      rw [h1mc₀_rpow, ← Real.rpow_natCast (L ^ (-(2 * β))) K, ← Real.rpow_mul hL_pos.le,
        ← Real.rpow_natCast L (K + 1), ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    have hmono : (L ^ (K + 1)) ^ (-(2 * β)) ≤ ((100 * h)⁻¹) ^ (-(2 * β)) := by
      rw [Real.rpow_neg (pow_nonneg hL_pos.le _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hLK1_gt.le (by positivity))
    have hRHS : ((100 * h)⁻¹) ^ (-(2 * β)) * L ^ (2 * β) = (C * h ^ β) ^ 2 := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
        ← Real.mul_rpow (by positivity) hL_pos.le]
      dsimp only [C]
      rw [mul_pow, ← Real.rpow_natCast ((100 * L) ^ β) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh_pos.le,
        ← Real.mul_rpow (by positivity) hh_pos.le]
      congr 1
      · ring
      · push_cast; ring
    rw [hLHS, ← hRHS]
    exact mul_le_mul_of_nonneg_right hmono (Real.rpow_pos_of_pos hL_pos _).le
  have hsq_final : (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 ≤
      (C * h ^ β * ‖f‖) ^ 2 := by
    calc (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ^ 2
        ≤ E ((L ^ K)⁻¹) := hX_le_E
      _ ≤ (1 - c₀) ^ K * E 1 := hiter K le_rfl
      _ ≤ (1 - c₀) ^ K * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hE1_le (pow_nonneg h1mc₀_pos.le K)
      _ ≤ (C * h ^ β) ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      _ = (C * h ^ β * ‖f‖) ^ 2 := (mul_pow _ _ _).symm
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume),
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hh_pos.le β)) (norm_nonneg f)]

end MathlibExt.Analysis.Fourier.FractalUncertaintyFUP
