/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Complex.ComplexHessian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Subharmonic and plurisubharmonic functions

This file develops a foundational toolkit for continuous subharmonic functions on `ℂ` and
continuous plurisubharmonic functions on `ℂᵈ = EuclideanSpace ℂ (Fin d)`, supporting the
higher-dimensional Beurling–Malliavin theorem (A. Cohen, *Fractal uncertainty in higher
dimensions*, Ann. of Math. 202 (2025)):

1. **Disk Poisson extension (`diskPoissonExt`):** solves the Dirichlet problem on any closed disk
   `closedBall c R ⊆ ℂ` for continuous boundary data, proving harmonicity on `ball c R`
   (`harmonicOnNhd_diskPoissonExt`), continuity up to the boundary (`continuousOn_diskPoissonExt`),
   and center mean value (`diskPoissonExt_center`).
2. **Maximum principle & subharmonicity criteria on `ℂ`:**
   - `laplacian_le_zero_of_isLocalMax`: at a local maximum of a `C²` function, `Δ u ≤ 0`.
   - `isSubharmonic_of_laplacian_nonneg_compl_singleton`: continuous functions on `ℂ` that are
     `C²` with `Δ u ≥ 0` off a single point are subharmonic everywhere.
   - `isSubharmonic_of_laplacian_nonneg_off_real_axis`: continuous functions on `ℂ` that are even
     in `Im z`, `C²` with `Δ u ≥ 0` on `ℂ \ ℝ`, and satisfy a uniform positive lower bound on the
     upper normal difference quotient `(u(x + i y) - u(x)) / y ≥ c₀ > 0` are subharmonic on `ℂ`.
   - Affine invariance, nonneg-scaling, addition, and pointwise maximum closure of `IsSubharmonic`.
3. **Plurisubharmonic functions on `ℂᵈ`:**
   - Real/imaginary coordinate projections `reVec`, `imVec`, `ofRealVec`, `mkComplexVec`.
   - `IsPlurisubharmonic u`: `u` is continuous on `ℂᵈ` and subharmonic along every complex line.
   - `isPlurisubharmonic_of_secondDeriv_nonneg_off_real`: for `d ≥ 2`, a continuous function `u`
     on `ℂᵈ` that is `C²` on `ℂᵈ \ ℝᵈ` with nonnegative slice Laplacian
     `D²u(z)(v, v) + D²u(z)(i v, i v) ≥ 0` on `ℂᵈ \ ℝᵈ` is plurisubharmonic on all of `ℂᵈ`.
   - `isPlurisubharmonic_of_dim_one`: corresponding criterion in `d = 1` via reflection across `ℝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.Plurisubharmonic

open _root_.Complex InnerProductSpace Laplacian Metric Real Set Topology Filter MeasureTheory

/-! ### 1. Disk Poisson extension -/

/-- The Poisson extension of `g : ℂ → ℝ` from `sphere c R` into `ball c R`, agreeing with `g`
outside `ball c R`. -/
noncomputable def diskPoissonExt (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  @ite _ (z ∈ ball c R) (Classical.propDecidable _)
    (Real.circleAverage (poissonKernel c z • g) c R) (g z)

lemma diskPoissonExt_of_mem_ball {g : ℂ → ℝ} {c z : ℂ} {R : ℝ} (hz : z ∈ ball c R) :
    diskPoissonExt g c R z = Real.circleAverage (poissonKernel c z • g) c R := by
  simp [diskPoissonExt, hz]

lemma diskPoissonExt_of_notMem_ball {g : ℂ → ℝ} {c z : ℂ} {R : ℝ} (hz : z ∉ ball c R) :
    diskPoissonExt g c R z = g z := by
  simp [diskPoissonExt, hz]

lemma poissonKernel_nonneg_of_mem_sphere {c w z : ℂ} {R : ℝ}
    (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  have h1 : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
  have h2 : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hnum : 0 ≤ ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
  exact div_nonneg hnum (sq_nonneg _)

lemma circleAverage_poissonKernel_eq_one {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w) c R = 1 := by
  have h1 : HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (closedBall c R) :=
    fun z _ ↦ ⟨contDiffAt_const, Eventually.of_forall fun _ ↦ by simp⟩
  have h := h1.circleAverage_poissonKernel_smul hw
  have heq : (poissonKernel c w • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel c w := by
    ext z; simp
  rwa [heq] at h

lemma diskPoissonExt_center {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) :
    diskPoissonExt g c R c = Real.circleAverage g c R := by
  rw [diskPoissonExt_of_mem_ball (mem_ball_self hR)]
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_of_pos hR] at hz
  have hzR : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
  have hne : ‖z - c‖ ≠ 0 := by linarith
  simp [poissonKernel_def, div_self (pow_ne_zero 2 hne)]

lemma poissonKernel_shift (c w ζ : ℂ) :
    poissonKernel c w (ζ + c) = poissonKernel 0 (w - c) ζ := by
  simp [poissonKernel_def]

/-- The Poisson extension of any continuous boundary function is harmonic on the open disk. -/
theorem harmonicOnNhd_diskPoissonExt {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    HarmonicOnNhd (diskPoissonExt g c R) (ball c R) := by
  let gs : ℂ → ℝ := fun ζ ↦ g (ζ + c)
  have hgs_cont : ContinuousOn gs (sphere (0 : ℂ) R) := by
    refine hg.comp (continuous_id.add continuous_const).continuousOn fun ζ hζ ↦ ?_
    simpa [mem_sphere_iff_norm] using hζ
  have hgs_int : CircleIntegrable gs 0 R := hgs_cont.circleIntegrable hR.le
  have hgs_int_C : CircleIntegrable (fun ζ : ℂ ↦ (gs ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hgs_int ⊢
    exact Complex.ofRealCLM.integrable_comp hgs_int
  let F : ℂ → ℂ := fun w ↦
    Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (gs ζ : ℂ)) 0 R
  have hF_an : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |R|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgs_int_C
  intro z hz
  have hzc_not : z - c ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm]
    exact ne_of_lt (mem_ball_iff_norm.mp hz)
  have hAn_sub : AnalyticAt ℂ (fun w : ℂ ↦ w - c) z := analyticAt_id.sub analyticAt_const
  have hAn_z : AnalyticAt ℂ (fun w ↦ F (w - c)) z :=
    AnalyticAt.comp (g := F) (f := fun w : ℂ ↦ w - c) (hF_an (z - c) hzc_not) hAn_sub
  have hHarm_z : HarmonicAt (fun w ↦ (F (w - c)).re) z := hAn_z.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mp hHarm_z
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have hwc_not : w - c ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm]
    exact ne_of_lt (mem_ball_iff_norm.mp hw)
  rw [diskPoissonExt_of_mem_ball hw]
  dsimp only [F]
  rw [re_circleAverage_herglotzRieszKernel_smul hgs_int hwc_not]
  rw [← Real.circleAverage_map_add_const (f := poissonKernel c w • g) (c := c) (R := R)]
  refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
  change (herglotzRieszKernel 0 (w - c) ζ).re * gs ζ = poissonKernel c w (ζ + c) * g (ζ + c)
  have hpk := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w - c)) ζ
  simp only [Function.comp_apply] at hpk
  rw [← hpk, poissonKernel_shift]

/-- The Poisson extension of a continuous boundary function is continuous on the closed disk. -/
theorem continuousOn_diskPoissonExt {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    ContinuousOn (diskPoissonExt g c R) (closedBall c R) := by
  intro z₀ hz₀
  by_cases hz₀_in : z₀ ∈ ball c R
  · exact ((harmonicOnNhd_diskPoissonExt hR hg z₀ hz₀_in).1.continuousAt).continuousWithinAt
  have hz₀_sph : z₀ ∈ sphere c R := by
    rw [mem_sphere_iff_norm]
    rw [mem_closedBall_iff_norm] at hz₀
    rw [mem_ball_iff_norm, not_lt] at hz₀_in
    exact le_antisymm hz₀ hz₀_in
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [diskPoissonExt_of_notMem_ball hz₀_in]
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hg z₀ hz₀_sph)) (ε / 2)
    (half_pos hε)
  have hsph_ne : (sphere c R).Nonempty := ⟨c + R, by simp [mem_sphere_iff_norm, abs_of_pos hR]⟩
  obtain ⟨zM, _, hzM⟩ := (isCompact_sphere c R).exists_isMaxOn hsph_ne
    (hg.sub continuousOn_const).abs
  let M : ℝ := Max.max 0 |g zM - g z₀|
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM_bd : ∀ z ∈ sphere c R, |g z - g z₀| ≤ M := fun z hz ↦
    (hzM hz).trans (le_max_right _ _)
  let η : ℝ := min (δ / 2) (ε * δ ^ 2 / (16 * R * (M + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
  refine ⟨η, hη_pos, fun w hw hdist ↦ ?_⟩
  have hdist_lt_half : ‖w - z₀‖ < δ / 2 := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_lt_δ : ‖w - z₀‖ < δ := by linarith
  by_cases hw_in : w ∈ ball c R
  · rw [diskPoissonExt_of_mem_ball hw_in, Real.dist_eq]
    have hpk_cont : ContinuousOn (poissonKernel c w) (sphere c R) := by
      have hpk_eq : poissonKernel c w =
          fun z ↦ (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖z - c - (w - c)‖ ^ 2 := by
        ext z; rw [poissonKernel_def]
      rw [hpk_eq]
      have hne : ∀ z ∈ sphere c R, z - c - (w - c) ≠ 0 := by
        intro z hz h0
        have hzw : z = w := by linear_combination h0
        subst hzw
        exact (mem_ball_iff_norm.mp hw_in).ne (mem_sphere_iff_norm.mp hz)
      refine ContinuousOn.div ?_ ?_ fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz))
      · fun_prop
      · fun_prop
    have hmul_int : CircleIntegrable (poissonKernel c w • g) c R :=
      (hpk_cont.smul hg).circleIntegrable hR.le
    have hconst_int : CircleIntegrable (poissonKernel c w • fun _ ↦ g z₀) c R :=
      (hpk_cont.smul continuousOn_const).circleIntegrable hR.le
    have hdiff_eq : Real.circleAverage (poissonKernel c w • g) c R - g z₀ =
        Real.circleAverage (fun z ↦ poissonKernel c w z * (g z - g z₀)) c R := by
      have h1 : g z₀ = Real.circleAverage (poissonKernel c w • fun _ ↦ g z₀) c R := by
        have h2 : (poissonKernel c w • fun _ ↦ g z₀) = g z₀ • poissonKernel c w := by
          ext z; simp [mul_comm]
        rw [h2, Real.circleAverage_smul, circleAverage_poissonKernel_eq_one hw_in, smul_eq_mul,
          mul_one]
      conv_lhs => rw [h1]
      rw [← Real.circleAverage_sub hmul_int hconst_int]
      refine Real.circleAverage_congr_sphere fun z _ ↦ ?_
      simp [mul_sub]
    rw [hdiff_eq]
    let B : ℝ := 8 * R * M / δ ^ 2 * ‖w - z₀‖
    have hB_lt : B < ε / 2 := by
      have hdist2 : ‖w - z₀‖ < ε * δ ^ 2 / (16 * R * (M + 1)) := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hM_lt : M < M + 1 := by linarith
      have h1 : 8 * R * M / δ ^ 2 * ‖w - z₀‖ ≤ 8 * R * (M + 1) / δ ^ 2 * ‖w - z₀‖ := by
        gcongr
      have h2 : 8 * R * (M + 1) / δ ^ 2 * ‖w - z₀‖ <
          8 * R * (M + 1) / δ ^ 2 * (ε * δ ^ 2 / (16 * R * (M + 1))) :=
        mul_lt_mul_of_pos_left hdist2 (by positivity)
      have h3 : 8 * R * (M + 1) / δ ^ 2 * (ε * δ ^ 2 / (16 * R * (M + 1))) = ε / 2 := by
        field_simp
        ring
      linarith
    have hpt : ∀ z ∈ sphere c |R|,
        ‖poissonKernel c w z * (g z - g z₀)‖ ≤ (ε / 2) * poissonKernel c w z + B := by
      intro z hz
      rw [abs_of_pos hR] at hz
      have hpk_nn : 0 ≤ poissonKernel c w z := poissonKernel_nonneg_of_mem_sphere hw_in hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpk_nn]
      by_cases hclose : ‖z - z₀‖ < δ
      · have hgz : |g z - g z₀| < ε / 2 := by
          have := hδ hz (by rwa [dist_eq_norm])
          rwa [Real.dist_eq] at this
        have hB_nn : 0 ≤ B := by positivity
        nlinarith
      · push Not at hclose
        have hzw : δ / 2 ≤ ‖z - w‖ := by
          have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
            have := norm_add_le (z - w) (w - z₀)
            rwa [sub_add_sub_cancel] at this
          linarith
        have hpk_le : poissonKernel c w z ≤ 8 * R / δ ^ 2 * ‖w - z₀‖ := by
          rw [poissonKernel_def, mem_sphere_iff_norm.mp hz, sub_sub_sub_cancel_right]
          have hwc_lt : ‖w - c‖ < R := mem_ball_iff_norm.mp hw_in
          have hR_sub : R - ‖w - c‖ ≤ ‖w - z₀‖ := by
            have h1 : R = ‖z₀ - c‖ := (mem_sphere_iff_norm.mp hz₀_sph).symm
            have h2 : ‖z₀ - c‖ ≤ ‖z₀ - w‖ + ‖w - c‖ := by
              have := norm_add_le (z₀ - w) (w - c)
              rwa [sub_add_sub_cancel] at this
            rw [norm_sub_rev z₀ w] at h2
            linarith
          have hnum : R ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * R * ‖w - z₀‖ := by
            have hfac : R ^ 2 - ‖w - c‖ ^ 2 = (R + ‖w - c‖) * (R - ‖w - c‖) := by ring
            rw [hfac]
            nlinarith [norm_nonneg (w - c)]
          have hden : (δ / 2) ^ 2 ≤ ‖z - w‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hzw 2
          calc (R ^ 2 - ‖w - c‖ ^ 2) / ‖z - w‖ ^ 2
              ≤ (2 * R * ‖w - z₀‖) / (δ / 2) ^ 2 :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = 8 * R / δ ^ 2 * ‖w - z₀‖ := by field_simp; ring
        have hmul_le : poissonKernel c w z * |g z - g z₀| ≤ B := by
          calc poissonKernel c w z * |g z - g z₀|
              ≤ (8 * R / δ ^ 2 * ‖w - z₀‖) * M :=
                mul_le_mul hpk_le (hM_bd z hz) (abs_nonneg _) (by positivity)
            _ = B := by dsimp only [B]; ring
        have h1 : 0 ≤ (ε / 2) * poissonKernel c w z := mul_nonneg (half_pos hε).le hpk_nn
        linarith
    have hnorm_le : ‖Real.circleAverage (fun z ↦ poissonKernel c w z * (g z - g z₀)) c R‖ ≤
        Real.circleAverage (fun z ↦ (ε / 2) * poissonKernel c w z + B) c R := by
      have h_int_lhs : CircleIntegrable (fun z ↦ poissonKernel c w z * (g z - g z₀)) c R :=
        (hpk_cont.mul (hg.sub continuousOn_const)).circleIntegrable hR.le
      have h_int_rhs : CircleIntegrable (fun z ↦ (ε / 2) * poissonKernel c w z + B) c R :=
        ((continuousOn_const.mul hpk_cont).add continuousOn_const).circleIntegrable hR.le
      exact Real.norm_circleAverage_le_circleAverage_norm.trans
        (Real.circleAverage_mono h_int_lhs.norm h_int_rhs hpt)
    have hrhs_eq : Real.circleAverage (fun z ↦ (ε / 2) * poissonKernel c w z + B) c R =
        ε / 2 + B := by
      have h1 : CircleIntegrable (fun z ↦ (ε / 2) * poissonKernel c w z) c R :=
        (continuousOn_const.mul hpk_cont).circleIntegrable hR.le
      have h2 : CircleIntegrable (fun _ : ℂ ↦ B) c R := circleIntegrable_const _ _ _
      rw [Real.circleAverage_fun_add h1 h2, Real.circleAverage_const]
      have h3 : (fun z ↦ (ε / 2) * poissonKernel c w z) = (ε / 2) • poissonKernel c w := by
        ext z; simp
      rw [h3, Real.circleAverage_smul, circleAverage_poissonKernel_eq_one hw_in, smul_eq_mul,
        mul_one]
    rw [Real.norm_eq_abs] at hnorm_le
    linarith
  · rw [diskPoissonExt_of_notMem_ball hw_in]
    have hw_sph : w ∈ sphere c R := by
      rw [mem_sphere_iff_norm]
      rw [mem_closedBall_iff_norm] at hw
      rw [mem_ball_iff_norm, not_lt] at hw_in
      exact le_antisymm hw hw_in
    exact (hδ hw_sph (by rwa [dist_eq_norm])).trans (half_lt_self hε)

/-! ### 2. Subharmonic functions on `ℂ` and maximum principle -/

/-- A continuous function `u : ℂ → ℝ` is subharmonic if it satisfies the circle sub-mean-value
inequality on every circle. -/
def IsSubharmonic (u : ℂ → ℝ) : Prop :=
  Continuous u ∧ ∀ (c : ℂ) (R : ℝ), 0 < R → u c ≤ Real.circleAverage u c R

lemma IsSubharmonic.add {u v : ℂ → ℝ} (hu : IsSubharmonic u) (hv : IsSubharmonic v) :
    IsSubharmonic (fun z ↦ u z + v z) := by
  refine ⟨hu.1.add hv.1, fun c R hR ↦ ?_⟩
  rw [Real.circleAverage_fun_add (hu.1.continuousOn.circleIntegrable hR.le)
    (hv.1.continuousOn.circleIntegrable hR.le)]
  exact add_le_add (hu.2 c R hR) (hv.2 c R hR)

lemma IsSubharmonic.const_smul {u : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hu : IsSubharmonic u) :
    IsSubharmonic (fun z ↦ a * u z) := by
  refine ⟨continuous_const.mul hu.1, fun c R hR ↦ ?_⟩
  have h : (fun z ↦ a * u z) = a • u := by ext z; simp
  rw [h, Real.circleAverage_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hu.2 c R hR) ha

lemma IsSubharmonic.max {u v : ℂ → ℝ} (hu : IsSubharmonic u) (hv : IsSubharmonic v) :
    IsSubharmonic (fun z ↦ Max.max (u z) (v z)) := by
  refine ⟨hu.1.max hv.1, fun c R hR ↦ ?_⟩
  have hint_max : CircleIntegrable (fun z ↦ Max.max (u z) (v z)) c R :=
    (hu.1.max hv.1).continuousOn.circleIntegrable hR.le
  refine max_le ?_ ?_
  · exact (hu.2 c R hR).trans (Real.circleAverage_mono
      (hu.1.continuousOn.circleIntegrable hR.le) hint_max fun z _ ↦ le_max_left _ _)
  · exact (hv.2 c R hR).trans (Real.circleAverage_mono
      (hv.1.continuousOn.circleIntegrable hR.le) hint_max fun z _ ↦ le_max_right _ _)

lemma IsSubharmonic.const (a : ℝ) : IsSubharmonic (fun _ : ℂ ↦ a) :=
  ⟨continuous_const, fun c R _ ↦ by simp [Real.circleAverage_const]⟩

lemma IsSubharmonic.comp_affine {u : ℂ → ℝ} (hu : IsSubharmonic u) (a b : ℂ) :
    IsSubharmonic (fun ζ ↦ u (a + b * ζ)) := by
  refine ⟨hu.1.comp (continuous_const.add (continuous_const.mul continuous_id)), fun c R hR ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    simp [Real.circleAverage_const]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h1 := hu.2 (a + b * c) (‖b‖ * R) (mul_pos hb_pos hR)
  have heq : Real.circleAverage (fun ζ ↦ u (a + b * ζ)) c R =
      Real.circleAverage u (a + b * c) (‖b‖ * R) := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    have hb_eq : b = (‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I b).symm
    have hshift : ∀ θ : ℝ,
        a + b * circleMap c R θ = circleMap (a + b * c) (‖b‖ * R) (θ + b.arg) := by
      intro θ
      simp only [circleMap]
      have hmul : b * (↑R * Complex.exp (↑θ * Complex.I)) =
          ↑(‖b‖ * R) * Complex.exp (↑(θ + b.arg) * Complex.I) := by
        conv_lhs => rw [hb_eq]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      calc a + b * (c + ↑R * Complex.exp (↑θ * Complex.I))
          = (a + b * c) + b * (↑R * Complex.exp (↑θ * Complex.I)) := by ring
        _ = (a + b * c) + ↑(‖b‖ * R) * Complex.exp (↑(θ + b.arg) * Complex.I) := by rw [hmul]
    simp_rw [hshift]
    have hper : Function.Periodic (fun t : ℝ ↦ u (circleMap (a + b * c) (‖b‖ * R) t))
        (2 * Real.pi) := by
      intro t
      have hexp : Complex.exp ((↑(t + 2 * Real.pi) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [circleMap]
      rw [hexp]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ u (circleMap (a + b * c) (‖b‖ * R) t)) b.arg (a := 0) (b := 2 * Real.pi)
    rw [hcomp, zero_add, add_comm (2 * Real.pi) b.arg]
    simpa using hper.intervalIntegral_add_eq b.arg 0
  linarith

private lemma contDiff_norm_sub_sq (c : ℂ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ ‖w - c‖ ^ 2) := by
  have heq : (fun w : ℂ ↦ ‖w - c‖ ^ 2) =
      fun w : ℂ ↦ (Complex.reCLM w - c.re) ^ 2 + (Complex.imCLM w - c.im) ^ 2 := by
    ext w
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [heq]
  exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
    ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)

/-- One-dimensional second derivative test at a local maximum. -/
lemma deriv_deriv_le_zero_of_isLocalMax {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f t₀) (hmax : IsLocalMax f t₀) :
    deriv (deriv f) t₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf'_zero : deriv f t₀ = 0 := hmax.deriv_eq_zero
  have hf_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 2 f t := hf.eventually (by simp)
  have hf'_diff : DifferentiableAt ℝ (deriv f) t₀ := by
    have h1 : ContDiffAt ℝ 1 (deriv f) t₀ := by
      have h2 := hf.fderiv_right (m := 1) (by norm_num)
      have heq : deriv f = fun x ↦ fderiv ℝ f x 1 := by
        ext x; simp [fderiv_eq_smul_deriv]
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t₀ h2
    exact h1.differentiableAt one_ne_zero
  have hslope : Tendsto (fun t ↦ (deriv f t - deriv f t₀) / (t - t₀)) (𝓝[≠] t₀)
      (𝓝 (deriv (deriv f) t₀)) := by
    refine hf'_diff.hasDerivAt.tendsto_slope.congr fun t ↦ ?_
    rw [slope_def_field]
  have hpos_ev : ∀ᶠ t in 𝓝[>] t₀, 0 < (deriv f t - deriv f t₀) / (t - t₀) :=
    (hslope.mono_left (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)).eventually
      (Ioi_mem_nhds hpos)
  have hmax_ev : ∀ᶠ t in 𝓝 t₀, f t ≤ f t₀ := hmax
  have hdiff_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ f t :=
    hf_ev.mono fun t ht ↦ ht.differentiableAt (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  rw [Metric.eventually_nhds_iff] at hmax_ev hdiff_ev
  obtain ⟨r₁, hr₁, h₁⟩ := hpos_ev
  obtain ⟨r₂, hr₂, h₂⟩ := hmax_ev
  obtain ⟨r₃, hr₃, h₃⟩ := hdiff_ev
  let δ : ℝ := min (min r₁ r₂) r₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r₁ : δ < r₁ := by
    have hmin : min (min r₁ r₂) r₃ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [δ]; linarith
  have hδ_lt_r₂ : δ < r₂ := by
    have hmin : min (min r₁ r₂) r₃ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ]; linarith
  have hδ_lt_r₃ : δ < r₃ := by
    have hmin : min (min r₁ r₂) r₃ ≤ r₃ := min_le_right _ _
    dsimp only [δ]; linarith
  have hcont_on : ContinuousOn f (Icc t₀ (t₀ + δ)) := fun t ht ↦
    (h₃ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2])).continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ f (Ioo t₀ (t₀ + δ)) := fun t ht ↦
    (h₃ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2])).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope f (by linarith : t₀ < t₀ + δ) hcont_on hdiff_on
  have hc_pos : 0 < deriv f c := by
    have hc_dist : dist c t₀ < r₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2]
    have hq := h₁ hc_dist hc.1
    rw [hf'_zero, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hc.1)] at hq
    exact hq
  have hle_zero : (f (t₀ + δ) - f t₀) / ((t₀ + δ) - t₀) ≤ 0 := by
    have hdist2 : dist (t₀ + δ) t₀ < r₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_r₂
    have hfle := h₂ hdist2
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfle) (by linarith)
  linarith

/-- Second directional derivative along `t ↦ z₀ + t • v` equals
`iteratedFDeriv ℝ 2 u z₀ ![v, v]`. -/
lemma deriv_deriv_line_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {z₀ v : E} (hu : ContDiffAt ℝ 2 u z₀) :
    deriv (deriv (fun t : ℝ ↦ u (z₀ + t • v))) 0 = iteratedFDeriv ℝ 2 u z₀ ![v, v] := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z₀ + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z₀
  have h1_ev : deriv (fun s : ℝ ↦ u (z₀ + s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ u (z₀ + t • v) v := by
    have hcont : Continuous (fun t : ℝ ↦ z₀ + t • v) := by fun_prop
    have hdiff_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ u z :=
      (hu.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    have hpull : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (z₀ + t • v) :=
      hcont.continuousAt.tendsto.eventually (by simpa using hdiff_ev)
    filter_upwards [hpull] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hderiv_eq : deriv (deriv (fun t : ℝ ↦ u (z₀ + t • v))) 0 =
      deriv (fun t : ℝ ↦ fderiv ℝ u (z₀ + t • v) v) 0 := h1_ev.deriv_eq
  rw [hderiv_eq]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) (z₀ + (0 : ℝ) • v) := by
    simpa using (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (z₀ + t • v)) (fderiv ℝ (fderiv ℝ u) z₀ v) 0 := by
    have h0 := hfderiv_diff.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using h0
  have hclm : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ u (z₀ + t • v)) v)
      (fderiv ℝ (fderiv ℝ u) z₀ v v) 0 := by
    have h0 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
    simpa [Function.comp_def] using h0
  simp [hclm.deriv, iteratedFDeriv_two_apply]

/-- At a local maximum of a `C²` function `u : ℂ → ℝ`, its Laplacian is nonpositive. -/
lemma laplacian_le_zero_of_isLocalMax {u : ℂ → ℝ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 2 u z₀) (hmax : IsLocalMax u z₀) :
    Δ u z₀ ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  have hmax_ev : ∀ᶠ z : ℂ in 𝓝 z₀, u z ≤ u z₀ := hmax
  have hdir : ∀ v : ℂ, iteratedFDeriv ℝ 2 u z₀ ![v, v] ≤ 0 := by
    intro v
    rw [← deriv_deriv_line_eq_iteratedFDeriv hu]
    have hline_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ z₀ + t • v) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    refine deriv_deriv_le_zero_of_isLocalMax
      ((by simpa using hu : ContDiffAt ℝ 2 u (z₀ + (0 : ℝ) • v)).comp 0 hline_c2) ?_
    have hcont : Continuous (fun t : ℝ ↦ z₀ + t • v) := by fun_prop
    have hmax_0 : ∀ᶠ z : ℂ in 𝓝 (z₀ + (0 : ℝ) • v), u z ≤ u z₀ := by simpa using hmax_ev
    have hloc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u (z₀ + t • v) ≤ u z₀ :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.eventually hmax_0
    simpa [IsLocalMax, IsMaxFilter] using hloc
  linarith [hdir 1, hdir Complex.I]

/-- The Laplacian of `z ↦ ‖z - c‖^2` on `ℂ` is identically `4`. -/
lemma laplacian_norm_sub_sq (c z : ℂ) :
    Δ (fun w : ℂ ↦ ‖w - c‖ ^ 2) z = 4 := by
  have hsmooth : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w - c‖ ^ 2) := contDiff_norm_sub_sq c
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [← deriv_deriv_line_eq_iteratedFDeriv hsmooth.contDiffAt,
    ← deriv_deriv_line_eq_iteratedFDeriv hsmooth.contDiffAt]
  have h1 : (fun t : ℝ ↦ ‖z + t • (1 : ℂ) - c‖ ^ 2) =
      fun t : ℝ ↦ (z.re - c.re + t) ^ 2 + (z.im - c.im) ^ 2 := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have h2 : (fun t : ℝ ↦ ‖z + t • Complex.I - c‖ ^ 2) =
      fun t : ℝ ↦ (z.re - c.re) ^ 2 + (z.im - c.im + t) ^ 2 := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hd1 : deriv (deriv (fun t : ℝ ↦ (z.re - c.re + t) ^ 2 + (z.im - c.im) ^ 2)) 0 = 2 := by
    have hfirst : deriv (fun t : ℝ ↦ (z.re - c.re + t) ^ 2 + (z.im - c.im) ^ 2) =
        fun t : ℝ ↦ 2 * (z.re - c.re + t) := by
      ext t
      have ha : HasDerivAt (fun s : ℝ ↦ (z.re - c.re + s) ^ 2 + (z.im - c.im) ^ 2)
          (2 * (z.re - c.re + t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ z.re - c.re + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (z.re - c.re)
        simpa using (hlin.pow 2).add_const ((z.im - c.im) ^ 2)
      exact ha.deriv
    rw [hfirst]
    have hsec : HasDerivAt (fun t : ℝ ↦ 2 * (z.re - c.re + t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z.re - c.re)).const_mul 2
    exact hsec.deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ (z.re - c.re) ^ 2 + (z.im - c.im + t) ^ 2)) 0 = 2 := by
    have hfirst : deriv (fun t : ℝ ↦ (z.re - c.re) ^ 2 + (z.im - c.im + t) ^ 2) =
        fun t : ℝ ↦ 2 * (z.im - c.im + t) := by
      ext t
      have ha : HasDerivAt (fun s : ℝ ↦ (z.re - c.re) ^ 2 + (z.im - c.im + s) ^ 2)
          (2 * (z.im - c.im + t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ z.im - c.im + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (z.im - c.im)
        simpa using (hlin.pow 2).const_add ((z.re - c.re) ^ 2)
      exact ha.deriv
    rw [hfirst]
    have hsec : HasDerivAt (fun t : ℝ ↦ 2 * (z.im - c.im + t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z.im - c.im)).const_mul 2
    exact hsec.deriv
  rw [h1, h2, hd1, hd2]
  norm_num

private lemma laplacian_quad_barrier (c : ℂ) (R ε : ℝ) (w₀ : ℂ) :
    Δ (fun w : ℂ ↦ ε * (‖w - c‖ ^ 2 - R ^ 2)) w₀ = 4 * ε := by
  have h1 : (fun w : ℂ ↦ ε * (‖w - c‖ ^ 2 - R ^ 2)) =
      ε • ((fun w : ℂ ↦ ‖w - c‖ ^ 2) - (fun _ : ℂ ↦ R ^ 2)) := by
    ext w; simp
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - c‖ ^ 2) w₀ :=
    (contDiff_norm_sub_sq c).contDiffAt
  have h3 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ ‖w - c‖ ^ 2) - (fun _ : ℂ ↦ R ^ 2)) w₀ :=
    h2.sub contDiffAt_const
  rw [h1, laplacian_smul ε h3, h2.laplacian_sub contDiffAt_const, laplacian_norm_sub_sq,
    laplacian_const]
  simp [mul_comm]

/-- **Removable-singularity subharmonicity criterion on `ℂ`:** a continuous function on `ℂ`
that is `C²` with `Δ u ≥ 0` off a single point `ζ₀` is subharmonic on all of `ℂ`. -/
theorem isSubharmonic_of_laplacian_nonneg_compl_singleton {u : ℂ → ℝ} (ζ₀ : ℂ)
    (hu_cont : Continuous u) (hu_c2 : ContDiffOn ℝ 2 u ({ζ₀}ᶜ))
    (hu_lap : ∀ z : ℂ, z ≠ ζ₀ → 0 ≤ Δ u z) :
    IsSubharmonic u := by
  refine ⟨hu_cont, fun c R hR ↦ ?_⟩
  let h : ℂ → ℝ := diskPoissonExt u c R
  have hh_harm : HarmonicOnNhd h (ball c R) :=
    harmonicOnNhd_diskPoissonExt hR hu_cont.continuousOn
  have hh_cont : ContinuousOn h (closedBall c R) :=
    continuousOn_diskPoissonExt hR hu_cont.continuousOn
  have hle_punct : ∀ z ∈ ball c R, z ≠ ζ₀ → u z ≤ h z := by
    intro z hz hzne
    obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall c R).exists_isMaxOn
      ⟨c, mem_closedBall_self hR.le⟩ (hu_cont.continuousOn.sub hh_cont)
    let M : ℝ := Max.max 1 (u wM - h wM)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_bd : ∀ w ∈ closedBall c R, u w - h w ≤ M := fun w hw ↦
      (hwM hw).trans (le_max_right _ _)
    let D : ℝ := 2 * R + ‖c - ζ₀‖ + 1
    have hD_pos : 0 < D := by positivity
    have hdist_le_D : ∀ w ∈ closedBall c R, ‖w - ζ₀‖ ≤ D := fun w hw ↦ by
      have hwc : ‖w - c‖ ≤ R := mem_closedBall_iff_norm.mp hw
      have htri : ‖w - ζ₀‖ ≤ ‖w - c‖ + ‖c - ζ₀‖ := by
        have := norm_add_le (w - c) (c - ζ₀)
        rwa [sub_add_sub_cancel] at this
      dsimp only [D]; linarith
    suffices hstep : ∀ ε > 0, ∀ δ > 0,
        u z - h z + ε * (‖z - c‖ ^ 2 - R ^ 2) + δ * Real.log (‖z - ζ₀‖ / D) ≤ 0 by
      have h1 : ∀ ε > 0, u z - h z + ε * (‖z - c‖ ^ 2 - R ^ 2) ≤ 0 := by
        intro ε hε
        by_contra hgt
        push Not at hgt
        let L : ℝ := |Real.log (‖z - ζ₀‖ / D)| + 1
        let δ : ℝ := (u z - h z + ε * (‖z - c‖ ^ 2 - R ^ 2)) / (2 * L)
        have hδ_pos : 0 < δ := by positivity
        have h2 := hstep ε hε δ hδ_pos
        have h3 : -L ≤ Real.log (‖z - ζ₀‖ / D) := by
          have := neg_abs_le (Real.log (‖z - ζ₀‖ / D))
          dsimp only [L]; linarith
        have h4 : δ * (-L) ≤ δ * Real.log (‖z - ζ₀‖ / D) :=
          mul_le_mul_of_nonneg_left h3 hδ_pos.le
        have h5 : δ * (-L) = -(u z - h z + ε * (‖z - c‖ ^ 2 - R ^ 2)) / 2 := by
          have hL_ne : L ≠ 0 := by dsimp only [L]; positivity
          dsimp only [δ]
          field_simp [hL_ne]
        linarith
      by_contra hgt
      push Not at hgt
      let ε : ℝ := (u z - h z) / (2 * (R ^ 2 + 1))
      have hε_pos : 0 < ε := by positivity
      have h2 := h1 ε hε_pos
      have h3 : -(R ^ 2 + 1) ≤ ‖z - c‖ ^ 2 - R ^ 2 := by nlinarith [norm_nonneg (z - c)]
      have h4 : ε * (-(R ^ 2 + 1)) ≤ ε * (‖z - c‖ ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hε_pos.le
      have h5 : ε * (-(R ^ 2 + 1)) = -(u z - h z) / 2 := by
        dsimp only [ε]; field_simp
      linarith
    intro ε hε δ hδ
    let ρ : ℝ := min (‖z - ζ₀‖ / 2) (D * Real.exp (-(M + 1) / δ))
    have hρ_pos : 0 < ρ := lt_min (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzne)))
      (mul_pos hD_pos (Real.exp_pos _))
    let K : Set ℂ := closedBall c R \ ball ζ₀ ρ
    have hK_comp : IsCompact K := (isCompact_closedBall c R).diff isOpen_ball
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz, by
      rw [mem_ball_iff_norm, not_lt]
      exact (min_le_left _ _).trans (by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hzne)])⟩
    let F : ℂ → ℝ := fun w ↦
      u w - h w + ε * (‖w - c‖ ^ 2 - R ^ 2) + δ * Real.log (‖w - ζ₀‖ / D)
    have hF_cont : ContinuousOn F K := by
      have hlog_cont : ContinuousOn (fun w : ℂ ↦ Real.log (‖w - ζ₀‖ / D)) K := by
        refine ContinuousOn.log ?_ fun w hw ↦ ?_
        · fun_prop
        · have hwn : ρ ≤ ‖w - ζ₀‖ := by
            have := hw.2; rwa [mem_ball_iff_norm, not_lt] at this
          exact div_ne_zero (ne_of_gt (lt_of_lt_of_le hρ_pos hwn)) hD_pos.ne'
      exact (((hu_cont.continuousOn.mono Set.sdiff_subset).sub
        (hh_cont.mono Set.sdiff_subset)).add
        (continuousOn_const.mul ((continuous_norm.comp
          (continuous_id.sub continuous_const)).pow 2 |>.sub continuous_const).continuousOn)).add
        (continuousOn_const.mul hlog_cont)
    obtain ⟨w₀, hw₀K, hw₀max⟩ := hK_comp.exists_isMaxOn ⟨z, hzK⟩ hF_cont
    suffices hFw₀ : F w₀ ≤ 0 from (hw₀max hzK).trans hFw₀
    by_cases hw₀_sph : w₀ ∈ sphere c R
    · have hnorm_eq : ‖w₀ - c‖ = R := mem_sphere_iff_norm.mp hw₀_sph
      have hh_eq : h w₀ = u w₀ := diskPoissonExt_of_notMem_ball (by
        rw [mem_ball_iff_norm, not_lt, hnorm_eq])
      have hlog_le : Real.log (‖w₀ - ζ₀‖ / D) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hD_pos).mpr (hdist_le_D w₀ hw₀K.1))
      dsimp only [F]
      rw [hh_eq, hnorm_eq]
      nlinarith
    by_cases hw₀_in_ρ : ‖w₀ - ζ₀‖ ≤ ρ
    · have hlog_le : Real.log (‖w₀ - ζ₀‖ / D) ≤ -(M + 1) / δ := by
        have hpos_w : 0 < ‖w₀ - ζ₀‖ := by
          have : ρ ≤ ‖w₀ - ζ₀‖ := by
            have := hw₀K.2; rwa [mem_ball_iff_norm, not_lt] at this
          linarith
        calc Real.log (‖w₀ - ζ₀‖ / D)
            ≤ Real.log (ρ / D) := Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_right hw₀_in_ρ hD_pos.le)
          _ ≤ Real.log (D * Real.exp (-(M + 1) / δ) / D) := Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_right (min_le_right _ _) hD_pos.le)
          _ = -(M + 1) / δ := by rw [mul_div_cancel_left₀ _ hD_pos.ne', Real.log_exp]
      have hquad_le : ‖w₀ - c‖ ^ 2 - R ^ 2 ≤ 0 := by
        have hle := mem_closedBall_iff_norm.mp hw₀K.1
        nlinarith [norm_nonneg (w₀ - c)]
      have h1 : u w₀ - h w₀ ≤ M := hM_bd w₀ hw₀K.1
      have h2 : δ * Real.log (‖w₀ - ζ₀‖ / D) ≤ -(M + 1) := by
        calc δ * Real.log (‖w₀ - ζ₀‖ / D)
            ≤ δ * (-(M + 1) / δ) := mul_le_mul_of_nonneg_left hlog_le hδ.le
          _ = -(M + 1) := mul_div_cancel₀ _ hδ.ne'
      dsimp only [F]
      nlinarith
    push Not at hw₀_in_ρ
    have hw₀_ball : w₀ ∈ ball c R := by
      rw [mem_ball_iff_norm]
      have hle := mem_closedBall_iff_norm.mp hw₀K.1
      have hne : ‖w₀ - c‖ ≠ R := by simpa [mem_sphere_iff_norm] using hw₀_sph
      exact lt_of_le_of_ne hle hne
    have hw₀_ne : w₀ ≠ ζ₀ := by
      intro heq; subst heq; simp at hw₀_in_ρ; linarith
    have hopen : IsOpen (ball c R \ closedBall ζ₀ ρ) := isOpen_ball.sdiff isClosed_closedBall
    have hw₀_int : w₀ ∈ ball c R \ closedBall ζ₀ ρ := ⟨hw₀_ball, by
      rw [mem_closedBall_iff_norm, not_le]; exact hw₀_in_ρ⟩
    have hmax_loc : IsLocalMax F w₀ := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hw₀_int) fun w hw ↦
        hw₀max ⟨ball_subset_closedBall hw.1, ?_⟩
      intro hmem
      exact hw.2 (ball_subset_closedBall hmem)
    have hu_c2_w₀ : ContDiffAt ℝ 2 u w₀ :=
      hu_c2.contDiffAt (isOpen_compl_singleton.mem_nhds hw₀_ne)
    have hh_c2_w₀ : ContDiffAt ℝ 2 h w₀ := (hh_harm w₀ hw₀_ball).1
    let q : ℂ → ℝ := fun w ↦ ε * (‖w - c‖ ^ 2 - R ^ 2)
    have hq_c2 : ContDiffAt ℝ 2 q w₀ :=
      (contDiff_const.mul ((contDiff_norm_sub_sq c).sub contDiff_const)).contDiffAt
    have hlog_harm : HarmonicAt (fun w : ℂ ↦ Real.log ‖w - ζ₀‖) w₀ := by
      have hAn : AnalyticAt ℂ (fun w : ℂ ↦ w - ζ₀) w₀ := analyticAt_id.sub analyticAt_const
      exact hAn.harmonicAt_log_norm (sub_ne_zero.mpr hw₀_ne)
    have hlogD_harm : HarmonicAt (fun w : ℂ ↦ Real.log (‖w - ζ₀‖ / D)) w₀ := by
      have hconst_harm : HarmonicAt (fun _ : ℂ ↦ Real.log D) w₀ :=
        ⟨contDiffAt_const, Eventually.of_forall fun _ ↦ by simp⟩
      refine (harmonicAt_congr_nhds ?_).mp (hlog_harm.sub hconst_harm)
      filter_upwards [isOpen_compl_singleton.mem_nhds hw₀_ne] with w hw
      rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)) hD_pos.ne']
      rfl
    let l : ℂ → ℝ := fun w ↦ δ * Real.log (‖w - ζ₀‖ / D)
    have hl_harm : HarmonicAt l w₀ := hlogD_harm.const_smul
    have hl_c2 : ContDiffAt ℝ 2 l w₀ := hl_harm.1
    have hF_eq : F = ((u - h) + q) + l := rfl
    have hF_c2 : ContDiffAt ℝ 2 F w₀ := by
      rw [hF_eq]; exact ((hu_c2_w₀.sub hh_c2_w₀).add hq_c2).add hl_c2
    have hΔ_le : Δ F w₀ ≤ 0 := laplacian_le_zero_of_isLocalMax hF_c2 hmax_loc
    have hΔ_eq : Δ F w₀ = Δ u w₀ - Δ h w₀ + Δ q w₀ + Δ l w₀ := by
      have hsub_eq : (fun x ↦ u x - h x) = u - h := rfl
      have hadd_eq : (fun x ↦ u x - h x + q x) = (u - h) + q := rfl
      have h1 := ((hu_c2_w₀.sub hh_c2_w₀).add hq_c2).laplacian_add hl_c2
      have h2 := (hu_c2_w₀.sub hh_c2_w₀).laplacian_add hq_c2
      have h3 := hu_c2_w₀.laplacian_sub hh_c2_w₀
      rw [hadd_eq] at h1
      rw [hsub_eq] at h2
      rw [hF_eq, h1, h2, h3]
    have hΔh : Δ h w₀ = 0 := (hh_harm w₀ hw₀_ball).2.eq_of_nhds
    have hΔl : Δ l w₀ = 0 := hl_harm.2.eq_of_nhds
    have hΔq : Δ q w₀ = 4 * ε := laplacian_quad_barrier c R ε w₀
    have hΔu : 0 ≤ Δ u w₀ := hu_lap w₀ hw₀_ne
    linarith
  rw [← diskPoissonExt_center hR]
  by_cases hc : c = ζ₀
  · have hseq : Tendsto (fun n : ℕ ↦ c + Complex.ofReal (R / (n + 2 : ℝ))) atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ ↦ R / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
    have hle_ev : ∀ n : ℕ, u (c + Complex.ofReal (R / (n + 2 : ℝ))) ≤
        h (c + Complex.ofReal (R / (n + 2 : ℝ))) := by
      intro n
      have hpos_n : 0 < R / (n + 2 : ℝ) := by positivity
      have hlt_R : R / (n + 2 : ℝ) < R := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        nlinarith
      refine hle_punct _ ?_ ?_
      · rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos_n]
        exact hlt_R
      · intro heq
        rw [← hc] at heq
        have h0 : Complex.ofReal (R / (n + 2 : ℝ)) = 0 := add_eq_left.mp heq
        exact hpos_n.ne' (Complex.ofReal_eq_zero.mp h0)
    have hh_cont_c : ContinuousAt h c := (hh_harm c (mem_ball_self hR)).1.continuousAt
    exact le_of_tendsto_of_tendsto (hu_cont.continuousAt.tendsto.comp hseq)
      (hh_cont_c.tendsto.comp hseq) (Eventually.of_forall hle_ev)
  · exact hle_punct c (mem_ball_self hR) hc

/-- A `C²` function `u : ℂ → ℝ` with nonnegative Laplacian everywhere is subharmonic. -/
theorem isSubharmonic_of_laplacian_nonneg {u : ℂ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_lap : ∀ z : ℂ, 0 ≤ Δ u z) :
    IsSubharmonic u :=
  isSubharmonic_of_laplacian_nonneg_compl_singleton 0 hu_c2.continuous hu_c2.contDiffOn
    fun z _ ↦ hu_lap z

/-- **Reflection subharmonicity criterion across `ℝ`:** if `u : ℂ → ℝ` is continuous, even in
`Im z`, `C²` with `Δ u ≥ 0` on `ℂ \ ℝ`, and satisfies `c₀ * y ≤ u(x + i y) - u(x)` for some
`c₀ > 0` and all `x ∈ ℝ, y > 0`, then `u` is subharmonic on `ℂ`. -/
theorem isSubharmonic_of_laplacian_nonneg_off_real_axis {u : ℂ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hu_cont : Continuous u)
    (hu_even : ∀ (x y : ℝ), u ((x : ℂ) - (y : ℂ) * Complex.I) = u ((x : ℂ) + (y : ℂ) * Complex.I))
    (hu_c2 : ContDiffOn ℝ 2 u {z : ℂ | z.im ≠ 0})
    (hu_lap : ∀ z : ℂ, z.im ≠ 0 → 0 ≤ Δ u z)
    (hu_jump : ∀ (x y : ℝ), 0 < y → c₀ * y ≤ u ((x : ℂ) + (y : ℂ) * Complex.I) - u (x : ℂ)) :
    IsSubharmonic u := by
  refine ⟨hu_cont, fun c R hR ↦ ?_⟩
  let h : ℂ → ℝ := diskPoissonExt u c R
  have hh_harm : HarmonicOnNhd h (ball c R) :=
    harmonicOnNhd_diskPoissonExt hR hu_cont.continuousOn
  have hh_cont : ContinuousOn h (closedBall c R) :=
    continuousOn_diskPoissonExt hR hu_cont.continuousOn
  suffices hstep : ∀ ε > 0, u c - h c + ε * (‖c - c‖ ^ 2 - R ^ 2) ≤ 0 by
    rw [← diskPoissonExt_center hR]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (u c - h c) / (2 * (R ^ 2 + 1))
    have hε_pos : 0 < ε := by positivity
    have h1 := hstep ε hε_pos
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub] at h1
    have h2 : ε * (-R ^ 2) = -((u c - h c) * (R ^ 2 / (2 * (R ^ 2 + 1)))) := by
      dsimp only [ε]; field_simp
    have h3 : R ^ 2 / (2 * (R ^ 2 + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : (u c - h c) * (R ^ 2 / (2 * (R ^ 2 + 1))) ≤ (u c - h c) * (1 / 2) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  intro ε hε
  let q : ℂ → ℝ := fun w ↦ ε * (‖w - c‖ ^ 2 - R ^ 2)
  let F : ℂ → ℝ := (u - h) + q
  have hF_cont : ContinuousOn F (closedBall c R) :=
    (hu_cont.continuousOn.sub hh_cont).add
      (continuousOn_const.mul ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2 |>.sub continuous_const).continuousOn)
  obtain ⟨w₀, hw₀, hw₀max⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c, mem_closedBall_self hR.le⟩ hF_cont
  suffices hFw₀ : F w₀ ≤ 0 from (hw₀max (mem_closedBall_self hR.le)).trans hFw₀
  by_cases hw₀_sph : w₀ ∈ sphere c R
  · have hnorm_eq : ‖w₀ - c‖ = R := mem_sphere_iff_norm.mp hw₀_sph
    have hh_eq : h w₀ = u w₀ := diskPoissonExt_of_notMem_ball (by
      rw [mem_ball_iff_norm, not_lt, hnorm_eq])
    simp [F, q, hh_eq, hnorm_eq]
  have hw₀_ball : w₀ ∈ ball c R := by
    rw [mem_ball_iff_norm]
    exact lt_of_le_of_ne (mem_closedBall_iff_norm.mp hw₀)
      (by simpa [mem_sphere_iff_norm] using hw₀_sph)
  have hmax_loc : IsLocalMax F w₀ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀_ball) fun w hw ↦
      hw₀max (ball_subset_closedBall hw)
  by_cases him : w₀.im ≠ 0
  · exfalso
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} :=
      (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
    have hu_c2_w₀ : ContDiffAt ℝ 2 u w₀ := hu_c2.contDiffAt (hopen.mem_nhds him)
    have hh_c2_w₀ : ContDiffAt ℝ 2 h w₀ := (hh_harm w₀ hw₀_ball).1
    have hq_c2 : ContDiffAt ℝ 2 q w₀ :=
      (contDiff_const.mul ((contDiff_norm_sub_sq c).sub contDiff_const)).contDiffAt
    have hΔ_le : Δ F w₀ ≤ 0 :=
      laplacian_le_zero_of_isLocalMax ((hu_c2_w₀.sub hh_c2_w₀).add hq_c2) hmax_loc
    have hΔ_eq : Δ F w₀ = Δ u w₀ - Δ h w₀ + Δ q w₀ := by
      have hsub_eq : (fun x ↦ u x - h x) = u - h := rfl
      have h1 := (hu_c2_w₀.sub hh_c2_w₀).laplacian_add hq_c2
      have h2 := hu_c2_w₀.laplacian_sub hh_c2_w₀
      rw [hsub_eq] at h1
      change Δ ((u - h) + q) w₀ = _
      rw [h1, h2]
    have hΔh : Δ h w₀ = 0 := (hh_harm w₀ hw₀_ball).2.eq_of_nhds
    have hΔq : Δ q w₀ = 4 * ε := laplacian_quad_barrier c R ε w₀
    linarith [hu_lap w₀ him]
  · exfalso
    push Not at him
    have hw₀_re : w₀ = (w₀.re : ℂ) := Complex.ext rfl (by simp [him])
    let g : ℝ → ℝ := fun y ↦ h ((w₀.re : ℂ) + (y : ℂ) * Complex.I) -
      q ((w₀.re : ℂ) + (y : ℂ) * Complex.I)
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hline : DifferentiableAt ℝ (fun y : ℝ ↦ (w₀.re : ℂ) + (y : ℂ) * Complex.I) 0 := by
        have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ (y : ℂ)) 0 := Complex.ofRealCLM.differentiableAt
        exact (differentiableAt_const _).add (h1.mul_const Complex.I)
      have hh_diff : DifferentiableAt ℝ h ((w₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        simpa [← hw₀_re] using (hh_harm w₀ hw₀_ball).1.differentiableAt (by norm_num)
      have hq_diff : DifferentiableAt ℝ q ((w₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        have h1 : ContDiff ℝ 2 q :=
          contDiff_const.mul ((contDiff_norm_sub_sq c).sub contDiff_const)
        exact (h1.differentiable (by norm_num)).differentiableAt
      exact (hh_diff.comp 0 hline).sub (hq_diff.comp 0 hline)
    have hsym_lim : Tendsto (fun y : ℝ ↦ (g y + g (-y) - 2 * g 0) / y) (𝓝[>] 0) (𝓝 0) := by
      have hpos_lim : Tendsto (fun y : ℝ ↦ (g y - g 0) / y) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
        have := hg_diff.hasDerivAt.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using this
      have hneg_lim : Tendsto (fun y : ℝ ↦ (g (-y) - g 0) / y) (𝓝[>] 0) (𝓝 (-deriv g 0)) := by
        have h1 := hg_diff.hasDerivAt.tendsto_slope_zero_left
        have hneg0 : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          have hc : ContinuousAt (fun y : ℝ ↦ -y) 0 := continuous_neg.continuousAt
          have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa using hc.tendsto
          exact ht.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg0
            (eventually_nhdsWithin_of_forall fun y hy ↦ neg_lt_zero.mpr hy)
        have h3 := (h1.comp h2).neg
        refine h3.congr fun y ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hsum := hpos_lim.add hneg_lim
      rw [add_neg_cancel] at hsum
      refine hsum.congr fun y ↦ ?_
      ring
    have hge_ev : ∀ᶠ y in 𝓝[>] (0 : ℝ), 2 * c₀ ≤ (g y + g (-y) - 2 * g 0) / y := by
      have hcont_p : Continuous (fun y : ℝ ↦ (w₀.re : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      have hcont_m : Continuous (fun y : ℝ ↦ (w₀.re : ℂ) - (y : ℂ) * Complex.I) := by fun_prop
      have hmax_ev : ∀ᶠ z : ℂ in 𝓝 w₀, F z ≤ F w₀ := hmax_loc
      have hmax_p0 : ∀ᶠ z : ℂ in 𝓝 ((w₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I), F z ≤ F w₀ := by
        simpa [← hw₀_re] using hmax_ev
      have hmax_m0 : ∀ᶠ z : ℂ in 𝓝 ((w₀.re : ℂ) - ((0 : ℝ) : ℂ) * Complex.I), F z ≤ F w₀ := by
        simpa [← hw₀_re] using hmax_ev
      have hmax_p : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), F ((w₀.re : ℂ) + (y : ℂ) * Complex.I) ≤ F w₀ :=
        hcont_p.continuousAt.tendsto.eventually hmax_p0
      have hmax_m : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), F ((w₀.re : ℂ) - (y : ℂ) * Complex.I) ≤ F w₀ :=
        hcont_m.continuousAt.tendsto.eventually hmax_m0
      filter_upwards [hmax_p.filter_mono nhdsWithin_le_nhds,
        hmax_m.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hp hm hy_pos
      have hp' : u ((w₀.re : ℂ) + (y : ℂ) * Complex.I) - u (w₀.re : ℂ) ≤ g y - g 0 := by
        dsimp only [F, g, Pi.add_apply, Pi.sub_apply] at hp ⊢
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [hw₀_re, Complex.ofReal_re] at hp
        linarith
      have hm' : u ((w₀.re : ℂ) + (y : ℂ) * Complex.I) - u (w₀.re : ℂ) ≤ g (-y) - g 0 := by
        dsimp only [F, g, Pi.add_apply, Pi.sub_apply] at hm ⊢
        rw [hu_even w₀.re y] at hm
        have hneg_eq : (w₀.re : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
            (w₀.re : ℂ) - (y : ℂ) * Complex.I := by push_cast; ring
        rw [hneg_eq]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [hw₀_re, Complex.ofReal_re] at hm
        linarith
      have hjump := hu_jump w₀.re y hy_pos
      rw [le_div_iff₀ hy_pos]
      linarith
    have hle0 : 2 * c₀ ≤ 0 := ge_of_tendsto hsym_lim hge_ev
    linarith

/-! ### 3. Real/imaginary coordinate maps and plurisubharmonic functions on `ℂᵈ` -/

section SeveralVariables

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-- Real part projection `ℂᵈ → ℝᵈ`. -/
noncomputable def reVec (z : ℂᵈ) : ℝᵈ :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ (z i).re

/-- Imaginary part projection `ℂᵈ → ℝᵈ`. -/
noncomputable def imVec (z : ℂᵈ) : ℝᵈ :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ (z i).im

/-- Canonical real embedding `ℝᵈ → ℂᵈ`. -/
noncomputable def ofRealVec (x : ℝᵈ) : ℂᵈ :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm fun i ↦ (x i : ℂ)

/-- Assemble `x + i y ∈ ℂᵈ` from `x, y ∈ ℝᵈ`. -/
noncomputable def mkComplexVec (x y : ℝᵈ) : ℂᵈ :=
  ofRealVec x + Complex.I • ofRealVec y

@[simp] lemma reVec_apply (z : ℂᵈ) (i : Fin d) : reVec z i = (z i).re := rfl
@[simp] lemma imVec_apply (z : ℂᵈ) (i : Fin d) : imVec z i = (z i).im := rfl
@[simp] lemma ofRealVec_apply (x : ℝᵈ) (i : Fin d) : ofRealVec x i = (x i : ℂ) := rfl

@[simp] lemma mkComplexVec_apply (x y : ℝᵈ) (i : Fin d) :
    mkComplexVec x y i = (x i : ℂ) + Complex.I * (y i : ℂ) := by
  simp [mkComplexVec]

@[simp] lemma reVec_mkComplexVec (x y : ℝᵈ) : reVec (mkComplexVec x y) = x := by
  ext i; simp

@[simp] lemma imVec_mkComplexVec (x y : ℝᵈ) : imVec (mkComplexVec x y) = y := by
  ext i; simp

@[simp] lemma mkComplexVec_reVec_imVec (z : ℂᵈ) : mkComplexVec (reVec z) (imVec z) = z := by
  ext i
  apply Complex.ext <;> simp

lemma reVec_add (z w : ℂᵈ) : reVec (z + w) = reVec z + reVec w := by ext i; simp
lemma imVec_add (z w : ℂᵈ) : imVec (z + w) = imVec z + imVec w := by ext i; simp
lemma reVec_smul (t : ℝ) (z : ℂᵈ) : reVec (t • z) = t • reVec z := by ext i; simp
lemma imVec_smul (t : ℝ) (z : ℂᵈ) : imVec (t • z) = t • imVec z := by ext i; simp
lemma ofRealVec_add (x y : ℝᵈ) : ofRealVec (x + y) = ofRealVec x + ofRealVec y := by ext i; simp
lemma ofRealVec_smul (t : ℝ) (x : ℝᵈ) : ofRealVec (t • x) = t • ofRealVec x := by ext i; simp

/-- `reVec` as a continuous `ℝ`-linear map `ℂᵈ →L[ℝ] ℝᵈ`. -/
noncomputable def reVecCLM : ℂᵈ →L[ℝ] ℝᵈ :=
  LinearMap.mkContinuous
    { toFun := reVec
      map_add' := reVec_add
      map_smul' := reVec_smul }
    1 fun z ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      change ‖(z i).re‖ ^ 2 ≤ ‖z i‖ ^ 2
      rw [Real.norm_eq_abs]
      have h := Complex.abs_re_le_norm (z i)
      nlinarith [abs_nonneg (z i).re]

/-- `imVec` as a continuous `ℝ`-linear map `ℂᵈ →L[ℝ] ℝᵈ`. -/
noncomputable def imVecCLM : ℂᵈ →L[ℝ] ℝᵈ :=
  LinearMap.mkContinuous
    { toFun := imVec
      map_add' := imVec_add
      map_smul' := imVec_smul }
    1 fun z ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      change ‖(z i).im‖ ^ 2 ≤ ‖z i‖ ^ 2
      rw [Real.norm_eq_abs]
      have h := Complex.abs_im_le_norm (z i)
      nlinarith [abs_nonneg (z i).im]

/-- `ofRealVec` as a continuous `ℝ`-linear map `ℝᵈ →L[ℝ] ℂᵈ`. -/
noncomputable def ofRealVecCLM : ℝᵈ →L[ℝ] ℂᵈ :=
  LinearMap.mkContinuous
    { toFun := ofRealVec
      map_add' := ofRealVec_add
      map_smul' := ofRealVec_smul }
    1 fun x ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp))

@[simp] lemma reVecCLM_apply (z : ℂᵈ) : reVecCLM z = reVec z := rfl
@[simp] lemma imVecCLM_apply (z : ℂᵈ) : imVecCLM z = imVec z := rfl
@[simp] lemma ofRealVecCLM_apply (x : ℝᵈ) : ofRealVecCLM x = ofRealVec x := rfl

lemma continuous_reVec : Continuous (reVec (d := d)) := reVecCLM.continuous
lemma continuous_imVec : Continuous (imVec (d := d)) := imVecCLM.continuous
lemma continuous_ofRealVec : Continuous (ofRealVec (d := d)) := ofRealVecCLM.continuous

lemma norm_mkComplexVec_sq (x y : ℝᵈ) :
    ‖mkComplexVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mkComplexVec_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs]
  ring

lemma isOpen_compl_realSubspace : IsOpen {z : ℂᵈ | imVec z ≠ 0} :=
  (isClosed_eq continuous_imVec continuous_const).isOpen_compl

/-- A continuous function `u : ℂᵈ → ℝ` is plurisubharmonic if its restriction to every complex line
`ζ ↦ u (z + ζ • v)` is subharmonic on `ℂ`. -/
def IsPlurisubharmonic (u : ℂᵈ → ℝ) : Prop :=
  Continuous u ∧ ∀ (z v : ℂᵈ), IsSubharmonic (fun ζ : ℂ ↦ u (z + ζ • v))

lemma IsPlurisubharmonic.add {u v : ℂᵈ → ℝ}
    (hu : IsPlurisubharmonic u) (hv : IsPlurisubharmonic v) :
    IsPlurisubharmonic (fun z ↦ u z + v z) :=
  ⟨hu.1.add hv.1, fun z w ↦ (hu.2 z w).add (hv.2 z w)⟩

lemma IsPlurisubharmonic.const_smul {u : ℂᵈ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : IsPlurisubharmonic u) :
    IsPlurisubharmonic (fun z ↦ a * u z) :=
  ⟨continuous_const.mul hu.1, fun z w ↦ (hu.2 z w).const_smul ha⟩

lemma IsPlurisubharmonic.max {u v : ℂᵈ → ℝ}
    (hu : IsPlurisubharmonic u) (hv : IsPlurisubharmonic v) :
    IsPlurisubharmonic (fun z ↦ Max.max (u z) (v z)) :=
  ⟨hu.1.max hv.1, fun z w ↦ (hu.2 z w).max (hv.2 z w)⟩

private lemma contDiff_complexLine (z v : ℂᵈ) :
    ContDiff ℝ 2 (fun ζ : ℂ ↦ z + ζ • v) := by
  let L : ℂ →L[ℝ] ℂᵈ :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ
  have heq : (fun ζ : ℂ ↦ z + ζ • v) = fun ζ ↦ z + L ζ := by ext ζ; simp [L]
  rw [heq]
  exact contDiff_const.add L.contDiff

/-- Slice Laplacian of `ζ ↦ u (z + ζ • v)` at `ζ₀` equals the complex Hessian quadratic form
`D²u(z + ζ₀ • v)(v, v) + D²u(z + ζ₀ • v)(i v, i v)`. -/
lemma laplacian_slice_eq_iteratedFDeriv {u : ℂᵈ → ℝ} {z v : ℂᵈ} {ζ₀ : ℂ}
    (hu : ContDiffAt ℝ 2 u (z + ζ₀ • v)) :
    Δ (fun ζ : ℂ ↦ u (z + ζ • v)) ζ₀ =
      iteratedFDeriv ℝ 2 u (z + ζ₀ • v) ![v, v] +
        iteratedFDeriv ℝ 2 u (z + ζ₀ • v) ![Complex.I • v, Complex.I • v] := by
  have haff : ContDiff ℝ 2 (fun ζ : ℂ ↦ z + ζ • v) := contDiff_complexLine z v
  have hcomp : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ u (z + ζ • v)) ζ₀ := hu.comp ζ₀ haff.contDiffAt
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [← deriv_deriv_line_eq_iteratedFDeriv hcomp, ← deriv_deriv_line_eq_iteratedFDeriv hcomp,
    ← deriv_deriv_line_eq_iteratedFDeriv hu, ← deriv_deriv_line_eq_iteratedFDeriv hu]
  have hfn1 : (fun t : ℝ ↦ u (z + (ζ₀ + t • (1 : ℂ)) • v)) =
      fun t : ℝ ↦ u (z + ζ₀ • v + t • v) := by
    ext t
    congr 1
    simp [add_smul, add_assoc]
  have hfn2 : (fun t : ℝ ↦ u (z + (ζ₀ + t • Complex.I) • v)) =
      fun t : ℝ ↦ u (z + ζ₀ • v + t • (Complex.I • v)) := by
    ext t
    congr 1
    rw [add_smul, ← add_assoc, smul_assoc]
  rw [hfn1, hfn2]

private lemma tendsto_circleAverage_of_tendsto_center {u : ℂᵈ → ℝ} (hu_cont : Continuous u)
    {seq : ℕ → ℂᵈ} {z₀ v : ℂᵈ} (hseq : Tendsto seq atTop (𝓝 z₀)) (c : ℂ) (R : ℝ)
    {M : ℝ} (hbd : ∀ n θ, θ ∈ Icc (0 : ℝ) (2 * Real.pi) → ‖u (seq n + circleMap c R θ • v)‖ ≤ M) :
    Tendsto (fun n : ℕ ↦ Real.circleAverage (fun ζ : ℂ ↦ u (seq n + ζ • v)) c R)
      atTop (𝓝 (Real.circleAverage (fun ζ : ℂ ↦ u (z₀ + ζ • v)) c R)) := by
  simp only [Real.circleAverage_def]
  refine Tendsto.const_smul ?_ (2 * Real.pi)⁻¹
  let L_v : ℂ →L[ℝ] ℂᵈ :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ
  have hL_eq : ∀ ζ : ℂ, L_v ζ = ζ • v := fun _ ↦ rfl
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hc : Continuous (fun θ : ℝ ↦ u (seq n + L_v (circleMap c R θ))) :=
      hu_cont.comp (continuous_const.add (L_v.continuous.comp (continuous_circleMap c R)))
    simpa only [hL_eq] using hc.aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
    exact hbd n θ ⟨hθ.1.le, hθ.2⟩
  · refine Eventually.of_forall fun θ _ ↦ ?_
    exact hu_cont.continuousAt.tendsto.comp (hseq.add tendsto_const_nhds)

/-- **Higher-dimensional plurisubharmonicity criterion (`d ≥ 2`):** a continuous function on `ℂᵈ`
that is `C²` on `ℂᵈ \ ℝᵈ` with nonnegative slice Laplacian `D²u(z)(v, v) + D²u(z)(i v, i v) ≥ 0`
for all `z ∈ ℂᵈ \ ℝᵈ` and `v ∈ ℂᵈ` is plurisubharmonic on all of `ℂᵈ`. -/
theorem isPlurisubharmonic_of_secondDeriv_nonneg_off_real (hd : 2 ≤ d) {u : ℂᵈ → ℝ}
    (hu_cont : Continuous u)
    (hu_c2 : ContDiffOn ℝ 2 u {z : ℂᵈ | imVec z ≠ 0})
    (hu_psh : ∀ z : ℂᵈ, imVec z ≠ 0 → ∀ v : ℂᵈ,
      0 ≤ iteratedFDeriv ℝ 2 u z ![v, v] +
        iteratedFDeriv ℝ 2 u z ![Complex.I • v, Complex.I • v]) :
    IsPlurisubharmonic u := by
  refine ⟨hu_cont, fun z₀ v ↦ ?_⟩
  let T : ℂ →ₗ[ℝ] ℝᵈ :=
    { toFun := fun ζ ↦ imVec (ζ • v)
      map_add' := fun ζ₁ ζ₂ ↦ by rw [add_smul, imVec_add]
      map_smul' := fun r ζ ↦ by
        simp only [RingHom.id_apply]
        rw [smul_assoc, imVec_smul] }
  have hsub_disj : ∀ z₁ : ℂᵈ, (∀ ζ : ℂ, imVec (z₁ + ζ • v) ≠ 0) →
      IsSubharmonic (fun ζ : ℂ ↦ u (z₁ + ζ • v)) := by
    intro z₁ hdisj
    have haff : ContDiff ℝ 2 (fun ζ : ℂ ↦ z₁ + ζ • v) := contDiff_complexLine z₁ v
    have hcomp_c2 : ContDiff ℝ 2 (fun ζ : ℂ ↦ u (z₁ + ζ • v)) := by
      rw [contDiff_iff_contDiffAt]
      intro ζ
      exact (hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (hdisj ζ))).comp ζ
        haff.contDiffAt
    refine isSubharmonic_of_laplacian_nonneg hcomp_c2 fun ζ ↦ ?_
    rw [laplacian_slice_eq_iteratedFDeriv
      (hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (hdisj ζ)))]
    exact hu_psh _ (hdisj ζ) v
  by_cases hinj : Function.Injective T
  · by_cases hhit : ∃ ζ₀ : ℂ, imVec (z₀ + ζ₀ • v) = 0
    · obtain ⟨ζ₀, hζ₀⟩ := hhit
      have huniq : ∀ ζ : ℂ, ζ ≠ ζ₀ → imVec (z₀ + ζ • v) ≠ 0 := by
        intro ζ hne heq
        have hT : T ζ = T ζ₀ := by
          have h1 : imVec z₀ + T ζ = 0 := by simpa [T, imVec_add] using heq
          have h2 : imVec z₀ + T ζ₀ = 0 := by simpa [T, imVec_add] using hζ₀
          exact add_left_cancel (h1.trans h2.symm)
        exact hne (hinj hT)
      have haff : ContDiff ℝ 2 (fun ζ : ℂ ↦ z₀ + ζ • v) := contDiff_complexLine z₀ v
      refine isSubharmonic_of_laplacian_nonneg_compl_singleton ζ₀
        (hu_cont.comp haff.continuous) ?_ fun ζ hne ↦ ?_
      · intro ζ hne
        exact ((hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (huniq ζ hne))).comp ζ
          haff.contDiffAt).contDiffWithinAt
      · rw [laplacian_slice_eq_iteratedFDeriv
          (hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (huniq ζ hne)))]
        exact hu_psh _ (huniq ζ hne) v
    · push Not at hhit
      exact hsub_disj z₀ hhit
  · by_cases him_mem : imVec z₀ ∈ LinearMap.range T
    · have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        exact hinj (LinearMap.ker_eq_bot.mp hbot)
      have hker_nontriv : Nontrivial (LinearMap.ker T) :=
        Submodule.nontrivial_iff_ne_bot.mpr hker_ne
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) :=
        Module.finrank_pos_iff.mpr hker_nontriv
      have hrn := LinearMap.finrank_range_add_finrank_ker T
      have hfinC : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      have hrange_lt : Module.finrank ℝ (LinearMap.range T) < Module.finrank ℝ ℝᵈ := by
        have hfinRd : Module.finrank ℝ ℝᵈ = d := finrank_euclideanSpace_fin
        omega
      have hrange_ne_top : LinearMap.range T ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top] at hrange_lt
        exact lt_irrefl _ hrange_lt
      have hex_e : ∃ e : ℝᵈ, e ∉ LinearMap.range T := by
        by_contra hall
        push Not at hall
        exact hrange_ne_top (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨e, he⟩ := hex_e
      have haff_cont : Continuous (fun ζ : ℂ ↦ u (z₀ + ζ • v)) :=
        hu_cont.comp (contDiff_complexLine z₀ v).continuous
      refine ⟨haff_cont, fun c R hR ↦ ?_⟩
      let eI : ℂᵈ := Complex.I • ofRealVec e
      have hpert : ∀ ε : ℝ, 0 < ε →
          u (z₀ + ε • eI + c • v) ≤
            Real.circleAverage (fun ζ : ℂ ↦ u (z₀ + ε • eI + ζ • v)) c R := by
        intro ε hε
        refine (hsub_disj (z₀ + ε • eI) fun ζ heq ↦ ?_).2 c R hR
        have him_i : imVec (ε • eI) = ε • e := by
          ext i; simp [eI]
        have hsum : imVec z₀ + ε • e + T ζ = 0 := by
          simpa [T, imVec_add, him_i, add_assoc] using heq
        have he_eq : e = -(ε⁻¹ • (imVec z₀ + T ζ)) := by
          have h1 : ε • e = -(imVec z₀ + T ζ) := by
            apply eq_neg_of_add_eq_zero_left
            rw [← hsum]; abel
          calc e = ε⁻¹ • (ε • e) := (inv_smul_smul₀ hε.ne' e).symm
            _ = ε⁻¹ • (-(imVec z₀ + T ζ)) := by rw [h1]
            _ = -(ε⁻¹ • (imVec z₀ + T ζ)) := smul_neg _ _
        rw [he_eq] at he
        exact he ((LinearMap.range T).neg_mem ((LinearMap.range T).smul_mem ε⁻¹
          ((LinearMap.range T).add_mem him_mem ⟨ζ, rfl⟩)))
      let seq : ℕ → ℂᵈ := fun n ↦ z₀ + ((n + 1 : ℝ)⁻¹ : ℝ) • eI
      have hseq_lim : Tendsto seq atTop (𝓝 z₀) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ) • eI) atTop (𝓝 0) := by
          simpa using h0.smul_const eI
        simpa [seq] using tendsto_const_nhds.add h1
      have hlhs_lim : Tendsto (fun n : ℕ ↦ u (seq n + c • v)) atTop (𝓝 (u (z₀ + c • v))) :=
        hu_cont.continuousAt.tendsto.comp (hseq_lim.add tendsto_const_nhds)
      let L_v : ℂ →L[ℝ] ℂᵈ :=
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ
      let L_e : ℝ →L[ℝ] ℂᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) eI
      let G : ℝ × ℝ → ℝ := fun p ↦ ‖u (z₀ + L_e p.1 + L_v (circleMap c R p.2))‖
      have hG_cont : Continuous G :=
        continuous_norm.comp (hu_cont.comp ((continuous_const.add
          (L_e.continuous.comp continuous_fst)).add
          (L_v.continuous.comp ((continuous_circleMap c R).comp continuous_snd))))
      obtain ⟨pM, _, hpM⟩ :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_isMaxOn
          ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr (by positivity)⟩⟩
          hG_cont.continuousOn
      have hbd : ∀ n θ, θ ∈ Icc (0 : ℝ) (2 * Real.pi) →
          ‖u (seq n + circleMap c R θ • v)‖ ≤ G pM := by
        intro n θ hθ
        have hmem : (((n + 1 : ℝ)⁻¹ : ℝ), θ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩, hθ⟩
        have hG_eq : ‖u (seq n + circleMap c R θ • v)‖ = G (((n + 1 : ℝ)⁻¹ : ℝ), θ) := rfl
        rw [hG_eq]
        exact hpM hmem
      have hrhs_lim := tendsto_circleAverage_of_tendsto_center hu_cont hseq_lim c R hbd
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
        (Eventually.of_forall fun n ↦ hpert (n + 1 : ℝ)⁻¹ (by positivity))
    · refine hsub_disj z₀ fun ζ heq ↦ him_mem ?_
      refine ⟨-ζ, ?_⟩
      have h1 : imVec z₀ + T ζ = 0 := by simpa [T, imVec_add] using heq
      rw [map_neg, eq_neg_of_add_eq_zero_right h1, neg_neg]

/-- **One-dimensional plurisubharmonicity criterion (`d = 1`):** lifts the reflection criterion
across `ℝ` to `EuclideanSpace ℂ (Fin 1)`. -/
theorem isPlurisubharmonic_of_dim_one {u : EuclideanSpace ℂ (Fin 1) → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hu_cont : Continuous u)
    (hu_even : ∀ x y : ℝ,
      u (mkComplexVec (EuclideanSpace.single 0 x) (EuclideanSpace.single 0 (-y))) =
        u (mkComplexVec (EuclideanSpace.single 0 x) (EuclideanSpace.single 0 y)))
    (hu_c2 : ContDiffOn ℝ 2 u {z : EuclideanSpace ℂ (Fin 1) | imVec z ≠ 0})
    (hu_lap : ∀ z : EuclideanSpace ℂ (Fin 1), imVec z ≠ 0 →
      0 ≤ iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] +
        iteratedFDeriv ℝ 2 u z
          ![Complex.I • EuclideanSpace.single 0 1, Complex.I • EuclideanSpace.single 0 1])
    (hu_jump : ∀ x y : ℝ, 0 < y →
      c₀ * y ≤ u (mkComplexVec (EuclideanSpace.single 0 x) (EuclideanSpace.single 0 y)) -
        u (mkComplexVec (EuclideanSpace.single 0 x) 0)) :
    IsPlurisubharmonic u := by
  let e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let f : ℂ → ℝ := fun ζ ↦ u (ζ • e0)
  have hsingle_eq : ∀ ζ : ℂ, ζ • e0 =
      mkComplexVec (EuclideanSpace.single 0 ζ.re) (EuclideanSpace.single 0 ζ.im) := by
    intro ζ
    ext i
    fin_cases i
    simp [e0, mkComplexVec_apply, mul_comm Complex.I, Complex.re_add_im]
  have him_ne : ∀ ζ : ℂ, ζ.im ≠ 0 → imVec (ζ • e0) ≠ 0 := by
    intro ζ hne heq
    have h0 : imVec (ζ • e0) 0 = 0 := by rw [heq]; rfl
    have he0 : e0 0 = 1 := by simp [e0]
    have h1 : imVec (ζ • e0) 0 = ζ.im := by
      rw [imVec_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
    exact hne (h1.symm.trans h0)
  have hf_sub : IsSubharmonic f := by
    have hline_c2 : ContDiff ℝ 2 (fun w : ℂ ↦ w • e0) := by
      have h := contDiff_complexLine (0 : EuclideanSpace ℂ (Fin 1)) e0
      simpa using h
    refine isSubharmonic_of_laplacian_nonneg_off_real_axis hc₀
      (hu_cont.comp hline_c2.continuous) ?_ ?_ ?_ ?_
    · intro x y
      dsimp only [f]
      rw [hsingle_eq, hsingle_eq]
      simp [hu_even x y]
    · intro ζ hζ
      exact ((hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (him_ne ζ hζ))).comp ζ
        hline_c2.contDiffAt).contDiffWithinAt
    · intro ζ hζ
      have heq : f = fun w : ℂ ↦ u (0 + w • e0) := by ext w; simp [f]
      rw [heq, laplacian_slice_eq_iteratedFDeriv (by
        simpa using hu_c2.contDiffAt (isOpen_compl_realSubspace.mem_nhds (him_ne ζ hζ)))]
      simpa using hu_lap (ζ • e0) (him_ne ζ hζ)
    · intro x y hy
      dsimp only [f]
      rw [hsingle_eq, hsingle_eq]
      have h0 : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) = 0 := by ext i; simp
      simpa [h0] using hu_jump x y hy
  refine ⟨hu_cont, fun z v ↦ ?_⟩
  have hrew : (fun ζ : ℂ ↦ u (z + ζ • v)) = fun ζ : ℂ ↦ f (z 0 + v 0 * ζ) := by
    ext ζ
    dsimp only [f]
    congr 1
    ext i
    fin_cases i
    simp [e0, mul_comm]
  rw [hrew]
  exact hf_sub.comp_affine (z 0) (v 0)

/-- Link between the slice second derivative form and `MetaMathlibExt.complexHessian` on `ℂᵈ`. -/
lemma complexHessian_diag_re_eq {u : ℂᵈ → ℝ} {z : ℂᵈ} (j : Fin d) :
    4 * (MetaMathlibExt.complexHessian u z j j).re =
      iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] +
        iteratedFDeriv ℝ 2 u z
          ![Complex.I • EuclideanSpace.single j 1, Complex.I • EuclideanSpace.single j 1] := by
  rw [MetaMathlibExt.complexHessian_apply, MetaMathlibExt.realHessian,
    MetaMathlibExt.realHessian]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end SeveralVariables

end MathlibExt.Analysis.Complex.Plurisubharmonic
