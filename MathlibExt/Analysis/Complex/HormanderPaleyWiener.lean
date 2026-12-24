/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HormanderMollifier
public import MathlibExt.Analysis.Complex.Plurisubharmonic
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Bases
import MathlibExt.Analysis.Complex.HormanderDbar

/-!
# Complex Hessian criteria, real PSH mollification, normal families, and Paley–Wiener on `ℂᵈ`

This module provides the four complex-analytic building blocks bridging `HormanderDbar` and
`FractalUncertaintyPSHBM` to the analytic Beurling–Malliavin theorem (`FractalUncertaintyABM`):

1. **Slice Laplacian and Levi form:**
   - `leviForm_eq_laplacian_slice`: for `C²` functions `u : ℂᵈ → ℝ`,
     `4 * Re ∑_{j,k} w̄_j u_{k j̄}(z) w_k = Δ (ζ ↦ u (z + ζ • v)) 0`.
   - `laplacian_nonneg_of_isSubharmonic` and `leviForm_nonneg_of_contDiff_isPlurisubharmonic`:
     every `C²` plurisubharmonic function has positive semidefinite complex Hessian.
   - `leviForm_log_norm_sq_add_ge`: exact Levi lower bound `a / (‖z‖² + a)²` for
     `z ↦ log (‖z‖² + a)` (`a > 0`).
2. **Real radial mollification of plurisubharmonic functions (`mollifyReal`):**
   preserves plurisubharmonicity and yields `C^∞` smoothings.
3. **Locally uniform normal-family compactness
   (`exists_subseq_tendsto_entire_of_locally_bounded`):**
   every locally uniformly bounded sequence of entire functions on `ℂᵈ` admits a subsequence
   converging uniformly on every closed ball to an entire function.
4. **Entire `csinc` damping and Paley–Wiener support theorem:**
   - `csinc` (`dslope Complex.sin 0`): entire with `csinc 0 = 1` and exponential/polynomial decay.
   - `fourierInv_eq_zero_of_norm_gt_of_entire_exp_type` and
     `fourier_fourierInv_eq_of_entire_exp_type`: every entire `G : ℂᵈ → ℂ` with
     `‖G(x + i y)‖ ≤ C (1 + ‖x‖)^{-2 d} e^{R ‖y‖}` has inverse Fourier transform supported in
     `closedBall 0 (R / (2 π))` and satisfies `𝓕 (𝓕⁻ (G ∘ ofRealVec)) = G ∘ ofRealVec`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.HormanderPaleyWiener

open MeasureTheory Metric Real Set Topology Filter FourierTransform InnerProductSpace Laplacian
open MathlibExt.Analysis.Complex.HormanderBochner
open MathlibExt.Analysis.Complex.HormanderMollifier
open MathlibExt.Analysis.Complex.Plurisubharmonic
open scoped ComplexConjugate InnerProductSpace ENNReal Laplacian

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Slice Laplacian, `C²` PSH Levi positivity, and `log(‖z‖² + a)` Levi lower bound -/

/-- The complex Levi quadratic form of `u : ℂᵈ → ℝ` at `z` evaluated on `w : Fin d → ℂ`. -/
noncomputable def leviForm (u : ℂᵈ → ℝ) (z : ℂᵈ) (w : Fin d → ℂ) : ℝ :=
  (∑ j : Fin d, ∑ k : Fin d,
    starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian u z k j * w k).re

lemma leviForm_add {u v : ℂᵈ → ℝ} {z : ℂᵈ} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (w : Fin d → ℂ) :
    leviForm (fun x ↦ u x + v x) z w = leviForm u z w + leviForm v z w := by
  have hreal : ∀ a b : ℂᵈ, MetaMathlibExt.realHessian (fun x ↦ u x + v x) z a b =
      MetaMathlibExt.realHessian u z a b + MetaMathlibExt.realHessian v z a b := by
    intro a b
    unfold MetaMathlibExt.realHessian
    have hf : fderiv ℝ (fun x : ℂᵈ ↦ u x + v x) =ᶠ[𝓝 z]
        fun x ↦ fderiv ℝ u x + fderiv ℝ v x := by
      filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with x hux hvx
      exact fderiv_fun_add (hux.differentiableAt (by norm_num))
        (hvx.differentiableAt (by norm_num))
    rw [hf.fderiv_eq, fderiv_fun_add
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
    simp
  have hcmplx : ∀ k j : Fin d, MetaMathlibExt.complexHessian (fun x ↦ u x + v x) z k j =
      MetaMathlibExt.complexHessian u z k j + MetaMathlibExt.complexHessian v z k j := by
    intro k j
    simp only [MetaMathlibExt.complexHessian_apply, hreal]
    push_cast
    ring
  unfold leviForm
  simp_rw [hcmplx, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

lemma leviForm_const_mul {u : ℂᵈ → ℝ} {z : ℂᵈ} (hu : ContDiffAt ℝ 2 u z) (a : ℝ)
    (w : Fin d → ℂ) :
    leviForm (fun x ↦ a * u x) z w = a * leviForm u z w := by
  have hreal : ∀ p q : ℂᵈ, MetaMathlibExt.realHessian (fun x ↦ a * u x) z p q =
      a * MetaMathlibExt.realHessian u z p q := by
    intro p q
    unfold MetaMathlibExt.realHessian
    have hf : fderiv ℝ (fun x : ℂᵈ ↦ a * u x) =ᶠ[𝓝 z]
        fun x ↦ a • fderiv ℝ u x := by
      filter_upwards [hu.eventually (by simp)] with x hux
      exact fderiv_const_mul (hux.differentiableAt (by norm_num)) a
    rw [hf.fderiv_eq, fderiv_fun_const_smul
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
    simp
  have hcmplx : ∀ k j : Fin d, MetaMathlibExt.complexHessian (fun x ↦ a * u x) z k j =
      (a : ℂ) * MetaMathlibExt.complexHessian u z k j := by
    intro k j
    simp only [MetaMathlibExt.complexHessian_apply, hreal]
    push_cast
    ring
  unfold leviForm
  have hsum : (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian (fun x ↦ a * u x) z k j * w k) =
      (a : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian u z k j * w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcmplx k j]; ring
  rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Slice Laplacian equals four times the Levi form:** for `u : ℂᵈ → ℝ` of class `C²` at `z`,
with `v = ∑ j, w j • stdBasis j`, we have
`4 * leviForm u z w = Δ (fun ζ : ℂ ↦ u (z + ζ • v)) 0`. -/
theorem leviForm_eq_laplacian_slice {u : ℂᵈ → ℝ} {z : ℂᵈ} (hu : ContDiffAt ℝ 2 u z)
    (w : Fin d → ℂ) :
    4 * leviForm u z w =
      Δ (fun ζ : ℂ ↦ u (z + ζ • (∑ j : Fin d, w j • stdBasis j))) 0 := by
  let v : ℂᵈ := ∑ j : Fin d, w j • stdBasis j
  have hu0 : ContDiffAt ℝ 2 u (z + (0 : ℂ) • v) := by simpa using hu
  rw [laplacian_slice_eq_iteratedFDeriv hu0]
  simp only [zero_smul, add_zero]
  let B : ℂᵈ →L[ℝ] ℂᵈ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) z
  have hsymm : ∀ a b : ℂᵈ, B a b = B b a :=
    hu.isSymmSndFDerivAt (by simp)
  have hB_eq : ∀ a b : ℂᵈ, iteratedFDeriv ℝ 2 u z ![a, b] = B a b := fun a b ↦ by
    simp [B, iteratedFDeriv_two_apply]
  rw [hB_eq, hB_eq]
  have hv_exp : v = ∑ j : Fin d, ((w j).re • stdBasis j + (w j).im • stdIBasis j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : w j = ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I := (Complex.re_add_im (w j)).symm
    conv_lhs => rw [h1, add_smul, mul_smul]
    simp only [Complex.coe_smul, stdIBasis, stdBasis]
  have hiv_exp : Complex.I • v =
      ∑ j : Fin d, ((-(w j).im) • stdBasis j + (w j).re • stdIBasis j) := by
    rw [show Complex.I • v = ∑ j : Fin d, (Complex.I * w j) • stdBasis j by
      dsimp only [v]; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : Complex.I * w j = ((-(w j).im : ℝ) : ℂ) + ((w j).re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [h1, add_smul, mul_smul]
    simp only [Complex.coe_smul, stdIBasis, stdBasis]
  have hBvv : B v v = ∑ j : Fin d, ∑ k : Fin d,
      ((w j).re * (w k).re * B (stdBasis j) (stdBasis k) +
       (w j).re * (w k).im * B (stdBasis j) (stdIBasis k) +
       (w j).im * (w k).re * B (stdIBasis j) (stdBasis k) +
       (w j).im * (w k).im * B (stdIBasis j) (stdIBasis k)) := by
    conv_lhs => rw [hv_exp]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_add, add_apply, map_smul,
      smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hBiviv : B (Complex.I • v) (Complex.I • v) = ∑ j : Fin d, ∑ k : Fin d,
      ((w j).im * (w k).im * B (stdBasis j) (stdBasis k) -
       (w j).im * (w k).re * B (stdBasis j) (stdIBasis k) -
       (w j).re * (w k).im * B (stdIBasis j) (stdBasis k) +
       (w j).re * (w k).re * B (stdIBasis j) (stdIBasis k)) := by
    conv_lhs => rw [hiv_exp]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_add, add_apply, map_smul,
      smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hBvv, hBiviv, ← Finset.sum_add_distrib]
  unfold leviForm
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MetaMathlibExt.complexHessian_apply]
  change 4 * (starRingEnd ℂ (w j) *
    (((B (stdBasis k) (stdBasis j) + B (stdIBasis k) (stdIBasis j) : ℝ) +
      ((B (stdBasis k) (stdIBasis j) - B (stdIBasis k) (stdBasis j) : ℝ) : ℂ) * Complex.I) / 4) *
    w k).re = _
  rw [hsymm (stdBasis k) (stdBasis j), hsymm (stdIBasis k) (stdIBasis j),
    hsymm (stdBasis k) (stdIBasis j), hsymm (stdIBasis k) (stdBasis j)]
  have hdiv : 4 * (starRingEnd ℂ (w j) *
      (((B (stdBasis j) (stdBasis k) + B (stdIBasis j) (stdIBasis k) : ℝ) +
        ((B (stdIBasis j) (stdBasis k) - B (stdBasis j) (stdIBasis k) : ℝ) : ℂ) * Complex.I) / 4) *
      w k).re =
      (starRingEnd ℂ (w j) *
      ((B (stdBasis j) (stdBasis k) + B (stdIBasis j) (stdIBasis k) : ℝ) +
        ((B (stdIBasis j) (stdBasis k) - B (stdBasis j) (stdIBasis k) : ℝ) : ℂ) * Complex.I) *
      w k).re := by
    have h4 : (4 : ℝ) = ((4 : ℂ)).re := by norm_num
    have hmul : (4 : ℂ) * (starRingEnd ℂ (w j) *
        (((B (stdBasis j) (stdBasis k) + B (stdIBasis j) (stdIBasis k) : ℝ) +
          ((B (stdIBasis j) (stdBasis k) - B (stdBasis j) (stdIBasis k) : ℝ) : ℂ) *
            Complex.I) / 4) * w k) =
        starRingEnd ℂ (w j) *
        ((B (stdBasis j) (stdBasis k) + B (stdIBasis j) (stdIBasis k) : ℝ) +
          ((B (stdIBasis j) (stdBasis k) - B (stdBasis j) (stdIBasis k) : ℝ) : ℂ) * Complex.I) *
        w k := by ring
    have hre := congrArg Complex.re hmul
    simpa [Complex.mul_re] using hre
  rw [hdiv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Every `C²` subharmonic function `g : ℂ → ℝ` has nonnegative Laplacian everywhere. -/
theorem laplacian_nonneg_of_isSubharmonic {g : ℂ → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_sub : IsSubharmonic g) (ζ₀ : ℂ) :
    0 ≤ Δ g ζ₀ := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := -(Δ g ζ₀)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hΔ_cont : Continuous (Δ g) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane g]
    have hc2 : Continuous (iteratedFDeriv ℝ 2 g) := hg_c2.continuous_iteratedFDeriv (by simp)
    exact (Continuous.eval_const hc2 ![1, 1]).add
      (Continuous.eval_const hc2 ![Complex.I, Complex.I])
  have hnhds : ∀ᶠ ζ in 𝓝 ζ₀, Δ g ζ < -δ / 2 :=
    hΔ_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr_pos, hr⟩ := hnhds
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  let p : ℂ → ℝ := diskPoissonExt g ζ₀ R
  let q : ℂ → ℝ := fun ζ ↦ (p ζ - g ζ) - (δ / 16) * (‖ζ - ζ₀‖ ^ 2 - R ^ 2)
  have hq_cont : ContinuousOn q (closedBall ζ₀ R) := by
    have hp := continuousOn_diskPoissonExt (c := ζ₀) hR_pos hg_c2.continuous.continuousOn
    have hnorm : Continuous (fun ζ : ℂ ↦ ‖ζ - ζ₀‖ ^ 2) := by fun_prop
    exact (hp.sub hg_c2.continuous.continuousOn).sub
      (continuousOn_const.mul (hnorm.continuousOn.sub continuousOn_const))
  obtain ⟨ζ₁, hζ₁_mem, hζ₁_max⟩ :=
    (isCompact_closedBall ζ₀ R).exists_isMaxOn ⟨ζ₀, mem_closedBall_self hR_pos.le⟩ hq_cont
  have hq_zero_sph : ∀ ζ ∈ sphere ζ₀ R, q ζ = 0 := by
    intro ζ hζ
    have hnot : ζ ∉ ball ζ₀ R := by
      rw [mem_ball_iff_norm, not_lt, mem_sphere_iff_norm.mp hζ]
    dsimp only [q, p]
    rw [diskPoissonExt_of_notMem_ball hnot, mem_sphere_iff_norm.mp hζ]
    ring
  have hq_center : 0 < q ζ₀ := by
    dsimp only [q, p]
    rw [diskPoissonExt_center hR_pos]
    have hsub : g ζ₀ ≤ Real.circleAverage g ζ₀ R := hg_sub.2 ζ₀ R hR_pos
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub]
    have hpos : 0 < (δ / 16) * R ^ 2 := by positivity
    linarith
  have hζ₁_ball : ζ₁ ∈ ball ζ₀ R := by
    by_contra hnot
    have hsph : ζ₁ ∈ sphere ζ₀ R := by
      rw [mem_sphere_iff_norm]
      rw [mem_closedBall_iff_norm] at hζ₁_mem
      rw [mem_ball_iff_norm, not_lt] at hnot
      exact le_antisymm hζ₁_mem hnot
    have hle : q ζ₀ ≤ q ζ₁ := hζ₁_max (mem_closedBall_self hR_pos.le)
    rw [hq_zero_sph ζ₁ hsph] at hle
    linarith
  have hq_max : IsLocalMax q ζ₁ := by
    have hev : ∀ᶠ ζ in 𝓝 ζ₁, ζ ∈ closedBall ζ₀ R :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hζ₁_ball) ball_subset_closedBall
    exact hev.mono fun ζ hζ ↦ hζ₁_max hζ
  have hp_harm := harmonicOnNhd_diskPoissonExt hR_pos hg_c2.continuous.continuousOn ζ₁ hζ₁_ball
  have hnorm_c2 : ContDiff ℝ 2 (fun ζ : ℂ ↦ ‖ζ - ζ₀‖ ^ 2 - R ^ 2) := by
    have heq : (fun ζ : ℂ ↦ ‖ζ - ζ₀‖ ^ 2 - R ^ 2) =
        fun ζ ↦ (Complex.reCLM ζ - ζ₀.re) ^ 2 + (Complex.imCLM ζ - ζ₀.im) ^ 2 - R ^ 2 := by
      ext ζ; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [heq]
    exact (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).sub contDiff_const
  have hq_c2 : ContDiffAt ℝ 2 q ζ₁ :=
    (hp_harm.1.of_le (by simp)).sub hg_c2.contDiffAt |>.sub
      (contDiffAt_const.mul hnorm_c2.contDiffAt)
  have hΔq_le : Δ q ζ₁ ≤ 0 := laplacian_le_zero_of_isLocalMax hq_c2 hq_max
  -- Compute `Δ q ζ₁ = 0 - Δ g ζ₁ - δ / 4 > δ / 4 > 0`
  have hΔq_eq : Δ q ζ₁ = -Δ g ζ₁ - δ / 4 := by
    have hΔsub : ∀ {f₁ f₂ : ℂ → ℝ}, ContDiffAt ℝ 2 f₁ ζ₁ → ContDiffAt ℝ 2 f₂ ζ₁ →
        Δ (fun ζ ↦ f₁ ζ - f₂ ζ) ζ₁ = Δ f₁ ζ₁ - Δ f₂ ζ₁ := by
      intro f₁ f₂ hf₁ hf₂
      rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane,
        laplacian_eq_iteratedFDeriv_complexPlane]
      have hdir : ∀ v : ℂ, iteratedFDeriv ℝ 2 (fun ζ ↦ f₁ ζ - f₂ ζ) ζ₁ ![v, v] =
          iteratedFDeriv ℝ 2 f₁ ζ₁ ![v, v] - iteratedFDeriv ℝ 2 f₂ ζ₁ ![v, v] := by
        intro v
        rw [← deriv_deriv_line_eq_iteratedFDeriv (hf₁.sub hf₂),
          ← deriv_deriv_line_eq_iteratedFDeriv hf₁, ← deriv_deriv_line_eq_iteratedFDeriv hf₂]
        have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ ζ₁ + t • v) 0 :=
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
        have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ f₁ (ζ₁ + t • v)) 0 :=
          (by simpa using hf₁ : ContDiffAt ℝ 2 f₁ (ζ₁ + (0 : ℝ) • v)).comp 0 hline
        have h2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ f₂ (ζ₁ + t • v)) 0 :=
          (by simpa using hf₂ : ContDiffAt ℝ 2 f₂ (ζ₁ + (0 : ℝ) • v)).comp 0 hline
        have hd1 : deriv (fun t : ℝ ↦ f₁ (ζ₁ + t • v) - f₂ (ζ₁ + t • v)) =ᶠ[𝓝 (0 : ℝ)]
            fun t ↦ deriv (fun s : ℝ ↦ f₁ (ζ₁ + s • v)) t -
              deriv (fun s : ℝ ↦ f₂ (ζ₁ + s • v)) t := by
          filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with t ht1 ht2
          exact deriv_fun_sub (ht1.differentiableAt (by norm_num))
            (ht2.differentiableAt (by norm_num))
        rw [hd1.deriv_eq]
        have hd1_diff : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ f₁ (ζ₁ + s • v))) 0 := by
          have heq : deriv (fun s : ℝ ↦ f₁ (ζ₁ + s • v)) =
              fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ f₁ (ζ₁ + s • v)) t 1 := by
            ext t; simp [fderiv_eq_smul_deriv]
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
            (h1.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        have hd2_diff : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ f₂ (ζ₁ + s • v))) 0 := by
          have heq : deriv (fun s : ℝ ↦ f₂ (ζ₁ + s • v)) =
              fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ f₂ (ζ₁ + s • v)) t 1 := by
            ext t; simp [fderiv_eq_smul_deriv]
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
            (h2.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        exact deriv_fun_sub hd1_diff hd2_diff
      dsimp only
      rw [hdir 1, hdir Complex.I]; ring
    have hΔsmul : ∀ (a : ℝ) {f : ℂ → ℝ}, ContDiffAt ℝ 2 f ζ₁ →
        Δ (fun ζ ↦ a * f ζ) ζ₁ = a * Δ f ζ₁ := by
      intro a f hf
      rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
      have hdir : ∀ v : ℂ, iteratedFDeriv ℝ 2 (fun ζ ↦ a * f ζ) ζ₁ ![v, v] =
          a * iteratedFDeriv ℝ 2 f ζ₁ ![v, v] := by
        intro v
        rw [← deriv_deriv_line_eq_iteratedFDeriv (contDiffAt_const.mul hf),
          ← deriv_deriv_line_eq_iteratedFDeriv hf]
        have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ ζ₁ + t • v) 0 :=
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
        have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ f (ζ₁ + t • v)) 0 :=
          (by simpa using hf : ContDiffAt ℝ 2 f (ζ₁ + (0 : ℝ) • v)).comp 0 hline
        have hd1 : deriv (fun t : ℝ ↦ a * f (ζ₁ + t • v)) =ᶠ[𝓝 (0 : ℝ)]
            fun t ↦ a * deriv (fun s : ℝ ↦ f (ζ₁ + s • v)) t := by
          filter_upwards [h1.eventually (by simp)] with t ht1
          exact deriv_const_mul a (ht1.differentiableAt (by norm_num))
        rw [hd1.deriv_eq]
        have hd1_diff : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ f (ζ₁ + s • v))) 0 := by
          have heq : deriv (fun s : ℝ ↦ f (ζ₁ + s • v)) =
              fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ f (ζ₁ + s • v)) t 1 := by
            ext t; simp [fderiv_eq_smul_deriv]
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
            (h1.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        exact deriv_const_mul a hd1_diff
      dsimp only
      rw [hdir 1, hdir Complex.I]; ring
    have hΔconst : Δ (fun _ : ℂ ↦ R ^ 2) ζ₁ = 0 := by
      rw [laplacian_eq_iteratedFDeriv_complexPlane]
      simp [← deriv_deriv_line_eq_iteratedFDeriv contDiffAt_const]
    have hnorm_only_c2 : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ ‖ζ - ζ₀‖ ^ 2) ζ₁ := by
      have heq : (fun ζ : ℂ ↦ ‖ζ - ζ₀‖ ^ 2) =
          fun ζ ↦ (Complex.reCLM ζ - ζ₀.re) ^ 2 + (Complex.imCLM ζ - ζ₀.im) ^ 2 := by
        ext ζ; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [heq]
      exact (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).contDiffAt
    dsimp only [q]
    have hp0 : Δ p ζ₁ = 0 := hp_harm.2.eq_of_nhds
    rw [hΔsub ((hp_harm.1.of_le (by simp)).sub hg_c2.contDiffAt)
        (contDiffAt_const.mul hnorm_c2.contDiffAt),
      hΔsub (hp_harm.1.of_le (by simp)) hg_c2.contDiffAt,
      hp0,
      hΔsmul (δ / 16) hnorm_c2.contDiffAt,
      hΔsub hnorm_only_c2 contDiffAt_const,
      laplacian_norm_sub_sq ζ₀ ζ₁, hΔconst]
    ring
  have hζ₁_lt : dist ζ₁ ζ₀ < r := by
    have h1 : dist ζ₁ ζ₀ < R := mem_ball.mp hζ₁_ball
    dsimp [R] at h1; linarith
  have hΔg_lt : Δ g ζ₁ < -δ / 2 := hr hζ₁_lt
  linarith

/-- Every `C²` plurisubharmonic function on `ℂᵈ` has nonnegative Levi form everywhere. -/
theorem leviForm_nonneg_of_contDiff_isPlurisubharmonic {u : ℂᵈ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_psh : IsPlurisubharmonic u) (z : ℂᵈ) (w : Fin d → ℂ) :
    0 ≤ leviForm u z w := by
  let v : ℂᵈ := ∑ j : Fin d, w j • stdBasis j
  have hline : ContDiff ℝ 2 (fun ζ : ℂ ↦ z + ζ • v) := by
    let L : ℂ →L[ℝ] ℂᵈ :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ
    have heq : (fun ζ : ℂ ↦ z + ζ • v) = fun ζ ↦ z + L ζ := by ext ζ; simp [L]
    rw [heq]; exact contDiff_const.add L.contDiff
  have h4 := leviForm_eq_laplacian_slice (z := z) hu_c2.contDiffAt w
  have hnn := laplacian_nonneg_of_isSubharmonic (hu_c2.comp hline) (hu_psh.2 z v) 0
  change 0 ≤ Δ (fun ζ : ℂ ↦ u (z + ζ • (∑ j : Fin d, w j • stdBasis j))) 0 at hnn
  linarith

/-- Smoothness of `z ↦ log (‖z‖² + a)` on `ℂᵈ` for `a > 0`. -/
lemma contDiff_log_norm_sq_add {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂᵈ ↦ Real.log (‖z‖ ^ 2 + a)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hpos : 0 < ‖z‖ ^ 2 + a := by positivity
  exact (Real.contDiffAt_log.mpr hpos.ne').comp z
    ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt

/-- **Exact Levi form lower bound for `log (‖z‖² + a)`:** for every `a > 0`, `z : ℂᵈ`, and
`w : Fin d → ℂ`,
`(a / (‖z‖² + a)²) * ∑ j, ‖w j‖² ≤ leviForm (fun z ↦ log (‖z‖² + a)) z w`. -/
theorem leviForm_log_norm_sq_add_ge {a : ℝ} (ha : 0 < a) (z : ℂᵈ) (w : Fin d → ℂ) :
    (a / (‖z‖ ^ 2 + a) ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
      leviForm (fun x : ℂᵈ ↦ Real.log (‖x‖ ^ 2 + a)) z w := by
  let g : ℂᵈ → ℝ := fun x ↦ Real.log (‖x‖ ^ 2 + a)
  have hg_c2 : ContDiff ℝ 2 g := (contDiff_log_norm_sq_add ha).of_le (by simp)
  let v : ℂᵈ := ∑ j : Fin d, w j • stdBasis j
  have hvj_eval : ∀ j : Fin d, v j = w j := fun j ↦ by
    dsimp only [v]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [stdBasis]
    · intro k _ hkj; simp [stdBasis, hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin d, ‖w j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hvj_eval j]
  have hline_dd : ∀ u : ℂᵈ,
      deriv (deriv (fun t : ℝ ↦ g (z + t • u))) 0 =
        (2 * ‖u‖ ^ 2 * (‖z‖ ^ 2 + a) - 4 * ((⟪z, u⟫_ℂ).re) ^ 2) / (‖z‖ ^ 2 + a) ^ 2 := by
    intro u
    let c₀ : ℝ := ‖z‖ ^ 2 + a
    let b : ℝ := (⟪z, u⟫_ℂ).re
    let B : ℝ := ‖u‖ ^ 2
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hpoly : ∀ t : ℝ, ‖z + t • u‖ ^ 2 + a = c₀ + 2 * b * t + B * t ^ 2 := by
      intro t
      have h1 : ‖z + t • u‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪z, t • u⟫_ℂ).re + ‖t • u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Complex.re_sum, PiLp.add_apply, PiLp.smul_apply,
          Complex.real_smul, Pi.star_apply, Complex.star_def]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have h2 : (⟪z, t • u⟫_ℂ).re = t * b := by
        rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have h3 : ‖t • u‖ ^ 2 = B * t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp [B]; ring
      rw [h1, h2, h3]; dsimp [c₀]; ring
    have hfn : (fun t : ℝ ↦ g (z + t • u)) = fun t ↦ Real.log (c₀ + 2 * b * t + B * t ^ 2) := by
      ext t; exact congrArg Real.log (hpoly t)
    rw [hfn]
    have hpos : ∀ t : ℝ, 0 < c₀ + 2 * b * t + B * t ^ 2 := fun t ↦ by
      rw [← hpoly t]; positivity
    have hd1 : deriv (fun t : ℝ ↦ Real.log (c₀ + 2 * b * t + B * t ^ 2)) =
        fun t ↦ (2 * b + 2 * B * t) / (c₀ + 2 * b * t + B * t ^ 2) := by
      ext t
      have hp : HasDerivAt (fun s : ℝ ↦ c₀ + 2 * b * s + B * s ^ 2) (2 * b + 2 * B * t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + 2 * b * s) (2 * b) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * b)).const_add c₀
        have h2 : HasDerivAt (fun s : ℝ ↦ B * s ^ 2) (2 * B * t) t := by
          have := ((hasDerivAt_pow 2 t).const_mul B)
          convert this using 1; ring
        exact h1.fun_add h2
      exact (hp.log (hpos t).ne').deriv
    rw [hd1]
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * b + 2 * B * s) (2 * B) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * B)).const_add (2 * b)
    have hden : HasDerivAt (fun s : ℝ ↦ c₀ + 2 * b * s + B * s ^ 2) (2 * b) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + 2 * b * s) (2 * b) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add c₀
      have h2 : HasDerivAt (fun s : ℝ ↦ B * s ^ 2) 0 0 := by
        have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul B)
        convert this using 1; ring
      simpa using h1.fun_add h2
    have hq := hnum.fun_div hden (by simpa using hc₀_pos.ne')
    rw [hq.deriv]
    simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    ring
  have h4 := leviForm_eq_laplacian_slice (z := z) hg_c2.contDiffAt w
  have hslice : Δ (fun ζ : ℂ ↦ g (z + ζ • v)) 0 =
      deriv (deriv (fun t : ℝ ↦ g (z + t • v))) 0 +
        deriv (deriv (fun t : ℝ ↦ g (z + t • (Complex.I • v)))) 0 := by
    have hu0 : ContDiffAt ℝ 2 g (z + (0 : ℂ) • v) := by simpa using hg_c2.contDiffAt
    rw [laplacian_slice_eq_iteratedFDeriv hu0]
    simp only [zero_smul, add_zero]
    rw [← deriv_deriv_line_eq_iteratedFDeriv hg_c2.contDiffAt,
      ← deriv_deriv_line_eq_iteratedFDeriv hg_c2.contDiffAt]
  rw [hslice, hline_dd v, hline_dd (Complex.I • v)] at h4
  have hIv_norm : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hI_inner : (⟪z, Complex.I • v⟫_ℂ).re = -(⟪z, v⟫_ℂ).im := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  rw [hIv_norm, hI_inner, neg_sq] at h4
  have hcs : ((⟪z, v⟫_ℂ).re) ^ 2 + ((⟪z, v⟫_ℂ).im) ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ((⟪z, v⟫_ℂ).re) ^ 2 + ((⟪z, v⟫_ℂ).im) ^ 2 = ‖⟪z, v⟫_ℂ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z v) 2
  have hnum_ge : 4 * (a * ‖v‖ ^ 2) ≤
      (2 * ‖v‖ ^ 2 * (‖z‖ ^ 2 + a) - 4 * ((⟪z, v⟫_ℂ).re) ^ 2) +
        (2 * ‖v‖ ^ 2 * (‖z‖ ^ 2 + a) - 4 * ((⟪z, v⟫_ℂ).im) ^ 2) := by
    linarith
  have hdiv_ge : 4 * ((a / (‖z‖ ^ 2 + a) ^ 2) * ‖v‖ ^ 2) ≤ 4 * leviForm g z w := by
    rw [h4, ← add_div]
    have hrew : 4 * ((a / (‖z‖ ^ 2 + a) ^ 2) * ‖v‖ ^ 2) =
        (4 * (a * ‖v‖ ^ 2)) / (‖z‖ ^ 2 + a) ^ 2 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_ge (sq_nonneg _)
  rw [← hv_sq]
  linarith

/-! ### 2. Real radial mollification of plurisubharmonic functions -/

/-- Real-valued radial mollification `mollifyReal ε u z = ∫ w, radMoll ε w * u (z - w)` on `ℂᵈ`. -/
noncomputable def mollifyReal (ε : ℝ) (u : ℂᵈ → ℝ) (z : ℂᵈ) : ℝ :=
  (mollify ε (fun w ↦ (u w : ℂ)) z).re

lemma mollifyReal_eq_integral {ε : ℝ} (hε : 0 < ε) {u : ℂᵈ → ℝ} (hu : Continuous u) (z : ℂᵈ) :
    mollifyReal ε u z = ∫ w : ℂᵈ, radMoll ε w * u (z - w) := by
  unfold mollifyReal
  rw [mollify_apply_sub]
  have hint : Integrable (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * (u (z - w) : ℂ)) volume := by
    have hcont : Continuous (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * (u (z - w) : ℂ)) :=
      (Complex.continuous_ofReal.comp (contDiff_radMoll ε).continuous).mul
        (Complex.continuous_ofReal.comp (hu.comp (continuous_const.sub continuous_id)))
    have hcs : HasCompactSupport (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * (u (z - w) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_radMoll hε).isCompact
        fun w hw ↦ by by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hcont.integrable_of_hasCompactSupport hcs
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  change ((radMoll ε w : ℂ) * (u (z - w) : ℂ)).re = radMoll ε w * u (z - w)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma contDiff_mollifyReal {ε : ℝ} (hε : 0 < ε) {u : ℂᵈ → ℝ} (hu : Continuous u) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyReal ε u) := by
  have hloc : LocallyIntegrable (fun w : ℂᵈ ↦ (u w : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hu).locallyIntegrable
  exact Complex.reCLM.contDiff.comp (contDiff_mollify hε hloc)

/-- Radial mollification of a continuous plurisubharmonic function is plurisubharmonic. -/
theorem isPlurisubharmonic_mollifyReal {ε : ℝ} (hε : 0 < ε) {u : ℂᵈ → ℝ}
    (hu : IsPlurisubharmonic u) :
    IsPlurisubharmonic (mollifyReal ε u) := by
  refine ⟨(contDiff_mollifyReal hε hu.1).continuous, fun z₀ v ↦ ?_⟩
  refine ⟨(contDiff_mollifyReal hε hu.1).continuous.comp (by fun_prop), fun c R hR ↦ ?_⟩
  dsimp only
  rw [mollifyReal_eq_integral hε hu.1]
  have hsub_pt : ∀ w : ℂᵈ,
      radMoll ε w * u (z₀ + c • v - w) ≤
        radMoll ε w * Real.circleAverage (fun ζ : ℂ ↦ u ((z₀ - w) + ζ • v)) c R := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (radMoll_nonneg hε w)
    have heq : z₀ + c • v - w = (z₀ - w) + c • v := by abel
    rw [heq]
    exact (hu.2 (z₀ - w) v).2 c R hR
  have hint_lhs : Integrable (fun w : ℂᵈ ↦ radMoll ε w * u (z₀ + c • v - w)) volume := by
    have hcont : Continuous (fun w : ℂᵈ ↦ radMoll ε w * u (z₀ + c • v - w)) :=
      (contDiff_radMoll ε).continuous.mul (hu.1.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun w : ℂᵈ ↦ radMoll ε w * u (z₀ + c • v - w)) :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_radMoll hε).isCompact
        fun w hw ↦ by by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Swap `∫ w` and `circleAverage` via Fubini on `ℂᵈ × [0, 2π]`
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hprod_int : Integrable
      (fun p : ℂᵈ × ℝ ↦ radMoll ε p.1 * u ((z₀ - p.1) + circleMap c R p.2 • v))
      (volume.prod μθ) := by
    have hcont : Continuous
        (fun p : ℂᵈ × ℝ ↦ radMoll ε p.1 * u ((z₀ - p.1) + circleMap c R p.2 • v)) :=
      ((contDiff_radMoll ε).continuous.comp continuous_fst).mul
        (hu.1.comp ((continuous_const.sub continuous_fst).add
          ((continuous_circleMap c R).comp continuous_snd |>.smul continuous_const)))
    let K : Set (ℂᵈ × ℝ) := closedBall (0 : ℂᵈ) ε ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := (isCompact_closedBall 0 ε).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
      (hM (0, 0) ⟨mem_closedBall_self hε.le, left_mem_Icc.mpr (by positivity)⟩)
    have hdom : Integrable (fun p : ℂᵈ × ℝ ↦
        (Set.indicator (closedBall (0 : ℂᵈ) ε) (fun _ ↦ M) p.1) * (1 : ℝ)) (volume.prod μθ) := by
      have h1 : Integrable (Set.indicator (closedBall (0 : ℂᵈ) ε) (fun _ : ℂᵈ ↦ M)) volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μθ :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact h1.mul_prod h2
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have hae_snd : ∀ᵐ θ ∂μθ, θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := ae_restrict_mem measurableSet_Ioc
    have hae_prod : ∀ᵐ p : ℂᵈ × ℝ ∂(volume.prod μθ), p.2 ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
      Measure.quasiMeasurePreserving_snd.ae hae_snd
    filter_upwards [hae_prod] with p hp
    by_cases hw : p.1 ∈ closedBall (0 : ℂᵈ) ε
    · rw [Set.indicator_of_mem hw, mul_one]
      exact hM p ⟨hw, ⟨hp.1.le, hp.2⟩⟩
    · rw [Set.indicator_of_notMem hw, zero_mul]
      have hge : ε ≤ ‖p.1‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hw)
      simp [radMoll_eq_zero_of_norm_ge hε hge]
  have hint_rhs : Integrable (fun w : ℂᵈ ↦
      radMoll ε w * Real.circleAverage (fun ζ : ℂ ↦ u ((z₀ - w) + ζ • v)) c R) volume := by
    have h1 := hprod_int.integral_prod_left.const_mul (2 * Real.pi)⁻¹
    refine h1.congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    change (2 * Real.pi)⁻¹ * ∫ θ, radMoll ε w * u (z₀ - w + circleMap c R θ • v) ∂μθ = _
    rw [MeasureTheory.integral_const_mul]
    ring
  calc ∫ w : ℂᵈ, radMoll ε w * u (z₀ + c • v - w)
      ≤ ∫ w : ℂᵈ, radMoll ε w * Real.circleAverage (fun ζ : ℂ ↦ u ((z₀ - w) + ζ • v)) c R :=
        MeasureTheory.integral_mono hint_lhs hint_rhs hsub_pt
    _ = (2 * Real.pi)⁻¹ *
          ∫ w : ℂᵈ, ∫ θ, radMoll ε w * u ((z₀ - w) + circleMap c R θ • v) ∂μθ := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        change _ = (2 * Real.pi)⁻¹ * ∫ θ, radMoll ε w * u (z₀ - w + circleMap c R θ • v) ∂μθ
        rw [MeasureTheory.integral_const_mul]; ring
    _ = (2 * Real.pi)⁻¹ *
          ∫ θ, (∫ w : ℂᵈ, radMoll ε w * u ((z₀ - w) + circleMap c R θ • v)) ∂μθ := by
        rw [MeasureTheory.integral_integral_swap hprod_int]
    _ = Real.circleAverage (fun ζ : ℂ ↦ mollifyReal ε u (z₀ + ζ • v)) c R := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        congr 1
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        dsimp only
        rw [mollifyReal_eq_integral hε hu.1]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only; congr 2; abel

/-! ### 3. Normal-family compactness for locally bounded entire sequences on `ℂᵈ` -/

/-- Cauchy Lipschitz bound on a closed ball for an entire function `F : ℂᵈ → ℂ`:
if `‖F w‖ ≤ B` on `closedBall 0 (R + 1)`, then `‖F z₁ - F z₂‖ ≤ B * ‖z₁ - z₂‖` on
`closedBall 0 R`. -/
lemma norm_sub_le_of_entire_bound {F : ℂᵈ → ℂ} (hF : Differentiable ℂ F) {R B : ℝ}
    (_hB : 0 ≤ B) (hbd : ∀ w : ℂᵈ, ‖w‖ ≤ R + 1 → ‖F w‖ ≤ B)
    {z₁ z₂ : ℂᵈ} (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖F z₁ - F z₂‖ ≤ B * ‖z₁ - z₂‖ := by
  by_cases heq : z₁ = z₂
  · subst heq; simp
  have hdist_pos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr heq
  let u : ℂᵈ := (‖z₁ - z₂‖ : ℂ)⁻¹ • (z₁ - z₂)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdist_pos,
      inv_mul_cancel₀ hdist_pos.ne']
  let g : ℂ → ℂ := fun ζ ↦ F (z₂ + ζ • u)
  have hg_diff : Differentiable ℂ g := by
    have hline : Differentiable ℂ (fun ζ : ℂ ↦ z₂ + ζ • u) :=
      (differentiable_const z₂).add (differentiable_id.smul_const u)
    exact hF.comp hline
  have hg_deriv_le : ∀ t ∈ Icc (0 : ℝ) ‖z₁ - z₂‖, ‖deriv (fun s : ℝ ↦ g s) t‖ ≤ B := by
    intro t ht
    have h1 : deriv (fun s : ℝ ↦ g s) t = deriv g (t : ℂ) := by
      have hd := (hg_diff (t : ℂ)).hasDerivAt.comp_ofReal
      exact hd.deriv
    rw [h1, ← div_one B]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      (hg_diff.differentiableOn.diffContOnCl) fun ζ hζ ↦ ?_
    have hζ_dist : ‖ζ - (t : ℂ)‖ = 1 := mem_sphere_iff_norm.mp hζ
    have hseg : ‖z₂ + (t : ℂ) • u‖ ≤ R := by
      have hconv : z₂ + (t : ℂ) • u =
          ((1 - t / ‖z₁ - z₂‖) : ℝ) • z₂ + (t / ‖z₁ - z₂‖) • z₁ := by
        have htu : (t : ℂ) • u = (t / ‖z₁ - z₂‖) • (z₁ - z₂) := by
          dsimp only [u]
          rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.coe_smul,
            div_eq_mul_inv]
        rw [htu]; module
      rw [hconv]
      have hθ_nn : 0 ≤ t / ‖z₁ - z₂‖ := div_nonneg ht.1 hdist_pos.le
      have hθ_le : t / ‖z₁ - z₂‖ ≤ 1 := (div_le_one hdist_pos).mpr ht.2
      calc ‖((1 - t / ‖z₁ - z₂‖) : ℝ) • z₂ + (t / ‖z₁ - z₂‖) • z₁‖
          ≤ ‖((1 - t / ‖z₁ - z₂‖) : ℝ) • z₂‖ + ‖(t / ‖z₁ - z₂‖) • z₁‖ := norm_add_le _ _
        _ = (1 - t / ‖z₁ - z₂‖) * ‖z₂‖ + (t / ‖z₁ - z₂‖) * ‖z₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg hθ_nn]
        _ ≤ (1 - t / ‖z₁ - z₂‖) * R + (t / ‖z₁ - z₂‖) * R := by nlinarith
        _ = R := by ring
    refine hbd (z₂ + ζ • u) ?_
    have htri : ‖z₂ + ζ • u‖ ≤ ‖z₂ + (t : ℂ) • u‖ + ‖(ζ - (t : ℂ)) • u‖ := by
      have heq2 : z₂ + ζ • u = (z₂ + (t : ℂ) • u) + (ζ - (t : ℂ)) • u := by
        rw [sub_smul]; abel
      rw [heq2]; exact norm_add_le _ _
    rw [norm_smul, hζ_dist, hu_norm, mul_one] at htri
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℝ ↦ g (s : ℂ)) (s := Icc (0 : ℝ) ‖z₁ - z₂‖)
    (fun s _ ↦ (hg_diff (s : ℂ)).hasDerivAt.comp_ofReal.differentiableAt)
    hg_deriv_le (convex_Icc _ _) (left_mem_Icc.mpr hdist_pos.le) (right_mem_Icc.mpr hdist_pos.le)
  have hg0 : g (0 : ℝ) = F z₂ := by simp [g]
  have hg1 : g (‖z₁ - z₂‖ : ℝ) = F z₁ := by
    dsimp only [g, u]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hdist_pos.ne'), one_smul,
      add_sub_cancel]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, abs_of_pos hdist_pos] at hmvt
  exact hmvt

/-- Elementary Cantor diagonalization extracting a subsequence of bounded complex sequences
converging at every index `m : ℕ`. -/
private lemma exists_subseq_tendsto_nat {a : ℕ → ℕ → ℂ}
    (hbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a m n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ m : ℕ, ∃ l : ℂ, Tendsto (fun k ↦ a m (φ k)) atTop (𝓝 l) := by
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ ∃ l : ℂ, Tendsto (fun k ↦ a m (ψ (τ k))) atTop (𝓝 l) := by
    intro m ψ _
    obtain ⟨C, hC⟩ := hbdd m
    have hmem : ∀ n : ℕ, a m (ψ n) ∈ closedBall (0 : ℂ) C := fun n ↦ by
      rw [mem_closedBall_zero_iff]; exact hC (ψ n)
    obtain ⟨l, _, τ, hτ_mono, hτ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hmem
    exact ⟨τ, hτ_mono, l, hτ_lim⟩
  let next : (m : ℕ) → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun m ⟨ψ, hψ⟩ ↦
      let τ := Classical.choose (hstep m ψ hψ)
      have hτ : StrictMono τ := (Classical.choose_spec (hstep m ψ hψ)).1
      ⟨ψ ∘ τ, hψ.comp hτ⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦ next m cur
  have hseq_lim : ∀ m : ℕ, ∃ l : ℂ, Tendsto (fun k ↦ a m ((seq (m + 1)).1 k)) atTop (𝓝 l) := by
    intro m
    exact (Classical.choose_spec (hstep m (seq m).1 (seq m).2)).2
  have hseq_sub : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ (seq m₂).1 = (seq m₁).1 ∘ σ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨σ, hσ_mono, hσ_eq⟩ := ih
      let τ := Classical.choose (hstep k (seq k).1 (seq k).2)
      have hτ_mono : StrictMono τ := (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).1
      refine ⟨σ ∘ τ, hσ_mono.comp hτ_mono, ?_⟩
      change (seq k).1 ∘ τ = (seq m₁).1 ∘ (σ ∘ τ)
      rw [hσ_eq]; rfl
  let φ : ℕ → ℕ := fun k ↦ (seq (k + 1)).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := hseq_sub (k + 1) (k + 2) (Nat.le_succ _)
    have h1 : φ (k + 1) = (seq (k + 1)).1 (σ (k + 1)) := by
      dsimp only [φ]; rw [hσ_eq]; rfl
    rw [h1]
    exact (seq (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ_mono.id_le (k + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  obtain ⟨l, hl⟩ := hseq_lim m
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨max N m, fun k hk ↦ ?_⟩
  have hkm : m + 1 ≤ k + 1 := by omega
  obtain ⟨σ, hσ_mono, hσ_eq⟩ := hseq_sub (m + 1) (k + 1) hkm
  have h1 : φ k = (seq (m + 1)).1 (σ k) := by
    dsimp only [φ]; rw [hσ_eq]; rfl
  rw [h1]
  exact hN (σ k) (le_trans (le_max_left N m) (le_trans hk (hσ_mono.id_le k)))

/-- **Montel normal-family compactness on `ℂᵈ`:** if `F : ℕ → ℂᵈ → ℂ` is a sequence of entire
functions that is uniformly bounded on every closed ball `closedBall 0 R`, then there exist a
strictly increasing subsequence `φ : ℕ → ℕ` and an entire function `G : ℂᵈ → ℂ` such that
`F (φ k) → G` uniformly on every closed ball `closedBall 0 R`. -/
theorem exists_subseq_tendsto_entire_of_locally_bounded {F : ℕ → ℂᵈ → ℂ}
    (hF_holo : ∀ n : ℕ, Differentiable ℂ (F n))
    (hF_bdd : ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ z : ℂᵈ, ‖z‖ ≤ R → ‖F n z‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (G : ℂᵈ → ℂ),
      StrictMono φ ∧ Differentiable ℂ G ∧
      ∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn (fun k ↦ F (φ k)) G atTop (closedBall (0 : ℂᵈ) R) := by
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq ℂᵈ
  have hbdd_pts : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖F n (seq m)‖ ≤ C := by
    intro m
    obtain ⟨B, _, hB⟩ := hF_bdd ‖seq m‖ (norm_nonneg _)
    exact ⟨B, fun n ↦ hB n (seq m) le_rfl⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := exists_subseq_tendsto_nat hbdd_pts
  -- Equicontinuity on every closed ball `closedBall 0 R`
  have hlip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∀ z₁ z₂ : ℂᵈ,
      ‖z₁‖ ≤ R → ‖z₂‖ ≤ R → ‖F n z₁ - F n z₂‖ ≤ L * ‖z₁ - z₂‖ := by
    intro R hR
    obtain ⟨B, hB_nn, hB⟩ := hF_bdd (R + 1) (by linarith)
    exact ⟨B, hB_nn, fun n z₁ z₂ hz₁ hz₂ ↦ norm_sub_le_of_entire_bound (hF_holo n) hB_nn
      (hB n) hz₁ hz₂⟩
  -- Pointwise Cauchy everywhere, hence convergent to a limit `G`
  have hcauchy_ball : ∀ (R : ℝ), 0 ≤ R → ∀ ε > 0, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      ∀ z : ℂᵈ, ‖z‖ ≤ R → ‖F (φ j) z - F (φ k) z‖ < ε := by
    intro R hR ε hε
    obtain ⟨L, hL_nn, hL⟩ := hlip (R + 1) (by linarith)
    let δ : ℝ := min 1 (ε / (3 * (L + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hcov : closedBall (0 : ℂᵈ) R ⊆ ⋃ m : ℕ, ball (seq m) δ := by
      intro z _
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hseq_dense z δ hδ_pos
      exact Set.mem_iUnion.mpr ⟨m, mem_ball.mpr hm⟩
    obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂᵈ) R).elim_finite_subcover
      (fun m : ℕ ↦ ball (seq m) δ) (fun _ ↦ isOpen_ball) hcov
    have hS_cauchy : ∀ m ∈ S, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
        ‖F (φ j) (seq m) - F (φ k) (seq m)‖ < ε / 3 := by
      intro m _
      obtain ⟨l, hl⟩ := hφ_conv m
      have hc := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := hc
      exact ⟨N, fun j k hj hk ↦ by simpa [dist_eq_norm] using hN j hj k hk⟩
    choose N_m hN_m using hS_cauchy
    let N : ℕ := S.sup fun m ↦ if hm : m ∈ S then N_m m hm else 0
    refine ⟨N, fun j k hj hk z hz ↦ ?_⟩
    have hz_mem : z ∈ ⋃ m ∈ S, ball (seq m) δ := hS (mem_closedBall_zero_iff.mpr hz)
    simp only [Set.mem_iUnion] at hz_mem
    obtain ⟨m, hmS, hm_ball⟩ := hz_mem
    have hzm : ‖z - seq m‖ < δ := mem_ball_iff_norm.mp hm_ball
    have hseqm_norm : ‖seq m‖ ≤ R + 1 := by
      have h1 : ‖seq m‖ ≤ ‖seq m - z‖ + ‖z‖ := by
        have := norm_add_le (seq m - z) z; simpa using this
      rw [norm_sub_rev] at h1
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith
    have hz_norm : ‖z‖ ≤ R + 1 := by linarith
    have hN_le : N_m m hmS ≤ N := by
      have h1 := Finset.le_sup (f := fun m ↦ if hm : m ∈ S then N_m m hm else 0) hmS
      simpa [hmS] using h1
    have h1 := hL (φ j) z (seq m) hz_norm hseqm_norm
    have h2 := hL (φ k) (seq m) z hseqm_norm hz_norm
    have h3 := hN_m m hmS j k (hN_le.trans hj) (hN_le.trans hk)
    have hLδ : L * ‖z - seq m‖ < ε / 3 := by
      have hδ2 : δ ≤ ε / (3 * (L + 1)) := min_le_right _ _
      have h1' : L * ‖z - seq m‖ ≤ L * δ := mul_le_mul_of_nonneg_left hzm.le hL_nn
      have h2' : L * δ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hδ2 hL_nn
      have h3' : L * (ε / (3 * (L + 1))) < ε / 3 := by
        have hpos : (0 : ℝ) < L + 1 := by linarith
        have heq : L * (ε / (3 * (L + 1))) = (ε / 3) * (L / (L + 1)) := by
          field_simp [hpos.ne']
        rw [heq]
        have hlt1 : L / (L + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
        nlinarith
      linarith
    have htri : ‖F (φ j) z - F (φ k) z‖ ≤
        ‖F (φ j) z - F (φ j) (seq m)‖ + ‖F (φ j) (seq m) - F (φ k) (seq m)‖ +
          ‖F (φ k) (seq m) - F (φ k) z‖ := by
      calc ‖F (φ j) z - F (φ k) z‖
          = ‖(F (φ j) z - F (φ j) (seq m)) + (F (φ j) (seq m) - F (φ k) (seq m)) +
              (F (φ k) (seq m) - F (φ k) z)‖ := by congr 1; ring
        _ ≤ ‖(F (φ j) z - F (φ j) (seq m)) + (F (φ j) (seq m) - F (φ k) (seq m))‖ +
              ‖F (φ k) (seq m) - F (φ k) z‖ := norm_add_le _ _
        _ ≤ ‖F (φ j) z - F (φ j) (seq m)‖ + ‖F (φ j) (seq m) - F (φ k) (seq m)‖ +
              ‖F (φ k) (seq m) - F (φ k) z‖ := by
            have h12 := norm_add_le (F (φ j) z - F (φ j) (seq m))
              (F (φ j) (seq m) - F (φ k) (seq m))
            linarith
    rw [norm_sub_rev (seq m) z] at h2
    linarith
  have hpt_conv : ∀ z : ℂᵈ, ∃ l : ℂ, Tendsto (fun k ↦ F (φ k) z) atTop (𝓝 l) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy_ball ‖z‖ (norm_nonneg z) ε hε
    exact ⟨N, fun j hj k hk ↦ by rw [dist_eq_norm]; exact hN j k hj hk z le_rfl⟩
  choose G hG_lim using hpt_conv
  have hunif : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun k ↦ F (φ k)) G atTop (closedBall (0 : ℂᵈ) R) := by
    intro R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_ball R hR (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk z hz ↦ ?_⟩
    have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hle : ‖G z - F (φ k) z‖ ≤ ε / 2 := by
      have htend : Tendsto (fun j ↦ ‖F (φ j) z - F (φ k) z‖) atTop (𝓝 ‖G z - F (φ k) z‖) :=
        ((hG_lim z).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend ?_
      rw [Filter.eventually_atTop]
      exact ⟨N, fun j hj ↦ (hN j k hj hk z hz_norm).le⟩
    rw [dist_eq_norm]
    linarith
  -- Continuity of `G` from uniform convergence on closed balls
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    have hcontOn : ContinuousOn G (closedBall (0 : ℂᵈ) (‖z‖ + 1)) :=
      (hunif (‖z‖ + 1) (by positivity)).continuousOn
        (Eventually.of_forall fun k ↦ (hF_holo (φ k)).continuous.continuousOn).frequently
    refine hcontOn.continuousAt ?_
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]; linarith : z ∈ ball (0 : ℂᵈ) (‖z‖ + 1))) ball_subset_closedBall
  -- `G = mollify 1 G` and `wirtingerZBar j G = 0`, hence `Differentiable ℂ G`
  have hG_moll : mollify 1 G = G := by
    ext z
    have hconv_m : Tendsto (fun k ↦ mollify 1 (F (φ k)) z) atTop (𝓝 (mollify 1 G z)) := by
      simp_rw [mollify_apply_sub]
      obtain ⟨M, hM⟩ := ((contDiff_radMoll (d := d) 1).continuous).bounded_above_of_compact_support
        (hasCompactSupport_radMoll one_pos)
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      obtain ⟨B, hB_nn, hB⟩ := hF_bdd (‖z‖ + 1) (by positivity)
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun w : ℂᵈ ↦ Set.indicator (closedBall (0 : ℂᵈ) 1) (fun _ ↦ M * B) w)
        (fun k ↦ ((Complex.continuous_ofReal.comp (contDiff_radMoll 1).continuous).mul
          ((hF_holo (φ k)).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)))
        (fun k ↦ Eventually.of_forall fun w ↦ ?_)
        (Eventually.of_forall fun w ↦ tendsto_const_nhds.mul (hG_lim (z - w)))
      by_cases hw : w ∈ closedBall (0 : ℂᵈ) 1
      · rw [Set.indicator_of_mem hw, norm_mul, Complex.norm_real]
        have hzw : ‖z - w‖ ≤ ‖z‖ + 1 := by
          have := norm_sub_le z w
          have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
          linarith
        exact mul_le_mul (hM w) (hB (φ k) (z - w) hzw) (norm_nonneg _) hM_nn
      · rw [Set.indicator_of_notMem hw]
        have hge : 1 ≤ ‖w‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hw)
        simp [radMoll_eq_zero_of_norm_ge one_pos hge]
    have heq_m : (fun k ↦ mollify 1 (F (φ k)) z) = fun k ↦ F (φ k) z := by
      ext k; exact congrFun (mollify_eq_self_of_differentiable (hF_holo (φ k)) one_pos) z
    rw [heq_m] at hconv_m
    exact tendsto_nhds_unique hconv_m (hG_lim z)
  have hG_holo : Differentiable ℂ G := by
    have hG_diffR : Differentiable ℝ G := by
      rw [← hG_moll]
      exact (contDiff_mollify one_pos hG_cont.locallyIntegrable).differentiable (by simp)
    intro z
    refine differentiableAt_complex_of_wirtingerZBar_eq_zero (hG_diffR z) fun j ↦ ?_
    rw [← hG_moll, wirtingerZBar_mollify one_pos hG_cont.locallyIntegrable j z]
    have hconv_w : Tendsto (fun k ↦
          ∫ w : ℂᵈ, wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w) * F (φ k) w)
        atTop (𝓝 (∫ w : ℂᵈ, wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w) * G w)) := by
      have hψ_cont : Continuous (fun w : ℂᵈ ↦
          wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w)) :=
        (HormanderDbar.continuous_wirtingerZBar
          ((Complex.ofRealCLM.contDiff.comp (contDiff_radMoll 1)).of_le (by simp)) j).comp
          (continuous_const.sub continuous_id)
      have hψ_van : ∀ w : ℂᵈ, 2 < ‖z - w‖ →
          wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w) = 0 := by
        intro w hw
        have hev : (fun u : ℂᵈ ↦ (radMoll 1 u : ℂ)) =ᶠ[𝓝 (z - w)] fun _ ↦ 0 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z - w‖ - 1))]
            with u hu
          have hd : ‖u - (z - w)‖ < ‖z - w‖ - 1 := mem_ball_iff_norm.mp hu
          have hge : 1 ≤ ‖u‖ := by
            have h1 := norm_sub_norm_le (z - w) u
            rw [norm_sub_rev (z - w) u] at h1; linarith
          simp [radMoll_eq_zero_of_norm_ge one_pos hge]
        have hfd0 : fderiv ℝ (fun u : ℂᵈ ↦ (radMoll 1 u : ℂ)) (z - w) = 0 := by
          rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        simp [wirtingerZBar, hfd0]
      have hψ_cs : HasCompactSupport (fun w : ℂᵈ ↦
          wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z 2) fun w hw ↦ by
          rw [mem_closedBall_iff_norm]
          by_contra hlt
          exact hw (hψ_van w (by rw [norm_sub_rev]; linarith))
      obtain ⟨M, hM⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      obtain ⟨B, hB_nn, hB⟩ := hF_bdd (‖z‖ + 2) (by positivity)
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun w : ℂᵈ ↦ Set.indicator (closedBall z 2) (fun _ ↦ M * B) w)
        (fun k ↦ (hψ_cont.mul (hF_holo (φ k)).continuous).aestronglyMeasurable)
        ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)))
        (fun k ↦ Eventually.of_forall fun w ↦ ?_)
        (Eventually.of_forall fun w ↦ tendsto_const_nhds.mul (hG_lim w))
      by_cases hw : w ∈ closedBall z 2
      · rw [Set.indicator_of_mem hw, norm_mul]
        have hw_norm : ‖w‖ ≤ ‖z‖ + 2 := by
          have h1 := mem_closedBall_iff_norm.mp hw
          have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
            have := norm_add_le (w - z) z; simpa using this
          linarith
        exact mul_le_mul (hM w) (hB (φ k) w hw_norm) (norm_nonneg _) hM_nn
      · rw [Set.indicator_of_notMem hw]
        have hgt : 2 < ‖z - w‖ := by
          rw [mem_closedBall_iff_norm, not_le] at hw; rwa [norm_sub_rev]
        simp [hψ_van w hgt]
    have hzero_k : ∀ k : ℕ,
        (∫ w : ℂᵈ, wirtingerZBar j (fun u ↦ (radMoll 1 u : ℂ)) (z - w) * F (φ k) w) = 0 := by
      intro k
      rw [← wirtingerZBar_mollify one_pos (hF_holo (φ k)).continuous.locallyIntegrable j z,
        mollify_eq_self_of_differentiable (hF_holo (φ k)) one_pos]
      have hfd := ((hF_holo (φ k) z).hasFDerivAt.restrictScalars ℝ).fderiv
      unfold wirtingerZBar stdIBasis
      rw [hfd]
      change ((fderiv ℂ (F (φ k)) z) (stdBasis j) +
          Complex.I * (fderiv ℂ (F (φ k)) z) (Complex.I • stdBasis j)) / 2 = 0
      rw [map_smul, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]
    simp_rw [hzero_k] at hconv_w
    exact tendsto_nhds_unique hconv_w tendsto_const_nhds
  exact ⟨φ, G, hφ_mono, hG_holo, hunif⟩

/-! ### 4. Entire `csinc` damping and Paley–Wiener support theorem on `ℂᵈ` -/

/-- Entire complex sinc function `csinc ζ = sin ζ / ζ` (with `csinc 0 = 1`),
defined via `dslope`. -/
noncomputable def csinc (ζ : ℂ) : ℂ :=
  dslope Complex.sin 0 ζ

lemma csinc_zero : csinc 0 = 1 := by
  unfold csinc
  rw [dslope_same, Complex.deriv_sin, Complex.cos_zero]

lemma csinc_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : csinc ζ = Complex.sin ζ / ζ := by
  unfold csinc
  rw [dslope_of_ne _ hζ, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

lemma differentiable_csinc : Differentiable ℂ csinc := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sin.differentiableOn

lemma norm_sin_le_exp_abs_im (ζ : ℂ) : ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-ζ * Complex.I)‖ = Real.exp ζ.im := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re]
  have h2 : ‖Complex.exp (ζ * Complex.I)‖ = Real.exp (-ζ.im) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re]
  have htri : ‖Complex.exp (-ζ * Complex.I) - Complex.exp (ζ * Complex.I)‖ ≤
      Real.exp ζ.im + Real.exp (-ζ.im) := by
    calc ‖Complex.exp (-ζ * Complex.I) - Complex.exp (ζ * Complex.I)‖
        ≤ ‖Complex.exp (-ζ * Complex.I)‖ + ‖Complex.exp (ζ * Complex.I)‖ := norm_sub_le _ _
      _ = Real.exp ζ.im + Real.exp (-ζ.im) := by rw [h1, h2]
  have hle1 : Real.exp ζ.im ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have hle2 : Real.exp (-ζ.im) ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

lemma norm_cos_le_exp_abs_im (ζ : ℂ) : ‖Complex.cos ζ‖ ≤ Real.exp |ζ.im| := by
  rw [Complex.cos]
  rw [norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (ζ * Complex.I)‖ = Real.exp (-ζ.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-ζ * Complex.I)‖ = Real.exp ζ.im := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have htri : ‖Complex.exp (ζ * Complex.I) + Complex.exp (-ζ * Complex.I)‖ ≤
      Real.exp (-ζ.im) + Real.exp ζ.im := by
    calc ‖Complex.exp (ζ * Complex.I) + Complex.exp (-ζ * Complex.I)‖
        ≤ ‖Complex.exp (ζ * Complex.I)‖ + ‖Complex.exp (-ζ * Complex.I)‖ := norm_add_le _ _
      _ = Real.exp (-ζ.im) + Real.exp ζ.im := by rw [h1, h2]
  have hle1 : Real.exp ζ.im ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have hle2 : Real.exp (-ζ.im) ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

/-- Uniform decay bound for `csinc` on `ℂ`: `‖csinc ζ‖ ≤ 6 * exp |ζ.im| / (1 + ‖ζ‖)`. -/
lemma norm_csinc_le (ζ : ℂ) : ‖csinc ζ‖ ≤ 6 * Real.exp |ζ.im| / (1 + ‖ζ‖) := by
  have h1p : 0 < 1 + ‖ζ‖ := by positivity
  by_cases hge : 1 ≤ ‖ζ‖
  · have hne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [csinc_of_ne_zero hne, norm_div]
    have h2 : 1 + ‖ζ‖ ≤ 2 * ‖ζ‖ := by linarith
    calc ‖Complex.sin ζ‖ / ‖ζ‖
        ≤ Real.exp |ζ.im| / ‖ζ‖ := div_le_div_of_nonneg_right (norm_sin_le_exp_abs_im ζ)
          (norm_nonneg ζ)
      _ ≤ 2 * Real.exp |ζ.im| / (1 + ‖ζ‖) := by
          rw [div_le_div_iff₀ (by linarith) h1p]
          nlinarith [Real.exp_pos |ζ.im|]
      _ ≤ 6 * Real.exp |ζ.im| / (1 + ‖ζ‖) := by
          refine div_le_div_of_nonneg_right ?_ h1p.le
          nlinarith [Real.exp_pos |ζ.im|]
  · push Not at hge
    have hcs_le : ‖csinc ζ‖ ≤ Real.exp 1 := by
      by_cases h0 : ζ = 0
      · subst h0; rw [csinc_zero, norm_one]; exact Real.one_le_exp zero_le_one
      · rw [csinc_of_ne_zero h0, norm_div]
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin)
          (s := closedBall (0 : ℂ) 1) (C := Real.exp 1)
          (fun w _ ↦ Complex.differentiable_sin w)
          (fun w hw ↦ by
            rw [Complex.deriv_sin]
            refine (norm_cos_le_exp_abs_im w).trans (Real.exp_le_exp.mpr ?_)
            exact (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.mp hw))
          (convex_closedBall 0 1) (mem_closedBall_self zero_le_one)
          (mem_closedBall_zero_iff.mpr hge.le)
        rw [Complex.sin_zero, sub_zero, sub_zero] at hmvt
        exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr hmvt
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp_ge1 : 1 ≤ Real.exp |ζ.im| := Real.one_le_exp (abs_nonneg _)
    rw [le_div_iff₀ h1p]
    nlinarith [norm_nonneg ζ]

/-- Multi-dimensional entire `csinc` damping factor `z ↦ ∏ j, (csinc (τ * z j)) ^ m`. -/
noncomputable def csincProd (τ : ℝ) (m : ℕ) (z : ℂᵈ) : ℂ :=
  ∏ j : Fin d, (csinc ((τ : ℂ) * z j)) ^ m

lemma csincProd_zero (τ : ℝ) (m : ℕ) : csincProd (d := d) τ m 0 = 1 := by
  simp [csincProd, csinc_zero]

lemma differentiable_csincProd (τ : ℝ) (m : ℕ) :
    Differentiable ℂ (csincProd (d := d) τ m) := by
  have hfactor : ∀ j : Fin d, Differentiable ℂ (fun w : ℂᵈ ↦ (csinc ((τ : ℂ) * w j)) ^ m) := by
    intro j
    have hproj : Differentiable ℂ (fun w : ℂᵈ ↦ w j) :=
      (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable
    exact (differentiable_csinc.comp ((differentiable_const (τ : ℂ)).mul hproj)).pow m
  have hgen : ∀ s : Finset (Fin d),
      Differentiable ℂ (fun w : ℂᵈ ↦ ∏ j ∈ s, (csinc ((τ : ℂ) * w j)) ^ m) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert a s ha ih =>
      have heq : (fun w : ℂᵈ ↦ ∏ j ∈ insert a s, (csinc ((τ : ℂ) * w j)) ^ m) =
          fun w ↦ (csinc ((τ : ℂ) * w a)) ^ m * ∏ j ∈ s, (csinc ((τ : ℂ) * w j)) ^ m := by
        ext w; exact Finset.prod_insert ha
      rw [heq]
      exact (hfactor a).mul ih
  exact hgen Finset.univ

/-- Rotation-invariant decay and exponential-type bound for `csincProd`:
for `d ≥ 1`, `τ > 0`, `m : ℕ`, there is `C > 0` depending only on `d, τ, m` such that
`‖csincProd τ m (mkComplexVec x y)‖ ≤ C * (1 + ‖x‖) ^ (-(m : ℤ)) * exp (τ * m * √d * ‖y‖)`. -/
lemma norm_csincProd_le (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝᵈ,
      ‖csincProd τ m (mkComplexVec x y)‖ ≤
        C * ((1 + ‖x‖) ^ m)⁻¹ * Real.exp (τ * (m : ℝ) * Real.sqrt d * ‖y‖) := by
  let a : ℝ := min 1 (τ / Real.sqrt d)
  have ha_pos : 0 < a := lt_min one_pos (by positivity)
  let C : ℝ := (6 : ℝ) ^ (d * m) * (a ^ m)⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x y ↦ ?_⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |x j|) hne
  have hmax_ge : ‖x‖ / Real.sqrt d ≤ |x j₀| := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) * |x j₀| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖x j‖ ^ 2
          ≤ ∑ _j : Fin d, |x j₀| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
        _ = (d : ℝ) * |x j₀| ^ 2 := by simp
    have h1 : ‖x‖ ≤ Real.sqrt ((d : ℝ) * |x j₀| ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)] at h1
    linarith
  have hden_ge : a * (1 + ‖x‖) ≤ 1 + ‖(τ : ℂ) * mkComplexVec x y j₀‖ := by
    have hre : τ * |x j₀| ≤ ‖(τ : ℂ) * mkComplexVec x y j₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      refine mul_le_mul_of_nonneg_left ?_ hτ.le
      have h := Complex.abs_re_le_norm (mkComplexVec x y j₀)
      simpa [mkComplexVec_apply] using h
    have ha1 : a ≤ 1 := min_le_left _ _
    have ha2 : a ≤ τ / Real.sqrt d := min_le_right _ _
    have hτx : a * ‖x‖ ≤ τ * |x j₀| := by
      calc a * ‖x‖ ≤ (τ / Real.sqrt d) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ha2 (norm_nonneg x)
        _ = τ * (‖x‖ / Real.sqrt d) := by ring
        _ ≤ τ * |x j₀| := mul_le_mul_of_nonneg_left hmax_ge hτ.le
    linarith
  have him_sum : ∑ j : Fin d, |y j| ≤ Real.sqrt d * ‖y‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |y j|)
    have h1 : (∑ _j : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
    have h2 : (∑ j : Fin d, |y j| ^ 2) = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
    simp only [one_mul, h1, h2, Real.sqrt_sq (norm_nonneg y)] at hcs
    exact hcs
  have hprod_le : ‖csincProd τ m (mkComplexVec x y)‖ ≤
      (∏ j : Fin d, (6 * Real.exp (τ * |y j|)) ^ m) *
        ((1 + ‖(τ : ℂ) * mkComplexVec x y j₀‖) ^ m)⁻¹ := by
    unfold csincProd
    rw [norm_prod]
    have hsplit : (∏ j : Fin d, ‖(csinc ((τ : ℂ) * mkComplexVec x y j)) ^ m‖) =
        (∏ j ∈ Finset.univ.erase j₀, ‖csinc ((τ : ℂ) * mkComplexVec x y j)‖ ^ m) *
          ‖csinc ((τ : ℂ) * mkComplexVec x y j₀)‖ ^ m := by
      simp_rw [norm_pow]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    have hsplit2 : (∏ j : Fin d, (6 * Real.exp (τ * |y j|)) ^ m) =
        (∏ j ∈ Finset.univ.erase j₀, (6 * Real.exp (τ * |y j|)) ^ m) *
          (6 * Real.exp (τ * |y j₀|)) ^ m :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)).symm
    rw [hsplit, hsplit2, mul_assoc]
    have hfac_j : ∀ j : Fin d,
        ‖csinc ((τ : ℂ) * mkComplexVec x y j)‖ ≤ 6 * Real.exp (τ * |y j|) := by
      intro j
      have h1 := norm_csinc_le ((τ : ℂ) * mkComplexVec x y j)
      have him : ((τ : ℂ) * mkComplexVec x y j).im = τ * y j := by
        simp [mkComplexVec_apply]
      rw [him, abs_mul, abs_of_pos hτ] at h1
      exact h1.trans (div_le_self (by positivity)
        (by linarith [norm_nonneg ((τ : ℂ) * mkComplexVec x y j)]))
    have hfac_j0 : ‖csinc ((τ : ℂ) * mkComplexVec x y j₀)‖ ^ m ≤
        (6 * Real.exp (τ * |y j₀|)) ^ m * ((1 + ‖(τ : ℂ) * mkComplexVec x y j₀‖) ^ m)⁻¹ := by
      have h1 := norm_csinc_le ((τ : ℂ) * mkComplexVec x y j₀)
      have him : ((τ : ℂ) * mkComplexVec x y j₀).im = τ * y j₀ := by
        simp [mkComplexVec_apply]
      rw [him, abs_mul, abs_of_pos hτ] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 m
      rwa [div_pow, div_eq_mul_inv] at h2
    have hprod_erase : (∏ j ∈ Finset.univ.erase j₀, ‖csinc ((τ : ℂ) * mkComplexVec x y j)‖ ^ m) ≤
        ∏ j ∈ Finset.univ.erase j₀, (6 * Real.exp (τ * |y j|)) ^ m := by
      gcongr with j _
      exact hfac_j j
    exact mul_le_mul hprod_erase hfac_j0 (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hprod_eval : (∏ j : Fin d, (6 * Real.exp (τ * |y j|)) ^ m) =
      (6 : ℝ) ^ (d * m) * Real.exp (τ * (m : ℝ) * ∑ j : Fin d, |y j|) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_sum]
    rw [mul_comm m d]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod_eval] at hprod_le
  have hinv_le : ((1 + ‖(τ : ℂ) * mkComplexVec x y j₀‖) ^ m)⁻¹ ≤
      (a ^ m)⁻¹ * ((1 + ‖x‖) ^ m)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hden_ge m)
  have hexp_le : Real.exp (τ * (m : ℝ) * ∑ j : Fin d, |y j|) ≤
      Real.exp (τ * (m : ℝ) * Real.sqrt d * ‖y‖) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left him_sum (by positivity : 0 ≤ τ * (m : ℝ))
    linarith
  calc ‖csincProd τ m (mkComplexVec x y)‖
      ≤ ((6 : ℝ) ^ (d * m) * Real.exp (τ * (m : ℝ) * ∑ j : Fin d, |y j|)) *
          ((a ^ m)⁻¹ * ((1 + ‖x‖) ^ m)⁻¹) :=
        hprod_le.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    _ = C * ((1 + ‖x‖) ^ m)⁻¹ * Real.exp (τ * (m : ℝ) * ∑ j : Fin d, |y j|) := by
        dsimp only [C]; ring
    _ ≤ C * ((1 + ‖x‖) ^ m)⁻¹ * Real.exp (τ * (m : ℝ) * Real.sqrt d * ‖y‖) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Householder reflection on `ℝᵈ` mapping a unit vector `e` to any unit vector `u`. -/
private noncomputable def householderEquiv {e u : ℝᵈ} (_he : ‖e‖ = 1) (_hu : ‖u‖ = 1) :
    ℝᵈ ≃ₗᵢ[ℝ] ℝᵈ :=
  if h : e = u then
    LinearIsometryEquiv.refl ℝ ℝᵈ
  else
    let w : ℝᵈ := ‖e - u‖⁻¹ • (e - u)
    have hne : ‖e - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hw : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)),
        inv_mul_cancel₀ hne]
    let R : ℝᵈ → ℝᵈ := fun x ↦ x - (2 * @inner ℝ ℝᵈ _ w x) • w
    have hR_inv : ∀ x : ℝᵈ, R (R x) = x := fun x ↦ by
      dsimp only [R]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
      module
    have hR_norm : ∀ x : ℝᵈ, ‖R x‖ = ‖x‖ := fun x ↦ by
      dsimp only [R]
      have hsq : ‖x - (2 * @inner ℝ ℝᵈ _ w x) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs,
          inner_smul_right, real_inner_comm x w]
        ring
      nlinarith [norm_nonneg (x - (2 * @inner ℝ ℝᵈ _ w x) • w), norm_nonneg x]
    { toFun := R
      invFun := R
      left_inv := hR_inv
      right_inv := hR_inv
      map_add' := fun x y ↦ by dsimp only [R]; rw [inner_add_right]; module
      map_smul' := fun r x ↦ by
        dsimp only [R, RingHom.id_apply]; rw [inner_smul_right]; module
      norm_map' := hR_norm }

private lemma householderEquiv_apply_self {e u : ℝᵈ} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    householderEquiv he hu e = u := by
  unfold householderEquiv
  split_ifs with h
  · exact h
  · dsimp only
    have hne : ‖e - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hdot : 2 * @inner ℝ ℝᵈ _ (e - u) e = ‖e - u‖ ^ 2 := by
      have h1 := norm_sub_sq_real e u
      rw [he, hu, one_pow] at h1
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow, real_inner_comm e u]
      linarith
    have hcoef : 2 * @inner ℝ ℝᵈ _ (‖e - u‖⁻¹ • (e - u)) e = ‖e - u‖ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have h1 : 2 * (‖e - u‖⁻¹ * @inner ℝ ℝᵈ _ (e - u) e) =
          ‖e - u‖⁻¹ * (2 * @inner ℝ ℝᵈ _ (e - u) e) := by ring
      rw [h1, hdot, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    change e - (2 * @inner ℝ ℝᵈ _ (‖e - u‖⁻¹ • (e - u)) e) • (‖e - u‖⁻¹ • (e - u)) = u
    rw [hcoef, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_sub_cancel]

/-- Product-of-1D dominating integrability: `(1 + ‖x‖)^{-(2 d)}` is integrable on `ℝᵈ`. -/
lemma integrable_inv_one_add_norm_pow_two_mul :
    Integrable (fun x : ℝᵈ ↦ ((1 + ‖x‖) ^ (2 * d))⁻¹) volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
  have hprod_int : Integrable (fun f : Fin d → ℝ ↦ ∏ i : Fin d, (1 + (f i) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      fun _ : Fin d ↦ integrable_inv_one_add_sq
  have hcont : Continuous (fun f : Fin d → ℝ ↦ ((1 + ‖e.symm f‖) ^ (2 * d))⁻¹) := by
    have hec : Continuous (fun f : Fin d → ℝ ↦ e.symm f) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    refine Continuous.inv₀ ?_ fun f ↦ pow_ne_zero _ (by positivity)
    exact (continuous_const.add hec.norm).pow _
  refine hprod_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun f ↦ ?_)
  dsimp only [Function.comp_apply]
  have hnn : 0 ≤ ((1 + ‖e.symm f‖) ^ (2 * d))⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : ∏ i : Fin d, (1 + (f i) ^ 2) ≤ (1 + ‖e.symm f‖) ^ (2 * d) := by
    have hpow : (1 + ‖e.symm f‖) ^ (2 * d) = ∏ _i : Fin d, (1 + ‖e.symm f‖) ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hpow]
    gcongr with i _
    have hcoord : |f i| ≤ ‖e.symm f‖ := by
      have h1 := PiLp.norm_apply_le (e.symm f) i
      simpa [e, Real.norm_eq_abs] using h1
    have hsq : (f i) ^ 2 ≤ ‖e.symm f‖ ^ 2 := by
      rw [← sq_abs (f i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    nlinarith [norm_nonneg (e.symm f)]
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) hle

/-- **1D Paley–Wiener contour shift:** if `h : ℂ → ℂ` is entire with
`‖h (s + i η)‖ ≤ C * (1 + s^2)⁻¹ * exp (R * |η|)` for all `s, η ∈ ℝ`, then for every `r > 0`
with `2 π r > R`, `∫ s : ℝ, exp (2 π i r s) * h s = 0`. -/
private lemma integral_exp_mul_entire_eq_zero_of_exp_type {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {C R r : ℝ} (hC : 0 ≤ C) (hR_lt : R < 2 * Real.pi * r)
    (hbd : ∀ s η : ℝ, ‖h ((s : ℂ) + (η : ℂ) * Complex.I)‖ ≤
      C * (1 + s ^ 2)⁻¹ * Real.exp (R * |η|)) :
    (∫ s : ℝ, Complex.exp (((2 * Real.pi * r * s : ℝ) : ℂ) * Complex.I) * h (s : ℂ)) = 0 := by
  let f : ℂ → ℂ := fun ζ ↦ Complex.exp ((2 * Real.pi * r : ℂ) * Complex.I * ζ) * h ζ
  have hf_diff : Differentiable ℂ f :=
    ((differentiable_const _).mul differentiable_id).cexp.mul hh
  have hf_norm_nn : ∀ (s η : ℝ), 0 ≤ η →
      ‖f ((s : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        C * (1 + s ^ 2)⁻¹ * Real.exp ((R - 2 * Real.pi * r) * η) := by
    intro s η hη
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hre : ((2 * Real.pi * r : ℂ) * Complex.I * ((s : ℂ) + (η : ℂ) * Complex.I)).re =
        -(2 * Real.pi * r * η) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have h1 := hbd s η
    rw [abs_of_nonneg hη] at h1
    calc Real.exp (-(2 * Real.pi * r * η)) * ‖h ((s : ℂ) + (η : ℂ) * Complex.I)‖
        ≤ Real.exp (-(2 * Real.pi * r * η)) * (C * (1 + s ^ 2)⁻¹ * Real.exp (R * η)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * (1 + s ^ 2)⁻¹ * (Real.exp (-(2 * Real.pi * r * η)) * Real.exp (R * η)) := by ring
      _ = C * (1 + s ^ 2)⁻¹ * Real.exp ((R - 2 * Real.pi * r) * η) := by
          rw [← Real.exp_add]; congr 2; ring
  have hf_int : ∀ η : ℝ, 0 ≤ η →
      Integrable (fun s : ℝ ↦ f ((s : ℂ) + (η : ℂ) * Complex.I)) volume := by
    intro η hη
    refine (integrable_inv_one_add_sq.const_mul
      (C * Real.exp ((R - 2 * Real.pi * r) * η))).mono'
      (hf_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have h1 := hf_norm_nn s η hη
    linarith
  have hshift : ∀ η : ℝ, 0 ≤ η →
      (∫ s : ℝ, f (s : ℂ)) = ∫ s : ℝ, f ((s : ℂ) + (η : ℂ) * Complex.I) := by
    intro η hη
    have hI0 : Tendsto (fun T : ℝ ↦ ∫ s in (-T)..T, f (s : ℂ)) atTop
        (𝓝 (∫ s : ℝ, f (s : ℂ))) := by
      have h0 : Integrable (fun s : ℝ ↦ f (s : ℂ)) volume := by
        simpa using hf_int 0 le_rfl
      exact intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
    have hIη : Tendsto (fun T : ℝ ↦ ∫ s in (-T)..T, f ((s : ℂ) + (η : ℂ) * Complex.I)) atTop
        (𝓝 (∫ s : ℝ, f ((s : ℂ) + (η : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral (hf_int η hη) tendsto_neg_atTop_atBot tendsto_id
    have hrect : ∀ T : ℝ,
        (∫ s in (-T)..T, f (s : ℂ)) - (∫ s in (-T)..T, f ((s : ℂ) + (η : ℂ) * Complex.I)) =
          Complex.I * (∫ y in (0 : ℝ)..η, f ((-T : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..η, f ((T : ℂ) + (y : ℂ) * Complex.I)) := by
      intro T
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        (-T : ℂ) ((T : ℂ) + (η : ℂ) * Complex.I) hf_diff.differentiableOn
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero,
        add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul,
        smul_eq_mul, Complex.ofReal_neg] at h0
      linear_combination h0
    have hvert : ∀ (sign : ℝ), |sign| = 1 →
        Tendsto (fun T : ℝ ↦ ∫ y in (0 : ℝ)..η, f (((sign * T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sign hsign
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd_T : ∀ T : ℝ, ‖∫ y in (0 : ℝ)..η,
            f (((sign * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (C * η) * (1 + T ^ 2)⁻¹ := by
        intro T
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun y : ℝ ↦ f (((sign * T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (a := 0) (b := η) (C := C * (1 + T ^ 2)⁻¹) fun y hy ↦ by
            rw [Set.uIoc_of_le hη] at hy
            have h2 := hf_norm_nn (sign * T) y hy.1.le
            have hsq : (sign * T) ^ 2 = T ^ 2 := by
              rw [mul_pow, ← sq_abs sign, hsign, one_pow, one_mul]
            rw [hsq] at h2
            have hexp : Real.exp ((R - 2 * Real.pi * r) * y) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.1.le)
            calc ‖f (((sign * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
                ≤ C * (1 + T ^ 2)⁻¹ * Real.exp ((R - 2 * Real.pi * r) * y) := h2
              _ ≤ C * (1 + T ^ 2)⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = C * (1 + T ^ 2)⁻¹ := mul_one _
        rw [sub_zero, abs_of_nonneg hη] at h1
        linarith
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_T ?_
      have hinv : Tendsto (fun T : ℝ ↦ (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
          (tendsto_pow_atTop two_ne_zero))
      simpa using hinv.const_mul (C * η)
    have hdiff_lim : Tendsto (fun T : ℝ ↦
        (∫ s in (-T)..T, f (s : ℂ)) - (∫ s in (-T)..T, f ((s : ℂ) + (η : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      have hrew : (fun T : ℝ ↦
          (∫ s in (-T)..T, f (s : ℂ)) - (∫ s in (-T)..T, f ((s : ℂ) + (η : ℂ) * Complex.I))) =
          fun T ↦
            Complex.I * (∫ y in (0 : ℝ)..η,
              f ((((-1 : ℝ) * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..η,
              f ((((1 : ℝ) * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        ext T; rw [hrect T]; simp
      rw [hrew]
      have h1 := (hvert (-1) (by norm_num)).const_mul Complex.I
      have h2 := (hvert 1 (by norm_num)).const_mul Complex.I
      simpa using h1.sub h2
    have hsub_zero := tendsto_nhds_unique (hI0.sub hIη) hdiff_lim
    exact sub_eq_zero.mp hsub_zero
  -- Let `η → +∞`: `‖∫ f(s) ds‖ ≤ C * (∫ (1+s²)^{-1}) * exp((R - 2πr) η) → 0`
  have hnorm_zero : ‖∫ s : ℝ, f (s : ℂ)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have hbd_η : ∀ η : ℝ, 0 ≤ η →
        ‖∫ s : ℝ, f (s : ℂ)‖ ≤
          (C * ∫ s : ℝ, (1 + s ^ 2)⁻¹) * Real.exp ((R - 2 * Real.pi * r) * η) := by
      intro η hη
      rw [hshift η hη]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have h1 := MeasureTheory.integral_mono (hf_int η hη).norm
        (integrable_inv_one_add_sq.const_mul (C * Real.exp ((R - 2 * Real.pi * r) * η)))
        fun s ↦ by
          have := hf_norm_nn s η hη
          linarith
      rw [MeasureTheory.integral_const_mul] at h1
      linarith
    have hlim : Tendsto (fun η : ℝ ↦
        (C * ∫ s : ℝ, (1 + s ^ 2)⁻¹) * Real.exp ((R - 2 * Real.pi * r) * η)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun η : ℝ ↦ Real.exp ((R - 2 * Real.pi * r) * η)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hneg : R - 2 * Real.pi * r < 0 := by linarith
        exact Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      simpa only [mul_zero] using hexp.const_mul (C * ∫ s : ℝ, (1 + s ^ 2)⁻¹)
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, hbd_η⟩)
  have hfz : (∫ s : ℝ, f (s : ℂ)) = 0 := norm_eq_zero.mp hnorm_zero
  rw [← hfz]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [f]
  congr 2
  push_cast; ring

/-- **Higher-dimensional Paley–Wiener support theorem on `ℂᵈ`:** if `G : ℂᵈ → ℂ` is entire
(`d ≥ 1`, `R ≥ 0`) and satisfies
`‖G (mkComplexVec x y)‖ ≤ C * ((1 + ‖x‖) ^ (2 * d))⁻¹ * exp (R * ‖y‖)` for all `x, y ∈ ℝᵈ`, then
`𝓕⁻ (G ∘ ofRealVec) t = 0` whenever `R / (2 * π) < ‖t‖`. -/
theorem fourierInv_eq_zero_of_norm_gt_of_entire_exp_type (hd : 1 ≤ d) {G : ℂᵈ → ℂ}
    (hG : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbd : ∀ x y : ℝᵈ,
      ‖G (mkComplexVec x y)‖ ≤ C * ((1 + ‖x‖) ^ (2 * d))⁻¹ * Real.exp (R * ‖y‖))
    {t : ℝᵈ} (ht : R / (2 * Real.pi) < ‖t‖) :
    𝓕⁻ (fun x : ℝᵈ ↦ G (ofRealVec x)) t = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hR_lt : R < 2 * Real.pi * ‖t‖ := by
    have h1 := (div_lt_iff₀ h2pi).mp ht
    linarith
  have ht_pos : 0 < ‖t‖ := lt_of_le_of_lt (div_nonneg hR h2pi.le) ht
  -- Rotate `e₀` to `‖t‖⁻¹ • t` via Householder reflection `A : ℝᵈ ≃ₗᵢ[ℝ] ℝᵈ`
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : ℝᵈ := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u : ℝᵈ := ‖t‖⁻¹ • t
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos, inv_mul_cancel₀ ht_pos.ne']
  let A : ℝᵈ ≃ₗᵢ[ℝ] ℝᵈ := householderEquiv he₀ hu
  have hAe₀ : A e₀ = u := householderEquiv_apply_self he₀ hu
  have hAt : A (‖t‖ • e₀) = t := by
    rw [map_smul, hAe₀]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  rw [← hAt, ← Real.fourierInv_comp_linearIsometry A (fun x : ℝᵈ ↦ G (ofRealVec x)) (‖t‖ • e₀)]
  -- Write `d = n + 1` to split off coordinate `0` via `piFinSuccAbove`
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨n, rfl⟩
  rw [Real.fourierInv_eq']
  -- Transport integral from `ℝ^{n+1}` to `ℝ × (Fin n → ℝ)`
  let eLp := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))
  let E : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) := eLp.trans eSplit
  have hE_mp : MeasurePreserving E volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun v ↦
    Complex.exp ((↑(2 * Real.pi * @inner ℝ _ _ v (‖t‖ • e₀)) : ℂ) * Complex.I) •
      G (ofRealVec (A v))
  change (∫ v : EuclideanSpace ℝ (Fin (n + 1)), Φ v) = 0
  rw [← hE_mp.symm.integral_comp E.symm.measurableEmbedding]
  have hΦ_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ Φ (E.symm p)) volume := by
    change Integrable (Φ ∘ E.symm) volume
    rw [hE_mp.symm.integrable_comp_emb E.symm.measurableEmbedding]
    have hcont : Continuous Φ := by
      have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Complex.exp ((↑(2 * Real.pi * @inner ℝ _ _ v (‖t‖ • e₀)) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      exact h1.smul (hG.continuous.comp (continuous_ofRealVec.comp A.continuous))
    refine (integrable_inv_one_add_norm_pow_two_mul.const_mul C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Φ]
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := hbd (A v) 0
    have hmk : mkComplexVec (A v) 0 = ofRealVec (A v) := by ext i; simp [mkComplexVec]
    rw [hmk, norm_zero, mul_zero, Real.exp_zero, mul_one, A.norm_map] at h1
    exact h1
  have hprod_eq : (∫ p : ℝ × (Fin n → ℝ), Φ (E.symm p)) =
      ∫ p : ℝ × (Fin n → ℝ), Φ (E.symm p) ∂(volume.prod volume) := rfl
  rw [hprod_eq, MeasureTheory.integral_prod_symm _ hΦ_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun y' ↦ ?_)
  -- For fixed `y' : Fin n → ℝ`, apply 1D Paley–Wiener along the `s`-line!
  let v₀ : EuclideanSpace ℝ (Fin (n + 1)) := E.symm (0, y')
  have hE_apply : ∀ (s : ℝ) (j : Fin (n + 1)),
      (E.symm (s, y')) j = Fin.insertNth (α := fun _ ↦ ℝ) 0 s y' j := fun _ _ ↦ rfl
  have hE_symm : ∀ s : ℝ, E.symm (s, y') = v₀ + s • e₀ := by
    intro s
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, hE_apply]
    refine Fin.cases ?_ ?_ j
    · simp [e₀, i₀]
    · intro k
      have hne : k.succ ≠ i₀ := by simp [i₀]
      have hsucc : k.succ = (0 : Fin (n + 1)).succAbove k := rfl
      rw [hsucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      simp [e₀, ← hsucc, hne]
  have hinner_s : ∀ s : ℝ, @inner ℝ _ _ (E.symm (s, y')) (‖t‖ • e₀) = ‖t‖ * s := by
    intro s
    rw [inner_smul_right]
    have hcoord : @inner ℝ _ _ (E.symm (s, y')) e₀ = s := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, e₀, PiLp.single_apply]
      have h1 : (∑ j : Fin (n + 1), (if j = i₀ then (1 : ℝ) else 0) * (E.symm (s, y')) j) =
          (E.symm (s, y')) i₀ := by
        simp [Finset.sum_ite_eq']
      rw [h1, hE_apply]
      change Fin.insertNth (α := fun _ ↦ ℝ) 0 s y' 0 = s
      exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) 0 s y'
    rw [hcoord]
  -- Define the complex 1D slice `h(ζ) = G(ofRealVec (A v₀) + ζ • ofRealVec (A e₀))`
  let h : ℂ → ℂ := fun ζ ↦ G (ofRealVec (A v₀) + ζ • ofRealVec (A e₀))
  have hh_diff : Differentiable ℂ h :=
    hG.comp ((differentiable_const _).add (differentiable_id.smul_const _))
  have hh_val : ∀ s η : ℝ,
      h ((s : ℂ) + (η : ℂ) * Complex.I) =
        G (mkComplexVec (A (E.symm (s, y'))) (η • A e₀)) := by
    intro s η
    dsimp only [h]
    congr 1
    rw [hE_symm s, map_add, map_smul]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkComplexVec_apply,
      ofRealVec_apply]
    push_cast; ring
  have hbd_h : ∀ s η : ℝ,
      ‖h ((s : ℂ) + (η : ℂ) * Complex.I)‖ ≤ C * (1 + s ^ 2)⁻¹ * Real.exp (R * |η|) := by
    intro s η
    rw [hh_val s η]
    have h1 := hbd (A (E.symm (s, y'))) (η • A e₀)
    rw [A.norm_map, norm_smul, Real.norm_eq_abs, A.norm_map, he₀, mul_one] at h1
    refine h1.trans ?_
    have hpow_ge : 1 + s ^ 2 ≤ (1 + ‖E.symm (s, y')‖) ^ (2 * (n + 1)) := by
      have hs_le : |s| ≤ ‖E.symm (s, y')‖ := by
        have h0 := PiLp.norm_apply_le (E.symm (s, y')) (0 : Fin (n + 1))
        simpa [hE_apply, Real.norm_eq_abs] using h0
      have hsq : s ^ 2 ≤ ‖E.symm (s, y')‖ ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_le 2
      have h2 : 1 + s ^ 2 ≤ (1 + ‖E.symm (s, y')‖) ^ 2 := by
        nlinarith [norm_nonneg (E.symm (s, y'))]
      have hge1 : (1 : ℝ) ≤ 1 + ‖E.symm (s, y')‖ := by linarith [norm_nonneg (E.symm (s, y'))]
      have hpow : (1 + ‖E.symm (s, y')‖) ^ 2 ≤ (1 + ‖E.symm (s, y')‖) ^ (2 * (n + 1)) :=
        pow_le_pow_right₀ hge1 (by omega)
      exact h2.trans hpow
    have hinv : ((1 + ‖E.symm (s, y')‖) ^ (2 * (n + 1)))⁻¹ ≤ (1 + s ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hpow_ge
    gcongr
  have h1d := integral_exp_mul_entire_eq_zero_of_exp_type hh_diff hC hR_lt hbd_h
  dsimp only [Pi.zero_apply]
  rw [← h1d]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Φ]
  rw [smul_eq_mul, hinner_s s]
  have hh_s : h (s : ℂ) = G (ofRealVec (A (E.symm (s, y')))) := by
    have h0 := hh_val s 0
    have hmk : mkComplexVec (A (E.symm (s, y'))) 0 =
        ofRealVec (A (E.symm (s, y'))) := by ext j; simp [mkComplexVec]
    simpa [hmk] using h0
  rw [hh_s]
  congr 2
  push_cast; ring

/-- **Paley–Wiener inversion package on `ℂᵈ`:** given an entire `G : ℂᵈ → ℂ` (`d ≥ 1`, `R ≥ 0`)
satisfying `‖G (mkComplexVec x y)‖ ≤ C * ((1 + ‖x‖) ^ (2 * d))⁻¹ * exp (R * ‖y‖)`, its inverse
Fourier transform `ψ := 𝓕⁻ (G ∘ ofRealVec)` is continuous, supported in `closedBall 0 (R / (2 π))`,
and satisfies `𝓕 ψ = G ∘ ofRealVec` everywhere on `ℝᵈ`. -/
theorem fourier_fourierInv_eq_of_entire_exp_type (hd : 1 ≤ d) {G : ℂᵈ → ℂ}
    (hG : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbd : ∀ x y : ℝᵈ,
      ‖G (mkComplexVec x y)‖ ≤ C * ((1 + ‖x‖) ^ (2 * d))⁻¹ * Real.exp (R * ‖y‖)) :
    let ψ : ℝᵈ → ℂ := 𝓕⁻ (fun x : ℝᵈ ↦ G (ofRealVec x))
    Continuous ψ ∧
    HasCompactSupport ψ ∧
    tsupport ψ ⊆ closedBall (0 : ℝᵈ) (R / (2 * Real.pi)) ∧
    𝓕 ψ = fun x : ℝᵈ ↦ G (ofRealVec x) := by
  intro ψ
  have hg_cont : Continuous (fun x : ℝᵈ ↦ G (ofRealVec x)) :=
    hG.continuous.comp continuous_ofRealVec
  have hg_int : Integrable (fun x : ℝᵈ ↦ G (ofRealVec x)) volume := by
    refine (integrable_inv_one_add_norm_pow_two_mul.const_mul C).mono'
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have h1 := hbd x 0
    have hmk : mkComplexVec x 0 = ofRealVec x := by ext i; simp [mkComplexVec]
    rw [hmk, norm_zero, mul_zero, Real.exp_zero, mul_one] at h1
    exact h1
  have hψ_cont : Continuous ψ :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      ((innerSL ℝ).continuous₂.neg) hg_int
  have hψ_van : ∀ t : ℝᵈ, R / (2 * Real.pi) < ‖t‖ → ψ t = 0 := fun t ht ↦
    fourierInv_eq_zero_of_norm_gt_of_entire_exp_type hd hG hC hR hbd ht
  have hψ_supp : tsupport ψ ⊆ closedBall (0 : ℝᵈ) (R / (2 * Real.pi)) :=
    closure_minimal (fun t ht ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      exact ht (hψ_van t (lt_of_not_ge hlt))) isClosed_closedBall
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R / (2 * Real.pi)))
      (subset_closure.trans hψ_supp)
  have hFg_int : Integrable (𝓕 (fun x : ℝᵈ ↦ G (ofRealVec x))) volume := by
    have heq : 𝓕 (fun x : ℝᵈ ↦ G (ofRealVec x)) = fun t : ℝᵈ ↦ ψ (-t) := by
      ext t
      change 𝓕 (fun x : ℝᵈ ↦ G (ofRealVec x)) t = 𝓕⁻ (fun x : ℝᵈ ↦ G (ofRealVec x)) (-t)
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    have hcont : Continuous (fun t : ℝᵈ ↦ ψ (-t)) := hψ_cont.comp continuous_neg
    have hcs : HasCompactSupport (fun t : ℝᵈ ↦ ψ (-t)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R / (2 * Real.pi)))
        fun t ht ↦ by
          rw [mem_closedBall_zero_iff]
          by_contra hlt
          have hgt : R / (2 * Real.pi) < ‖-t‖ := by rw [norm_neg]; exact lt_of_not_ge hlt
          exact ht (hψ_van (-t) hgt)
    exact hcont.integrable_of_hasCompactSupport hcs
  exact ⟨hψ_cont, hψ_cs, hψ_supp, hg_cont.fourier_fourierInv_eq hg_int hFg_int⟩

end MathlibExt.Analysis.Complex.HormanderPaleyWiener
