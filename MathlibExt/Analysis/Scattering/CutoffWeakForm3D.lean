/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D

/-!
# Cutoff weak form: the equation solved by `χ W`

Rung E2b-1 of the explicit resolvent bound `Λ(M)`. `CutoffTestIdentity3D.cutoff_test_identity`
tests the cut-off potential `χ W` against eigenfunctions only. Here the same integration by parts
is done for EVERY smooth test function `E`: if `(Δ + k²) W = -k² S` in the sense of distributions,
`S = 0` outside `closedBall 0 R`, `χ = 1` on `‖x‖ < r₁` (`R < r₁`), `χ = 0` on `‖x‖ > r₂`, and `W`
is bounded on `closedBall 0 r₂` and differentiable with bounded derivative on the shell, then

  `∫ χ W (Δ E + k² E) = -k² ∫ S E + ∫ ρ E`,  `ρ = 2 ∇χ · ∇W + W Δχ`.

With a potential `Q` bounded on `closedBall 0 r₂` this is the very weak equation

  `Δ (χ W) + k² (1 + Q) (χ W) = ρ - k² S + k² Q χ W`,

whose right-hand side is supported in `closedBall 0 r₂`, the form needed by Hähner's source
estimate (`HahnerSourceEstimateND`).

## Main results

* `cutoff_weak_identity`: the identity above for every smooth `E`.
* `cutoff_weak_equation`: the very weak equation with a bounded potential `Q`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CutoffWeakForm3D

open MeasureTheory Filter Topology Metric Set
open scoped Laplacian SchwartzMap
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D

/-- **Cutoff weak identity.** Under the hypotheses of `cutoff_test_identity`, for every smooth
`E` (no eigenfunction condition): `∫ χ W (Δ E + k² E) = -k² ∫ S E + ∫ ρ E`. -/
theorem cutoff_weak_identity {k : ℝ} {W S χ E : E3 → ℂ} {R r₁ r₂ CW CD : ℝ} (hRr : R < r₁)
    (hCD : 0 ≤ CD)
    (hdist : ∀ φ : 𝓢(E3, ℂ), ∫ x, W x * (Δ (φ : E3 → ℂ) x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ x, S x * φ x)
    (hS : ∀ x, R < ‖x‖ → S x = 0)
    (hWm : AEStronglyMeasurable W volume) (hWb : ∀ x, ‖x‖ ≤ r₂ → ‖W x‖ ≤ CW)
    (hWd : ∀ x, r₁ ≤ ‖x‖ → DifferentiableAt ℝ W x)
    (hDW : ∀ x, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ‖fderiv ℝ W x‖ ≤ CD)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ1 : ∀ x, ‖x‖ < r₁ → χ x = 1)
    (hχ0 : ∀ x, r₂ < ‖x‖ → χ x = 0)
    (hE : ContDiff ℝ (↑(⊤ : ℕ∞)) E) :
    ∫ x, χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x) =
      -((k : ℂ) ^ 2 * ∫ x, S x * E x) + ∫ x, cutoffCommutator χ W x * E x := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hE2 : ContDiff ℝ 2 E := hE.of_le (by simp)
  have hχ11 : ContDiff ℝ (1 + 1) χ := hχ2
  have hE11 : ContDiff ℝ (1 + 1) E := hE2
  -- the two open sets where `χ` is constant
  have hU1 : IsOpen (ball (0 : E3) r₁) := isOpen_ball
  have hχU1 : ∀ y ∈ ball (0 : E3) r₁, χ y = 1 := fun y hy => hχ1 y (by
    rwa [mem_ball_zero_iff] at hy)
  have hU2 : IsOpen {y : E3 | r₂ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hχU2 : ∀ y ∈ {y : E3 | r₂ < ‖y‖}, χ y = 0 := fun y hy => hχ0 y hy
  have hin : ∀ x : E3, ‖x‖ < r₁ → x ∈ ball (0 : E3) r₁ := fun x hx => by
    rwa [mem_ball_zero_iff]
  have hout : ∀ x : E3, r₂ < ‖x‖ → x ∈ {y : E3 | r₂ < ‖y‖} := fun x hx => hx
  -- continuity of the pieces of `χ` and `E`
  have hpχ : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ χ y (e3 i)) := fun i =>
    contDiff_fderiv_apply hχ11 _
  have hpE : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ E y (e3 i)) := fun i =>
    contDiff_fderiv_apply hE11 _
  have hcχ : Continuous χ := hχ.continuous
  have hcE : Continuous E := hE.continuous
  have hcDχ : Continuous (fderiv ℝ χ) := hχ2.continuous_fderiv two_ne_zero
  have hcpχ : ∀ i, Continuous (fun y => fderiv ℝ χ y (e3 i)) := fun i => (hpχ i).continuous
  have hcpE : ∀ i, Continuous (fun y => fderiv ℝ E y (e3 i)) := fun i => (hpE i).continuous
  have hcqχ : ∀ i, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x (e3 i)) :=
    fun i => ((hpχ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLχ : Δ χ = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x (e3 i) :=
    funext (laplacian_eq_sum_fderiv_apply hχ2)
  have hcLχ : Continuous (Δ χ) := by
    rw [hLχ]; fun_prop
  -- bounds on `closedBall 0 r₂`
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_closedBall hcχ r₂
  obtain ⟨CE, hCE0, hCE⟩ := exists_bound_closedBall hcE r₂
  have hcΨ : Continuous fun x => Δ E x + (k : ℂ) ^ 2 * E x :=
    (continuous_laplacian_of_contDiff hE2).add (continuous_const.mul hcE)
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := exists_bound_closedBall hcΨ r₂
  obtain ⟨C1, hC10, hC1⟩ := exists_bound_closedBall hcLχ r₂
  have hbpχ := fun i => exists_bound_closedBall (hcpχ i) r₂
  choose Cp hCp0 hCp using hbpχ
  have hbpE := fun i => exists_bound_closedBall (hcpE i) r₂
  choose Cq hCq0 hCq using hbpE
  have hbqχ := fun i => exists_bound_closedBall (hcqχ i) r₂
  choose Cr hCr0 hCr using hbqχ
  -- vanishing of the derivatives of `χ` off the shell
  have hDχ0 : ∀ x : E3, (‖x‖ < r₁ ∨ r₂ < ‖x‖) → fderiv ℝ χ x = 0 := fun x hx =>
    hx.elim (fun h => fderiv_eq_zero_of_isOpen hU1 hχU1 (hin x h))
      (fun h => fderiv_eq_zero_of_isOpen hU2 hχU2 (hout x h))
  have hD2χ0 : ∀ i (x : E3), (‖x‖ < r₁ ∨ r₂ < ‖x‖) →
      fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x = 0 := fun i x hx =>
    hx.elim (fun h => fderiv_fderiv_apply_eq_zero_of_isOpen hU1 hχU1 _ (hin x h))
      (fun h => fderiv_fderiv_apply_eq_zero_of_isOpen hU2 hχU2 _ (hout x h))
  have hLχ0 : ∀ x : E3, r₂ < ‖x‖ → Δ χ x = 0 := fun x hx =>
    laplacian_eq_zero_of_isOpen hχ2 hU2 hχU2 (hout x hx)
  have hWDm : ∀ v : E3, Measurable fun x => fderiv ℝ W x v := fun v =>
    measurable_fderiv_apply_const ℝ W v
  -- the integrands
  have hT1 : Integrable (fun x => χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x)) := by
    refine integrable_of_bound_closedBall
      ((hcχ.aestronglyMeasurable.mul hWm).mul hcΨ.aestronglyMeasurable) (r := r₂)
      (C := Cχ * CW * CΨ) (fun x hx => by rw [hχ0 x hx]; ring) (fun x hx => ?_)
    exact norm_mul_mul_le (hCχ x hx) (hWb x hx) (hCΨ x hx)
  have hT2 : ∀ i, Integrable (fun x => W x * fderiv ℝ χ x (e3 i) * fderiv ℝ E x (e3 i)) := by
    intro i
    refine integrable_of_bound_closedBall
      ((hWm.mul (hcpχ i).aestronglyMeasurable).mul (hcpE i).aestronglyMeasurable) (r := r₂)
      (C := CW * Cp i * Cq i) (fun x hx => by rw [hDχ0 x (Or.inr hx)]; simp) (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCp i x hx) (hCq i x hx)
  have hT3 : Integrable (fun x => W x * E x * Δ χ x) := by
    refine integrable_of_bound_closedBall
      ((hWm.mul hcE.aestronglyMeasurable).mul hcLχ.aestronglyMeasurable) (r := r₂)
      (C := CW * CE * C1) (fun x hx => by rw [hLχ0 x hx]; ring) (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCE x hx) (hC1 x hx)
  have hT4 : ∀ i, Integrable (fun x => fderiv ℝ χ x (e3 i) * fderiv ℝ W x (e3 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      (((hcpχ i).aestronglyMeasurable.mul (hWDm _).aestronglyMeasurable).mul
        hcE.aestronglyMeasurable) (r := r₂)
      (C := Cp i * CD * CE) (fun x hx => by rw [hDχ0 x (Or.inr hx)]; simp) (fun x hx => ?_)
    by_cases h1 : ‖x‖ < r₁
    · rw [hDχ0 x (Or.inl h1)]; simp only [zero_apply, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (hCp0 i) hCD) hCE0
    have hW1 : ‖fderiv ℝ W x (e3 i)‖ ≤ CD := by
      have := (fderiv ℝ W x).le_opNorm (e3 i)
      rw [OrthonormalBasis.norm_eq_one, mul_one] at this
      exact this.trans (hDW x (not_lt.mp h1) hx)
    exact norm_mul_mul_le (hCp i x hx) hW1 (hCE x hx)
  have hT5 : ∀ i, Integrable
      (fun x => W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x (e3 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      ((hWm.mul (hcqχ i).aestronglyMeasurable).mul hcE.aestronglyMeasurable) (r := r₂)
      (C := CW * Cr i * CE) (fun x hx => by rw [hD2χ0 i x (Or.inr hx)]; simp)
      (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCr i x hx) (hCE x hx)
  have hT6 : ∀ i, Integrable (fun x => W x * fderiv ℝ χ x (e3 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      ((hWm.mul (hcpχ i).aestronglyMeasurable).mul hcE.aestronglyMeasurable) (r := r₂)
      (C := CW * Cp i * CE) (fun x hx => by rw [hDχ0 x (Or.inr hx)]; simp) (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCp i x hx) (hCE x hx)
  -- `F_i = W ∂ᵢχ` is differentiable everywhere, with the product-rule derivative
  have hFloc : ∀ i (x : E3), ‖x‖ < r₁ →
      (fun y => W y * fderiv ℝ χ y (e3 i)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    intro i x hx
    filter_upwards [hU1.mem_nhds (hin x hx)] with y hy
    rw [fderiv_eq_zero_of_isOpen hU1 hχU1 hy]
    simp
  have hFdiff : ∀ i (x : E3), DifferentiableAt ℝ (fun y => W y * fderiv ℝ χ y (e3 i)) x := by
    intro i x
    by_cases hx : ‖x‖ < r₁
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (hFloc i x hx)
    · exact (hWd x (not_lt.mp hx)).mul ((hpχ i).differentiable one_ne_zero x)
  have hFd : ∀ i (x : E3), fderiv ℝ (fun y => W y * fderiv ℝ χ y (e3 i)) x (e3 i) =
      fderiv ℝ χ x (e3 i) * fderiv ℝ W x (e3 i) +
        W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x (e3 i) := by
    intro i x
    by_cases hx : ‖x‖ < r₁
    · rw [(hFloc i x hx).fderiv_eq, fderiv_eq_zero_of_isOpen hU1 hχU1 (hin x hx),
        fderiv_fderiv_apply_eq_zero_of_isOpen hU1 hχU1 _ (hin x hx)]
      simp
    · have H := (hWd x (not_lt.mp hx)).hasFDerivAt.fun_mul
        ((hpχ i).differentiable one_ne_zero x).hasFDerivAt
      rw [H.fderiv]
      simp
      ring
  -- integration by parts in each coordinate
  have hIBP : ∀ i, ∫ x, W x * fderiv ℝ χ x (e3 i) * fderiv ℝ E x (e3 i) =
      -((∫ x, fderiv ℝ χ x (e3 i) * fderiv ℝ W x (e3 i) * E x) +
        ∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 i)) x (e3 i) * E x) := by
    intro i
    have hf'g : Integrable
        (fun x => fderiv ℝ (fun y => W y * fderiv ℝ χ y (e3 i)) x (e3 i) * E x) := by
      refine ((hT4 i).add (hT5 i)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, hFd]
      ring
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => W y * fderiv ℝ χ y (e3 i)) (g := E) (v := e3 i) (μ := volume) hf'g (hT2 i)
      (hT6 i) (fun x _ => hFdiff i x) (fun x _ => (hE2.differentiable two_ne_zero) x)
    rw [h, ← integral_add (hT4 i) (hT5 i)]
    congr 2
    funext x
    rw [hFd]
    ring
  -- the Schwartz test function `χ E`
  have hcs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall (0 : E3) r₂)
    fun x hx => hχ0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have hφs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => χ x * E x) := hχ.mul hE
  have hφc : HasCompactSupport (fun x => χ x * E x) := hcs.mul_right
  obtain ⟨φ, hφdef⟩ : ∃ φ : 𝓢(E3, ℂ), φ = hφc.toSchwartzMap hφs := ⟨_, rfl⟩
  have hφ : (φ : E3 → ℂ) = fun x => χ x * E x := by rw [hφdef]; rfl
  have hd := hdist φ
  rw [hφ] at hd
  -- left side of the distributional identity
  have hLHS : ∫ x, W x * (Δ (fun y => χ y * E y) x + (k : ℂ) ^ 2 * (χ x * E x)) =
      (∫ x, χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x)) +
        2 * ((∫ x, W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0)) +
          (∫ x, W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1)) +
          ∫ x, W x * fderiv ℝ χ x (e3 2) * fderiv ℝ E x (e3 2)) +
        ∫ x, W x * E x * Δ χ x := by
    have hpt : (fun x => W x * (Δ (fun y => χ y * E y) x + (k : ℂ) ^ 2 * (χ x * E x))) =
        fun x => χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x) +
          2 * (W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0) +
            W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1) +
            W x * fderiv ℝ χ x (e3 2) * fderiv ℝ E x (e3 2)) + W x * E x * Δ χ x := by
      funext x
      rw [laplacian_mul hχ2 hE2, Fin.sum_univ_three]
      ring
    have i01 : Integrable (fun x => W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0) +
        W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1)) := (hT2 0).add (hT2 1)
    have i012 : Integrable (fun x => W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0) +
        W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1) +
        W x * fderiv ℝ χ x (e3 2) * fderiv ℝ E x (e3 2)) := i01.add (hT2 2)
    have iA : Integrable (fun x => χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x)) := hT1
    have iB : Integrable (fun x => 2 * (W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0) +
        W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1) +
        W x * fderiv ℝ χ x (e3 2) * fderiv ℝ E x (e3 2))) := i012.const_mul _
    have iAB : Integrable (fun x => χ x * W x * (Δ E x + (k : ℂ) ^ 2 * E x) +
        2 * (W x * fderiv ℝ χ x (e3 0) * fderiv ℝ E x (e3 0) +
        W x * fderiv ℝ χ x (e3 1) * fderiv ℝ E x (e3 1) +
        W x * fderiv ℝ χ x (e3 2) * fderiv ℝ E x (e3 2))) := iA.add iB
    rw [hpt, integral_add iAB hT3, integral_add iA iB, integral_const_mul,
      integral_add i01 (hT2 2), integral_add (hT2 0) (hT2 1)]
  -- the coordinate second derivatives of `χ` sum to `Δχ`
  have hT5sum : (∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 0)) x (e3 0) * E x) +
      (∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 1)) x (e3 1) * E x) +
      (∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 2)) x (e3 2) * E x) =
      ∫ x, W x * E x * Δ χ x := by
    have i01 : Integrable (fun x => W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 0)) x (e3 0) * E x +
        W x * fderiv ℝ (fun y => fderiv ℝ χ y (e3 1)) x (e3 1) * E x) := (hT5 0).add (hT5 1)
    rw [← integral_add (hT5 0) (hT5 1), ← integral_add i01 (hT5 2)]
    congr 1
    funext x
    rw [congrFun hLχ x, Fin.sum_univ_three]
    ring
  have hρ : ∫ x, cutoffCommutator χ W x * E x =
      2 * ((∫ x, fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) * E x) +
        (∫ x, fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) * E x) +
        ∫ x, fderiv ℝ χ x (e3 2) * fderiv ℝ W x (e3 2) * E x) +
      ∫ x, W x * E x * Δ χ x := by
    have hpt : (fun x => cutoffCommutator χ W x * E x) = fun x =>
        2 * (fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) * E x +
          fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) * E x +
          fderiv ℝ χ x (e3 2) * fderiv ℝ W x (e3 2) * E x) + W x * E x * Δ χ x := by
      funext x
      rw [cutoffCommutator, Fin.sum_univ_three]
      ring
    have i01 : Integrable (fun x => fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) * E x +
        fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) * E x) := (hT4 0).add (hT4 1)
    have i012 : Integrable (fun x => fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) * E x +
        fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) * E x +
        fderiv ℝ χ x (e3 2) * fderiv ℝ W x (e3 2) * E x) := i01.add (hT4 2)
    have iB : Integrable (fun x => 2 * (fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) * E x +
        fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) * E x +
        fderiv ℝ χ x (e3 2) * fderiv ℝ W x (e3 2) * E x)) := i012.const_mul _
    rw [hpt, integral_add iB hT3, integral_const_mul, integral_add i01 (hT4 2),
      integral_add (hT4 0) (hT4 1)]
  -- right side: `χ = 1` on the support of `S`
  have hRHS : ∫ x, S x * (χ x * E x) = ∫ x, S x * E x := by
    congr 1
    funext x
    by_cases hx : ‖x‖ ≤ R
    · rw [hχ1 x (lt_of_le_of_lt hx hRr), one_mul]
    · rw [hS x (lt_of_not_ge hx), zero_mul, zero_mul]
  rw [hLHS, hRHS, hIBP 0, hIBP 1, hIBP 2] at hd
  rw [hρ]
  linear_combination hd + 2 * hT5sum


/-- The commutator is a.e. strongly measurable. -/
theorem aestronglyMeasurable_cutoffCommutator {χ W : E3 → ℂ} (hχ2 : ContDiff ℝ 2 χ)
    (hWm : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (cutoffCommutator χ W) volume := by
  have hχ11 : ContDiff ℝ (1 + 1) χ := hχ2
  have h1 : ∀ i, AEStronglyMeasurable
      (fun x => fderiv ℝ χ x (e3 i) * fderiv ℝ W x (e3 i)) volume := fun i =>
    (contDiff_fderiv_apply hχ11 _).continuous.aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ W _).aestronglyMeasurable
  have hs : AEStronglyMeasurable
      (fun x => ∑ i, fderiv ℝ χ x (e3 i) * fderiv ℝ W x (e3 i)) volume := by
    simp only [Fin.sum_univ_three]
    exact ((h1 0).add (h1 1)).add (h1 2)
  exact (aestronglyMeasurable_const.mul hs).add
    (hWm.mul (continuous_laplacian_of_contDiff hχ2).aestronglyMeasurable)

/-- **Uniform bound on the commutator.** If `χ = 1` on `‖x‖ < r₁`, `χ = 0` on `‖x‖ > r₂`,
`‖W‖ ≤ CW` on `closedBall 0 r₂`, `‖DW‖ ≤ CD` on the shell, `‖Dχ‖ ≤ C₁` and `‖Δχ‖ ≤ C₂`, then
`‖ρ‖ ≤ 6 C₁ CD + CW C₂` everywhere. -/
theorem norm_cutoffCommutator_le_const {χ W : E3 → ℂ} {r₁ r₂ CW CD C₁ C₂ : ℝ}
    (hχ2 : ContDiff ℝ 2 χ) (hχ1 : ∀ x, ‖x‖ < r₁ → χ x = 1) (hχ0 : ∀ x, r₂ < ‖x‖ → χ x = 0)
    (hWb : ∀ x, ‖x‖ ≤ r₂ → ‖W x‖ ≤ CW) (hDW : ∀ x, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ‖fderiv ℝ W x‖ ≤ CD)
    (hCW : 0 ≤ CW) (hCD : 0 ≤ CD) (hC₁ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C₁) (hC₂ : ∀ x, ‖Δ χ x‖ ≤ C₂)
    (x : E3) : ‖cutoffCommutator χ W x‖ ≤ 6 * C₁ * CD + CW * C₂ := by
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hnn : 0 ≤ 6 * C₁ * CD + CW * C₂ := by positivity
  by_cases h1 : ‖x‖ < r₁
  · rw [cutoffCommutator_eq_zero_of_lt hχ2 W hχ1 h1, norm_zero]; exact hnn
  by_cases h2 : r₂ < ‖x‖
  · rw [cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 h2, norm_zero]; exact hnn
  have h1 : r₁ ≤ ‖x‖ := not_lt.mp h1
  have h2 : ‖x‖ ≤ r₂ := not_lt.mp h2
  refine (norm_cutoffCommutator_le χ W x).trans ?_
  have a := hC₁ x
  have b := hDW x h1 h2
  have c := hWb x h2
  have d := hC₂ x
  have e : ‖fderiv ℝ χ x‖ * ‖fderiv ℝ W x‖ ≤ C₁ * CD :=
    mul_le_mul a b (norm_nonneg _) hC₁0
  have f : ‖W x‖ * ‖Δ χ x‖ ≤ CW * C₂ := mul_le_mul c d (norm_nonneg _) hCW
  nlinarith

/-- **Very weak equation for the cut-off potential.** Under the hypotheses of
`cutoff_weak_identity`, with `S` integrable and a potential `Q` bounded on `closedBall 0 r₂`,
`v = χ W` solves `Δ v + k² (1 + Q) v = ρ - k² S + k² Q v` very weakly. -/
theorem cutoff_weak_equation {k : ℝ} {W S χ Q : E3 → ℂ} {R r₁ r₂ CW CD CQ : ℝ} (hRr : R < r₁)
    (hCD : 0 ≤ CD)
    (hdist : ∀ φ : 𝓢(E3, ℂ), ∫ x, W x * (Δ (φ : E3 → ℂ) x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ x, S x * φ x)
    (hS : ∀ x, R < ‖x‖ → S x = 0) (hSi : Integrable S volume)
    (hWm : AEStronglyMeasurable W volume) (hWb : ∀ x, ‖x‖ ≤ r₂ → ‖W x‖ ≤ CW)
    (hWd : ∀ x, r₁ ≤ ‖x‖ → DifferentiableAt ℝ W x)
    (hDW : ∀ x, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ‖fderiv ℝ W x‖ ≤ CD)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ1 : ∀ x, ‖x‖ < r₁ → χ x = 1)
    (hχ0 : ∀ x, r₂ < ‖x‖ → χ x = 0)
    (hQm : AEStronglyMeasurable Q volume) (hQb : ∀ x, ‖x‖ ≤ r₂ → ‖Q x‖ ≤ CQ)
    {φ : E3 → ℂ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    ∫ x, (χ x * W x) * (Δ φ x + (k : ℂ) ^ 2 * (1 + Q x) * φ x) =
      ∫ x, (cutoffCommutator χ W x - (k : ℂ) ^ 2 * S x + (k : ℂ) ^ 2 * Q x * (χ x * W x)) *
        φ x := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcχ : Continuous χ := hχ.continuous
  have hcφ : Continuous φ := hφ.continuous
  have hcΨ : Continuous fun x => Δ φ x + (k : ℂ) ^ 2 * φ x :=
    (continuous_laplacian_of_contDiff hφ2).add (continuous_const.mul hcφ)
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_closedBall hcχ r₂
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_closedBall hcφ r₂
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := exists_bound_closedBall hcΨ r₂
  obtain ⟨Cg, hCg⟩ := hcφ.bounded_above_of_compact_support hφc
  have hid := cutoff_weak_identity hRr hCD hdist hS hWm hWb hWd hDW hχ hχ1 hχ0 hφ
  -- integrability of the pieces
  have hA : Integrable (fun x => χ x * W x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) := by
    refine integrable_of_bound_closedBall
      ((hcχ.aestronglyMeasurable.mul hWm).mul hcΨ.aestronglyMeasurable) (r := r₂)
      (C := Cχ * CW * CΨ) (fun x hx => by rw [hχ0 x hx]; ring) (fun x hx => ?_)
    exact norm_mul_mul_le (hCχ x hx) (hWb x hx) (hCΨ x hx)
  have hB : Integrable (fun x => Q x * (χ x * W x) * φ x) := by
    refine integrable_of_bound_closedBall
      ((hQm.mul (hcχ.aestronglyMeasurable.mul hWm)).mul hcφ.aestronglyMeasurable) (r := r₂)
      (C := CQ * (Cχ * CW) * Cφ) (fun x hx => by rw [hχ0 x hx]; ring) (fun x hx => ?_)
    refine norm_mul_mul_le (hQb x hx) ?_ (hCφ x hx)
    rw [norm_mul]
    exact mul_le_mul (hCχ x hx) (hWb x hx) (norm_nonneg _) hCχ0
  have hSφ : Integrable (fun x => S x * φ x) := by
    refine (hSi.bdd_mul hcφ.aestronglyMeasurable (Eventually.of_forall hCg)).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    ring
  -- the commutator is bounded with support in the shell
  have hρm := aestronglyMeasurable_cutoffCommutator hχ2 hWm
  have hcDχ : Continuous fun x => fderiv ℝ χ x := hχ2.continuous_fderiv two_ne_zero
  have hcsχ : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall (0 : E3) r₂)
    fun x hx => hχ0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  obtain ⟨C₁, hC₁⟩ := hcDχ.bounded_above_of_compact_support (hcsχ.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := (continuous_laplacian_of_contDiff hχ2).bounded_above_of_compact_support
    (show HasCompactSupport (Δ χ) from HasCompactSupport.intro
      (isCompact_closedBall (0 : E3) (r₂ + 1)) fun x hx => by
        have hx' : r₂ < ‖x‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hx; linarith
        exact laplacian_eq_zero_of_isOpen hχ2 (isOpen_lt continuous_const continuous_norm)
          (c := 0) (fun y hy => hχ0 y hy) (show x ∈ {y : E3 | r₂ < ‖y‖} from hx'))
  have hρb := norm_cutoffCommutator_le_const hχ2 hχ1 hχ0
    (fun x hx => (hWb x hx).trans (le_max_left CW 0)) hDW (le_max_right CW 0) hCD hC₁ hC₂
  have hρφ : Integrable (fun x => cutoffCommutator χ W x * φ x) := by
    refine integrable_of_bound_closedBall (hρm.mul hcφ.aestronglyMeasurable) (r := r₂)
      (C := (6 * C₁ * CD + max CW 0 * C₂) * Cφ)
      (fun x hx => by rw [cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 hx, zero_mul])
      (fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul (hρb x) (hCφ x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hρb x))
  -- assemble
  have hL : (fun x => (χ x * W x) * (Δ φ x + (k : ℂ) ^ 2 * (1 + Q x) * φ x)) =
      fun x => χ x * W x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        (k : ℂ) ^ 2 * (Q x * (χ x * W x) * φ x) := by
    funext x; ring
  have hR' : (fun x => (cutoffCommutator χ W x - (k : ℂ) ^ 2 * S x +
      (k : ℂ) ^ 2 * Q x * (χ x * W x)) * φ x) =
      fun x => (cutoffCommutator χ W x * φ x - (k : ℂ) ^ 2 * (S x * φ x)) +
        (k : ℂ) ^ 2 * (Q x * (χ x * W x) * φ x) := by
    funext x; ring
  have e1 := integral_add (μ := volume)
    (f := fun x => cutoffCommutator χ W x * φ x - (k : ℂ) ^ 2 * (S x * φ x))
    (g := fun x => (k : ℂ) ^ 2 * (Q x * (χ x * W x) * φ x)) (hρφ.sub (hSφ.const_mul _))
    (hB.const_mul _)
  have e2 := integral_sub (μ := volume) (f := fun x => cutoffCommutator χ W x * φ x)
    (g := fun x => (k : ℂ) ^ 2 * (S x * φ x)) hρφ (hSφ.const_mul _)
  rw [hL, hR', integral_add hA (hB.const_mul _), hid, e1, e2]
  simp only [integral_const_mul]
  ring

end MathlibExt.Analysis.Scattering.CutoffWeakForm3D
