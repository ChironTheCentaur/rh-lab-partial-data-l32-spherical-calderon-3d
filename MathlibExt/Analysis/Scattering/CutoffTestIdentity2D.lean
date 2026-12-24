/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cutoff test identity in `ℝ²` with a general potential

Part of rung AB4-R3 (noisy 2D dual Runge), the 2D counterpart of `CutoffTestIdentity3D`. The
exact dual Runge lemma `RungeDensity2D.dualRunge2D` uses that the dual potential `W` vanishes
outside the disc. Under noisy data `W` is only small there, so the cut-off potential `χ W` solves
the same equation up to the commutator

  `ρ = 2 ∇χ · ∇W + W Δχ`,

which lives on the cutoff shell `r₁ ≤ ‖x‖ ≤ r₂`. One integration by parts moves the derivatives
from the test function onto `W`:

  `∫ χ W (ΔE + Q E) = -∫ S E + ∫ ρ E`

for every smooth `E`, whenever `∫ W (Δφ + Q φ) = -∫ S φ` for all smooth compactly supported `φ`,
`S = 0` outside `closedBall 0 R`, `χ = 1` on `ball 0 r₁` (`R < r₁`), `χ = 0` outside
`closedBall 0 r₂`, `Q` is essentially bounded, and `W` is bounded measurable on `closedBall 0 r₂`
and differentiable with bounded derivative on the shell.

Unlike the 3D file the potential `Q` is general (in the application `Q = k²(1 + 1_X η)`) and the
test function `E` need not be an eigenfunction. Everything here is generic (Mathlib only).

## Main results

* `laplacian_mul`: `Δ (f g) = f Δg + 2 Σᵢ ∂ᵢf ∂ᵢg + g Δf` (`C²` functions `ℝ² → ℂ`).
* `cutoffCommutator`, `cutoffCommutator_eq_zero_of_lt`, `cutoffCommutator_eq_zero_of_gt`,
  `norm_cutoffCommutator_le`: the commutator, its support in the shell, and its size
  `‖ρ‖ ≤ 4 ‖Dχ‖ ‖DW‖ + ‖W‖ ‖Δχ‖`.
* `cutoff_test_identity`: the test identity above.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CutoffTestIdentity2D

open MeasureTheory Filter Topology Metric Set
open scoped Laplacian

/-- `ℝ²` with its standard Euclidean structure. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The standard orthonormal basis of `ℝ²`. -/
abbrev e2 : OrthonormalBasis (Fin 2) ℝ E2 := EuclideanSpace.basisFun (Fin 2) ℝ

/-! ### The Laplacian of a product -/

theorem iteratedFDeriv_two_eq_fderiv_apply {f : E2 → ℂ} (hf : ContDiff ℝ 2 f) (x v : E2) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem laplacian_eq_sum_fderiv_apply {f : E2 → ℂ} (hf : ContDiff ℝ 2 f) (x : E2) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (e2 i)) x (e2 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e2]
  exact Finset.sum_congr rfl fun i _ => iteratedFDeriv_two_eq_fderiv_apply hf x _

theorem contDiff_fderiv_apply {f : E2 → ℂ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) (v : E2) :
    ContDiff ℝ n (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- **Laplacian of a product:** `Δ (f g) = f Δg + 2 Σᵢ ∂ᵢf ∂ᵢg + g Δf`. -/
theorem laplacian_mul {f g : E2 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E2) :
    Δ (fun y => f y * g y) x =
      f x * Δ g x + 2 * ∑ i, fderiv ℝ f x (e2 i) * fderiv ℝ g x (e2 i) + g x * Δ f x := by
  have hf1 : ContDiff ℝ (1 + 1) f := hf
  have hg1 : ContDiff ℝ (1 + 1) g := hg
  rw [laplacian_eq_sum_fderiv_apply (hf.mul hg), laplacian_eq_sum_fderiv_apply hf,
    laplacian_eq_sum_fderiv_apply hg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hpf : Differentiable ℝ (fun y => fderiv ℝ f y (e2 i)) :=
    (contDiff_fderiv_apply hf1 _).differentiable one_ne_zero
  have hpg : Differentiable ℝ (fun y => fderiv ℝ g y (e2 i)) :=
    (contDiff_fderiv_apply hg1 _).differentiable one_ne_zero
  have hfun : (fun y => fderiv ℝ (fun y => f y * g y) y (e2 i)) =
      fun y => f y * fderiv ℝ g y (e2 i) + g y * fderiv ℝ f y (e2 i) := by
    funext y
    rw [fderiv_fun_mul (hfd y) (hgd y)]
    simp
  have H := ((hfd x).hasFDerivAt.fun_mul (hpg x).hasFDerivAt).fun_add
    ((hgd x).hasFDerivAt.fun_mul (hpf x).hasFDerivAt)
  rw [hfun, H.fderiv]
  simp
  ring

theorem continuous_laplacian_of_contDiff {f : E2 → ℂ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have hf11 : ContDiff ℝ (1 + 1) f := hf
  have h : Δ f = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (e2 i)) x (e2 i) :=
    funext (laplacian_eq_sum_fderiv_apply hf)
  have hc : ∀ i, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e2 i)) x (e2 i)) :=
    fun i => ((contDiff_fderiv_apply hf11 _).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  rw [h]
  fun_prop

/-! ### Bounded functions supported in a ball, locally constant cutoffs -/

theorem integrable_of_bound_closedBall {F : E2 → ℂ} (hF : AEStronglyMeasurable F volume) {r C : ℝ}
    (h0 : ∀ x, r < ‖x‖ → F x = 0) (hb : ∀ x, ‖x‖ ≤ r → ‖F x‖ ≤ C) : Integrable F := by
  have hI : Integrable ((closedBall (0 : E2) r).indicator fun _ => C) volume :=
    (integrableOn_const (μ := volume) (s := closedBall (0 : E2) r)
      measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine hI.mono' hF (Eventually.of_forall fun x => ?_)
  by_cases hx : ‖x‖ ≤ r
  · rw [Set.indicator_of_mem (by simpa using hx)]; exact hb x hx
  · rw [h0 x (lt_of_not_ge hx), norm_zero]
    rw [Set.indicator_of_notMem (by simpa using hx)]

theorem norm_mul_mul_le {a b c : ℂ} {A B C : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) :
    ‖a * b * c‖ ≤ A * B * C := by
  have hA := (norm_nonneg a).trans ha
  have hB := (norm_nonneg b).trans hb
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hA) hc (norm_nonneg _) (mul_nonneg hA hB)

theorem exists_bound_closedBall {F : E2 → ℂ} (hF : Continuous F) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → ‖F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) r).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x (by simpa using hx)).trans (le_max_left _ _)⟩

theorem fderiv_eq_zero_of_isOpen {χ : E2 → ℂ} {U : Set E2} (hU : IsOpen U) {c : ℂ}
    (hχ : ∀ y ∈ U, χ y = c) {x : E2} (hx : x ∈ U) : fderiv ℝ χ x = 0 := by
  have h : χ =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hχ y hy
  rw [h.fderiv_eq]
  exact fderiv_const_apply c

theorem fderiv_fderiv_apply_eq_zero_of_isOpen {χ : E2 → ℂ} {U : Set E2} (hU : IsOpen U)
    {c : ℂ} (hχ : ∀ y ∈ U, χ y = c) (v : E2) {x : E2} (hx : x ∈ U) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) x = 0 := by
  have h : (fun y => fderiv ℝ χ y v) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [fderiv_eq_zero_of_isOpen hU hχ hy]
    rfl
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

theorem laplacian_eq_zero_of_isOpen {χ : E2 → ℂ} (hχ2 : ContDiff ℝ 2 χ) {U : Set E2}
    (hU : IsOpen U) {c : ℂ} (hχ : ∀ y ∈ U, χ y = c) {x : E2} (hx : x ∈ U) : Δ χ x = 0 := by
  rw [laplacian_eq_sum_fderiv_apply hχ2]
  exact Finset.sum_eq_zero fun i _ => by
    rw [fderiv_fderiv_apply_eq_zero_of_isOpen hU hχ _ hx]
    rfl

/-! ### The cutoff commutator -/

/-- The cutoff commutator `ρ = 2 ∇χ · ∇W + W Δχ`. -/
def cutoffCommutator (χ W : E2 → ℂ) (x : E2) : ℂ :=
  2 * ∑ i, fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i) + W x * Δ χ x

theorem cutoffCommutator_eq_zero_of_isOpen {χ : E2 → ℂ} (hχ2 : ContDiff ℝ 2 χ) (W : E2 → ℂ)
    {U : Set E2} (hU : IsOpen U) {c : ℂ} (hχ : ∀ y ∈ U, χ y = c) {x : E2} (hx : x ∈ U) :
    cutoffCommutator χ W x = 0 := by
  simp [cutoffCommutator, fderiv_eq_zero_of_isOpen hU hχ hx,
    laplacian_eq_zero_of_isOpen hχ2 hU hχ hx]

/-- The commutator vanishes where the cutoff is identically `1`. -/
theorem cutoffCommutator_eq_zero_of_lt {χ : E2 → ℂ} (hχ2 : ContDiff ℝ 2 χ) (W : E2 → ℂ)
    {r₁ : ℝ} (hχ1 : ∀ x, ‖x‖ < r₁ → χ x = 1) {x : E2} (hx : ‖x‖ < r₁) :
    cutoffCommutator χ W x = 0 :=
  cutoffCommutator_eq_zero_of_isOpen hχ2 W (U := ball (0 : E2) r₁) isOpen_ball (c := 1)
    (fun y hy => hχ1 y (by rwa [mem_ball_zero_iff] at hy)) (by rwa [mem_ball_zero_iff])

/-- The commutator vanishes where the cutoff is identically `0`. -/
theorem cutoffCommutator_eq_zero_of_gt {χ : E2 → ℂ} (hχ2 : ContDiff ℝ 2 χ) (W : E2 → ℂ)
    {r₂ : ℝ} (hχ0 : ∀ x, r₂ < ‖x‖ → χ x = 0) {x : E2} (hx : r₂ < ‖x‖) :
    cutoffCommutator χ W x = 0 :=
  cutoffCommutator_eq_zero_of_isOpen hχ2 W (isOpen_lt continuous_const continuous_norm) (c := 0)
    (fun y hy => hχ0 y hy) (show x ∈ {y : E2 | r₂ < ‖y‖} from hx)

/-- **Size of the commutator:** `‖ρ(x)‖ ≤ 4 ‖Dχ(x)‖ ‖DW(x)‖ + ‖W(x)‖ ‖Δχ(x)‖`. -/
theorem norm_cutoffCommutator_le (χ W : E2 → ℂ) (x : E2) :
    ‖cutoffCommutator χ W x‖ ≤ 4 * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ W x‖ + ‖W x‖ * ‖Δ χ x‖ := by
  have hterm : ∀ i, ‖fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i)‖ ≤
      ‖fderiv ℝ χ x‖ * ‖fderiv ℝ W x‖ := fun i => by
    rw [norm_mul]
    have h1 := (fderiv ℝ χ x).le_opNorm (e2 i)
    have h2 := (fderiv ℝ W x).le_opNorm (e2 i)
    rw [OrthonormalBasis.norm_eq_one, mul_one] at h1 h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hsum : ‖∑ i, fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i)‖ ≤
      2 * (‖fderiv ℝ χ x‖ * ‖fderiv ℝ W x‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hterm 0, hterm 1]
  unfold cutoffCommutator
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [hsum]

/-! ### The test identity -/

/-- **Cutoff test identity (2D, general potential).** Let `∫ W (Δφ + Q φ) = -∫ S φ` for every
smooth compactly supported `φ`, `S = 0` outside `closedBall 0 R`, `Q` essentially bounded, `χ`
smooth with `χ = 1` on `‖x‖ < r₁` (`R < r₁`) and `χ = 0` on `‖x‖ > r₂`, `W` bounded measurable on
`closedBall 0 r₂` and differentiable with bounded derivative on the shell `r₁ ≤ ‖x‖ ≤ r₂`. Then
for every smooth `E`, `∫ χ W (ΔE + Q E) = -∫ S E + ∫ ρ E` with
`ρ = cutoffCommutator χ W = 2 ∇χ · ∇W + W Δχ`. -/
theorem cutoff_test_identity {W S Q χ E : E2 → ℂ} {R r₁ r₂ CW CD CQ : ℝ} (hRr : R < r₁)
    (hCD : 0 ≤ CD)
    (hdist : ∀ φ : E2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, W x * (Δ φ x + Q x * φ x) = -∫ x, S x * φ x)
    (hS : ∀ x, R < ‖x‖ → S x = 0)
    (hWm : AEStronglyMeasurable W volume) (hWb : ∀ x, ‖x‖ ≤ r₂ → ‖W x‖ ≤ CW)
    (hQm : AEStronglyMeasurable Q volume) (hQb : ∀ᵐ x, ‖Q x‖ ≤ CQ)
    (hWd : ∀ x, r₁ ≤ ‖x‖ → DifferentiableAt ℝ W x)
    (hDW : ∀ x, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ‖fderiv ℝ W x‖ ≤ CD)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ1 : ∀ x, ‖x‖ < r₁ → χ x = 1)
    (hχ0 : ∀ x, r₂ < ‖x‖ → χ x = 0) (hE : ContDiff ℝ (⊤ : ℕ∞) E) :
    ∫ x, χ x * W x * (Δ E x + Q x * E x) =
      -(∫ x, S x * E x) + ∫ x, cutoffCommutator χ W x * E x := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hE2 : ContDiff ℝ 2 E := hE.of_le (by simp)
  have hχ11 : ContDiff ℝ (1 + 1) χ := hχ2
  have hE11 : ContDiff ℝ (1 + 1) E := hE2
  -- the two open sets where `χ` is constant
  have hU1 : IsOpen (ball (0 : E2) r₁) := isOpen_ball
  have hχU1 : ∀ y ∈ ball (0 : E2) r₁, χ y = 1 := fun y hy => hχ1 y (by
    rwa [mem_ball_zero_iff] at hy)
  have hU2 : IsOpen {y : E2 | r₂ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hχU2 : ∀ y ∈ {y : E2 | r₂ < ‖y‖}, χ y = 0 := fun y hy => hχ0 y hy
  have hin : ∀ x : E2, ‖x‖ < r₁ → x ∈ ball (0 : E2) r₁ := fun x hx => by
    rwa [mem_ball_zero_iff]
  have hout : ∀ x : E2, r₂ < ‖x‖ → x ∈ {y : E2 | r₂ < ‖y‖} := fun x hx => hx
  -- continuity of the pieces of `χ` and `E`
  have hpχ : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ χ y (e2 i)) := fun i =>
    contDiff_fderiv_apply hχ11 _
  have hpE : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ E y (e2 i)) := fun i =>
    contDiff_fderiv_apply hE11 _
  have hcχ : Continuous χ := hχ.continuous
  have hcE : Continuous E := hE.continuous
  have hcLE : Continuous (Δ E) := continuous_laplacian_of_contDiff hE2
  have hcpχ : ∀ i, Continuous (fun y => fderiv ℝ χ y (e2 i)) := fun i => (hpχ i).continuous
  have hcpE : ∀ i, Continuous (fun y => fderiv ℝ E y (e2 i)) := fun i => (hpE i).continuous
  have hcqχ : ∀ i, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x (e2 i)) :=
    fun i => ((hpχ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLχ : Δ χ = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x (e2 i) :=
    funext (laplacian_eq_sum_fderiv_apply hχ2)
  have hcLχ : Continuous (Δ χ) := by
    rw [hLχ]; fun_prop
  -- bounds on `closedBall 0 r₂`
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_closedBall hcχ r₂
  obtain ⟨CE, hCE0, hCE⟩ := exists_bound_closedBall hcE r₂
  obtain ⟨CLE, hCLE0, hCLE⟩ := exists_bound_closedBall hcLE r₂
  obtain ⟨C1, hC10, hC1⟩ := exists_bound_closedBall hcLχ r₂
  have hbpχ := fun i => exists_bound_closedBall (hcpχ i) r₂
  choose Cp hCp0 hCp using hbpχ
  have hbpE := fun i => exists_bound_closedBall (hcpE i) r₂
  choose Cq hCq0 hCq using hbpE
  have hbqχ := fun i => exists_bound_closedBall (hcqχ i) r₂
  choose Cr hCr0 hCr using hbqχ
  -- vanishing of the derivatives of `χ` off the shell
  have hDχ0 : ∀ x : E2, (‖x‖ < r₁ ∨ r₂ < ‖x‖) → fderiv ℝ χ x = 0 := fun x hx =>
    hx.elim (fun h => fderiv_eq_zero_of_isOpen hU1 hχU1 (hin x h))
      (fun h => fderiv_eq_zero_of_isOpen hU2 hχU2 (hout x h))
  have hD2χ0 : ∀ i (x : E2), (‖x‖ < r₁ ∨ r₂ < ‖x‖) →
      fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x = 0 := fun i x hx =>
    hx.elim (fun h => fderiv_fderiv_apply_eq_zero_of_isOpen hU1 hχU1 _ (hin x h))
      (fun h => fderiv_fderiv_apply_eq_zero_of_isOpen hU2 hχU2 _ (hout x h))
  have hLχ0 : ∀ x : E2, r₂ < ‖x‖ → Δ χ x = 0 := fun x hx =>
    laplacian_eq_zero_of_isOpen hχ2 hU2 hχU2 (hout x hx)
  have hWDm : ∀ v : E2, Measurable fun x => fderiv ℝ W x v := fun v =>
    measurable_fderiv_apply_const ℝ W v
  -- the integrands
  have hT1a : Integrable (fun x => χ x * W x * Δ E x) := by
    refine integrable_of_bound_closedBall
      ((hcχ.aestronglyMeasurable.mul hWm).mul hcLE.aestronglyMeasurable) (r := r₂)
      (C := Cχ * CW * CLE) (fun x hx => by rw [hχ0 x hx]; ring) (fun x hx => ?_)
    exact norm_mul_mul_le (hCχ x hx) (hWb x hx) (hCLE x hx)
  have hT1b' : Integrable (fun x => χ x * W x * E x) := by
    refine integrable_of_bound_closedBall
      ((hcχ.aestronglyMeasurable.mul hWm).mul hcE.aestronglyMeasurable) (r := r₂)
      (C := Cχ * CW * CE) (fun x hx => by rw [hχ0 x hx]; ring) (fun x hx => ?_)
    exact norm_mul_mul_le (hCχ x hx) (hWb x hx) (hCE x hx)
  have hT1b : Integrable (fun x => χ x * W x * E x * Q x) := hT1b'.mul_bdd hQm hQb
  have hT1 : Integrable (fun x => χ x * W x * (Δ E x + Q x * E x)) :=
    (hT1a.add hT1b).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hT2 : ∀ i, Integrable (fun x => W x * fderiv ℝ χ x (e2 i) * fderiv ℝ E x (e2 i)) := by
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
  have hT4 : ∀ i, Integrable (fun x => fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      (((hcpχ i).aestronglyMeasurable.mul (hWDm _).aestronglyMeasurable).mul
        hcE.aestronglyMeasurable) (r := r₂)
      (C := Cp i * CD * CE) (fun x hx => by rw [hDχ0 x (Or.inr hx)]; simp) (fun x hx => ?_)
    by_cases h1 : ‖x‖ < r₁
    · rw [hDχ0 x (Or.inl h1)]; simp only [zero_apply, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (hCp0 i) hCD) hCE0
    have hW1 : ‖fderiv ℝ W x (e2 i)‖ ≤ CD := by
      have := (fderiv ℝ W x).le_opNorm (e2 i)
      rw [OrthonormalBasis.norm_eq_one, mul_one] at this
      exact this.trans (hDW x (not_lt.mp h1) hx)
    exact norm_mul_mul_le (hCp i x hx) hW1 (hCE x hx)
  have hT5 : ∀ i, Integrable
      (fun x => W x * fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x (e2 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      ((hWm.mul (hcqχ i).aestronglyMeasurable).mul hcE.aestronglyMeasurable) (r := r₂)
      (C := CW * Cr i * CE) (fun x hx => by rw [hD2χ0 i x (Or.inr hx)]; simp)
      (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCr i x hx) (hCE x hx)
  have hT6 : ∀ i, Integrable (fun x => W x * fderiv ℝ χ x (e2 i) * E x) := by
    intro i
    refine integrable_of_bound_closedBall
      ((hWm.mul (hcpχ i).aestronglyMeasurable).mul hcE.aestronglyMeasurable) (r := r₂)
      (C := CW * Cp i * CE) (fun x hx => by rw [hDχ0 x (Or.inr hx)]; simp) (fun x hx => ?_)
    exact norm_mul_mul_le (hWb x hx) (hCp i x hx) (hCE x hx)
  -- `F_i = W ∂ᵢχ` is differentiable everywhere, with the product-rule derivative
  have hFloc : ∀ i (x : E2), ‖x‖ < r₁ →
      (fun y => W y * fderiv ℝ χ y (e2 i)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    intro i x hx
    filter_upwards [hU1.mem_nhds (hin x hx)] with y hy
    rw [fderiv_eq_zero_of_isOpen hU1 hχU1 hy]
    simp
  have hFdiff : ∀ i (x : E2), DifferentiableAt ℝ (fun y => W y * fderiv ℝ χ y (e2 i)) x := by
    intro i x
    by_cases hx : ‖x‖ < r₁
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (hFloc i x hx)
    · exact (hWd x (not_lt.mp hx)).mul ((hpχ i).differentiable one_ne_zero x)
  have hFd : ∀ i (x : E2), fderiv ℝ (fun y => W y * fderiv ℝ χ y (e2 i)) x (e2 i) =
      fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i) +
        W x * fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x (e2 i) := by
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
  have hIBP : ∀ i, ∫ x, W x * fderiv ℝ χ x (e2 i) * fderiv ℝ E x (e2 i) =
      -((∫ x, fderiv ℝ χ x (e2 i) * fderiv ℝ W x (e2 i) * E x) +
        ∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e2 i)) x (e2 i) * E x) := by
    intro i
    have hf'g : Integrable
        (fun x => fderiv ℝ (fun y => W y * fderiv ℝ χ y (e2 i)) x (e2 i) * E x) := by
      refine ((hT4 i).add (hT5 i)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, hFd]
      ring
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => W y * fderiv ℝ χ y (e2 i)) (g := E) (v := e2 i) (μ := volume) hf'g (hT2 i)
      (hT6 i) (fun x _ => hFdiff i x) (fun x _ => (hE2.differentiable two_ne_zero) x)
    rw [h, ← integral_add (hT4 i) (hT5 i)]
    congr 2
    funext x
    rw [hFd]
    ring
  -- the test function `χ E`
  have hcs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall (0 : E2) r₂)
    fun x hx => hχ0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have hd := hdist (fun x => χ x * E x) (hχ.mul hE) hcs.mul_right
  -- left side of the distributional identity
  have hLHS : ∫ x, W x * (Δ (fun y => χ y * E y) x + Q x * (χ x * E x)) =
      (∫ x, χ x * W x * (Δ E x + Q x * E x)) +
        2 * ((∫ x, W x * fderiv ℝ χ x (e2 0) * fderiv ℝ E x (e2 0)) +
          ∫ x, W x * fderiv ℝ χ x (e2 1) * fderiv ℝ E x (e2 1)) +
        ∫ x, W x * E x * Δ χ x := by
    have hpt : (fun x => W x * (Δ (fun y => χ y * E y) x + Q x * (χ x * E x))) =
        fun x => χ x * W x * (Δ E x + Q x * E x) +
          2 * (W x * fderiv ℝ χ x (e2 0) * fderiv ℝ E x (e2 0) +
            W x * fderiv ℝ χ x (e2 1) * fderiv ℝ E x (e2 1)) + W x * E x * Δ χ x := by
      funext x
      rw [laplacian_mul hχ2 hE2, Fin.sum_univ_two]
      ring
    have i01 : Integrable (fun x => W x * fderiv ℝ χ x (e2 0) * fderiv ℝ E x (e2 0) +
        W x * fderiv ℝ χ x (e2 1) * fderiv ℝ E x (e2 1)) := (hT2 0).add (hT2 1)
    have iB : Integrable (fun x => 2 * (W x * fderiv ℝ χ x (e2 0) * fderiv ℝ E x (e2 0) +
        W x * fderiv ℝ χ x (e2 1) * fderiv ℝ E x (e2 1))) := i01.const_mul _
    have iAB : Integrable (fun x => χ x * W x * (Δ E x + Q x * E x) +
        2 * (W x * fderiv ℝ χ x (e2 0) * fderiv ℝ E x (e2 0) +
        W x * fderiv ℝ χ x (e2 1) * fderiv ℝ E x (e2 1))) := hT1.add iB
    rw [hpt, integral_add iAB hT3, integral_add hT1 iB, integral_const_mul,
      integral_add (hT2 0) (hT2 1)]
  -- the coordinate second derivatives of `χ` sum to `Δχ`
  have hT5sum : (∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e2 0)) x (e2 0) * E x) +
      (∫ x, W x * fderiv ℝ (fun y => fderiv ℝ χ y (e2 1)) x (e2 1) * E x) =
      ∫ x, W x * E x * Δ χ x := by
    rw [← integral_add (hT5 0) (hT5 1)]
    congr 1
    funext x
    rw [congrFun hLχ x, Fin.sum_univ_two]
    ring
  have hρ : ∫ x, cutoffCommutator χ W x * E x =
      2 * ((∫ x, fderiv ℝ χ x (e2 0) * fderiv ℝ W x (e2 0) * E x) +
        ∫ x, fderiv ℝ χ x (e2 1) * fderiv ℝ W x (e2 1) * E x) +
      ∫ x, W x * E x * Δ χ x := by
    have hpt : (fun x => cutoffCommutator χ W x * E x) = fun x =>
        2 * (fderiv ℝ χ x (e2 0) * fderiv ℝ W x (e2 0) * E x +
          fderiv ℝ χ x (e2 1) * fderiv ℝ W x (e2 1) * E x) + W x * E x * Δ χ x := by
      funext x
      rw [cutoffCommutator, Fin.sum_univ_two]
      ring
    have i01 : Integrable (fun x => fderiv ℝ χ x (e2 0) * fderiv ℝ W x (e2 0) * E x +
        fderiv ℝ χ x (e2 1) * fderiv ℝ W x (e2 1) * E x) := (hT4 0).add (hT4 1)
    have iB : Integrable (fun x => 2 * (fderiv ℝ χ x (e2 0) * fderiv ℝ W x (e2 0) * E x +
        fderiv ℝ χ x (e2 1) * fderiv ℝ W x (e2 1) * E x)) := i01.const_mul _
    rw [hpt, integral_add iB hT3, integral_const_mul, integral_add (hT4 0) (hT4 1)]
  -- right side: `χ = 1` on the support of `S`
  have hRHS : ∫ x, S x * (χ x * E x) = ∫ x, S x * E x := by
    congr 1
    funext x
    by_cases hx : ‖x‖ ≤ R
    · rw [hχ1 x (lt_of_le_of_lt hx hRr), one_mul]
    · rw [hS x (lt_of_not_ge hx), zero_mul, zero_mul]
  rw [hLHS, hRHS, hIBP 0, hIBP 1] at hd
  rw [hρ]
  linear_combination hd + 2 * hT5sum

end MathlibExt.Analysis.Scattering.CutoffTestIdentity2D
