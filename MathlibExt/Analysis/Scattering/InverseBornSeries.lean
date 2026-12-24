/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Closed-form Inverse Born Series and Fourier Diffraction Theorem

This module formalizes the exact Banach-space Lippmann–Schwinger forward scattering operator,
its convergent Forward Born Series, the **Closed-Form Inverse Born Series** (Markel–Schotland
2007; Moskow–Schotland 2008) with sharp generating-function convergence radius, exponential
truncation bounds, and Lipschitz reconstruction stability, together with the concrete `ℝᵈ`
Fourier Diffraction Theorem and Ewald-ball coverage theorem for `d ≥ 2`.

## Main definitions

* `LippmannSchwingerSystem`: abstract Banach-space Lippmann–Schwinger scattering model
  `u = u₀ + G(η) u`, `Φ(η) = M(η) u` covering single-view and full multi-illumination diffraction
  tomography.
* `LippmannSchwingerSystem.invBornPair` / `invBornTerm`: explicit closed-form `O(n²)` recursive
  bilinear recurrence computing the `n`-th Inverse Born Series contrast term `η_n(ϕ)` and
  associated field term `u_n(ϕ)` from a left inverse `K₁⁺` of the first-Born operator `K₁`.
* `sharpDataRadius` / `sharpContrastRadius`: the exact generating-function convergence threshold
  `(√(1 + m U₀) - √(m U₀))²` and critical contraction threshold `1 - √(m U₀ / (1 + m U₀))`.
* `bornAmplitude`: the `ℝᵈ` first-Born far-field scattering amplitude
  `A_Born(k, η)(ω, θ) = 𝓕 η ((k / (2π)) • (ω - θ))`.

## Main theorems

* `lippmannSchwinger_eq` & `lippmannSchwinger_unique`: exact Lippmann–Schwinger solvability and
  uniqueness whenever `‖G‖ · ‖η‖ < 1`.
* `hasSum_forwardBornSeries`: exact Forward Born Series `Φ(η) = ∑_{n=0}^∞ M(η) (G(η)^n u₀)`.
* `hasSum_invBornTerm` & `invBornSum_fixedPoint`: sharp convergence of the closed-form Inverse
  Born Series for `‖G‖ · ‖K₁⁺ ϕ‖ < (√(1 + m U₀) - √(m U₀))²` with exact fixed-point identity
  `η_* = K₁⁺ ϕ - K₁⁺ (M(η_*) (G(η_*) (totalField η_*)))` (holding even when `K₁` is only
  left-invertible, as in diffraction tomography).
* `inverseBornSeries_recovers_of_data_bound` & `inverseBornSeries_recovers_of_contrast_bound`:
  **Exact closed-form nonlinear inversion** `HasSum (invBornTerm S K₁⁺ (Φ η)) η`.
* `norm_invBornSum_sub_partial_le`: explicit geometric truncation error bound for the `N`-term
  closed-form Inverse Born partial sum.
* `norm_invBornSum_sub_le`: Lipschitz stability of the closed-form nonlinear reconstruction map.
* `ewald_ball_coverage` & `bornAmplitude_eq_integral`: every wavevector in the Ewald ball
  `closedBall 0 (2 * k)` in `ℝᵈ` (`d ≥ 2`) is realized by an explicit plane-wave pair
  `(θ, ω) ∈ S^{d-1} × S^{d-1}`, and `bornAmplitude` recovers `𝓕 η` on the Ewald ball.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.InverseBornSeries

open Filter Topology Metric Set MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap RealInnerProductSpace

/-! ### Section 1: Bilinear Cauchy products in Banach spaces -/

section BilinearCauchy

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private lemma sum_range_cauchy_eq_filter {α : Type*} [AddCommMonoid α]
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

/-- **Bilinear Cauchy product theorem in Banach spaces.** If `a` and `b` are absolutely summable
with sums `x` and `y`, then the Cauchy product `c_n = ∑_{j=0}^n B (a j) (b (n - j))` is
absolutely summable and has sum `B x y`. -/
theorem hasSum_bilinear_cauchy (B : X →L[𝕜] Y →L[𝕜] Z)
    {a : ℕ → X} {b : ℕ → Y} {x : X} {y : Y}
    (ha : HasSum a x) (hb : HasSum b y)
    (ha_abs : Summable fun n => ‖a n‖) (hb_abs : Summable fun n => ‖b n‖) :
    HasSum (fun n => ∑ j ∈ Finset.range (n + 1), B (a j) (b (n - j))) (B x y) := by
  set c : ℕ → Z := fun n => ∑ j ∈ Finset.range (n + 1), B (a j) (b (n - j))
  have hc_abs : Summable fun n => ‖c n‖ := by
    refine summable_of_sum_range_le (c := ‖B‖ * (∑' i, ‖a i‖) * (∑' j, ‖b j‖))
      (fun n => norm_nonneg _) fun N => ?_
    calc ∑ n ∈ Finset.range N, ‖c n‖
        ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), ‖B‖ * ‖a j‖ * ‖b (n - j)‖ := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact (B.le_opNorm₂ (a j) (b (n - j))).trans (le_of_eq (by ring))
      _ = ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
            ‖B‖ * ‖a p.1‖ * ‖b p.2‖ :=
          sum_range_cauchy_eq_filter (fun i j => ‖B‖ * ‖a i‖ * ‖b j‖) N
      _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖B‖ * ‖a p.1‖ * ‖b p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ = ‖B‖ * (∑ i ∈ Finset.range N, ‖a i‖) * (∑ j ∈ Finset.range N, ‖b j‖) := by
          rw [Finset.sum_product]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ‖B‖ * (∑' i, ‖a i‖) * (∑' j, ‖b j‖) := by
          have h1 : ∑ i ∈ Finset.range N, ‖a i‖ ≤ ∑' i, ‖a i‖ :=
            ha_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
          have h2 : ∑ j ∈ Finset.range N, ‖b j‖ ≤ ∑' j, ‖b j‖ :=
            hb_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
          have h1_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖a i‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h2_nn : 0 ≤ ∑' j, ‖b j‖ := tsum_nonneg fun _ => norm_nonneg _
          gcongr
  rw [hasSum_iff_tendsto_nat_of_summable_norm hc_abs]
  have hprod : Tendsto (fun N => B (∑ i ∈ Finset.range N, a i) (∑ j ∈ Finset.range N, b j))
      atTop (𝓝 (B x y)) := by
    have hcont : Continuous (fun p : X × Y => B p.1 p.2) :=
      B.isBoundedBilinearMap.continuous
    exact (hcont.tendsto (x, y)).comp (ha.tendsto_sum_nat.prodMk_nhds hb.tendsto_sum_nat)
  have hdiff : Tendsto (fun N =>
      B (∑ i ∈ Finset.range N, a i) (∑ j ∈ Finset.range N, b j) - ∑ n ∈ Finset.range N, c n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set SA := ∑' i, ‖a i‖
    set SB := ∑' j, ‖b j‖
    have hSA_nn : 0 ≤ SA := tsum_nonneg fun _ => norm_nonneg _
    have hSB_nn : 0 ≤ SB := tsum_nonneg fun _ => norm_nonneg _
    have htailA : Tendsto (fun N => SA - ∑ i ∈ Finset.range (N / 2), ‖a i‖) atTop (𝓝 0) := by
      have h := ha_abs.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun _ => Nat.le_refl _)
          (Nat.tendsto_div_const_atTop two_ne_zero))
      simpa [SA] using (tendsto_const_nhds (x := SA)).sub h
    have htailB : Tendsto (fun N => SB - ∑ j ∈ Finset.range (N / 2), ‖b j‖) atTop (𝓝 0) := by
      have h := hb_abs.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun _ => Nat.le_refl _)
          (Nat.tendsto_div_const_atTop two_ne_zero))
      simpa [SB] using (tendsto_const_nhds (x := SB)).sub h
    have hbound_zero : Tendsto (fun N =>
        ‖B‖ * ((SA - ∑ i ∈ Finset.range (N / 2), ‖a i‖) * SB +
          SA * (SB - ∑ j ∈ Finset.range (N / 2), ‖b j‖))) atTop (𝓝 0) := by
      simpa using ((htailA.mul_const SB).add (tendsto_const_nhds.mul htailB)).const_mul ‖B‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound_zero
    have hbil : B (∑ i ∈ Finset.range N, a i) (∑ j ∈ Finset.range N, b j) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, B (a p.1) (b p.2) := by
      rw [map_sum B, FunLike.coe_sum, Finset.sum_apply, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
    have hc_eq : ∑ n ∈ Finset.range N, c n =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
          B (a p.1) (b p.2) :=
      sum_range_cauchy_eq_filter (fun i j => B (a i) (b j)) N
    have hsub : B (∑ i ∈ Finset.range N, a i) (∑ j ∈ Finset.range N, b j) -
        ∑ n ∈ Finset.range N, c n =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
          B (a p.1) (b p.2) := by
      rw [hbil, hc_eq, sub_eq_iff_eq_add, add_comm, Finset.sum_filter_add_sum_filter_not]
    rw [hsub]
    have hcover : (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)) ⊆
        (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico (N / 2) N) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_Ico] at hp ⊢
      omega
    have hIcoA : ∑ i ∈ Finset.Ico (N / 2) N, ‖a i‖ ≤ SA - ∑ i ∈ Finset.range (N / 2), ‖a i‖ := by
      have h1 : ∑ i ∈ Finset.range (N / 2), ‖a i‖ + ∑ i ∈ Finset.Ico (N / 2) N, ‖a i‖ =
          ∑ i ∈ Finset.range N, ‖a i‖ :=
        Finset.sum_range_add_sum_Ico (fun i => ‖a i‖) (Nat.div_le_self N 2)
      have h2 : ∑ i ∈ Finset.range N, ‖a i‖ ≤ SA :=
        ha_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
      linarith
    have hIcoB : ∑ j ∈ Finset.Ico (N / 2) N, ‖b j‖ ≤ SB - ∑ j ∈ Finset.range (N / 2), ‖b j‖ := by
      have h1 : ∑ j ∈ Finset.range (N / 2), ‖b j‖ + ∑ j ∈ Finset.Ico (N / 2) N, ‖b j‖ =
          ∑ j ∈ Finset.range N, ‖b j‖ :=
        Finset.sum_range_add_sum_Ico (fun j => ‖b j‖) (Nat.div_le_self N 2)
      have h2 : ∑ j ∈ Finset.range N, ‖b j‖ ≤ SB :=
        hb_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
      linarith
    have hsumA_le : ∑ i ∈ Finset.range N, ‖a i‖ ≤ SA :=
      ha_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
    have hsumB_le : ∑ j ∈ Finset.range N, ‖b j‖ ≤ SB :=
      hb_abs.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
    have hunion_le :
        ∑ p ∈ (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∪
            (Finset.range N ×ˢ Finset.Ico (N / 2) N), ‖B‖ * ‖a p.1‖ * ‖b p.2‖ ≤
        (∑ p ∈ Finset.Ico (N / 2) N ×ˢ Finset.range N, ‖B‖ * ‖a p.1‖ * ‖b p.2‖) +
          (∑ p ∈ Finset.range N ×ˢ Finset.Ico (N / 2) N, ‖B‖ * ‖a p.1‖ * ‖b p.2‖) := by
      have h := Finset.sum_union_inter
        (s₁ := Finset.Ico (N / 2) N ×ˢ Finset.range N)
        (s₂ := Finset.range N ×ˢ Finset.Ico (N / 2) N)
        (f := fun p : ℕ × ℕ => ‖B‖ * ‖a p.1‖ * ‖b p.2‖)
      have hnn : 0 ≤ ∑ p ∈ (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∩
          (Finset.range N ×ˢ Finset.Ico (N / 2) N), ‖B‖ * ‖a p.1‖ * ‖b p.2‖ :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    calc ‖∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
            B (a p.1) (b p.2)‖
        ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
            ‖B‖ * ‖a p.1‖ * ‖b p.2‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          exact (B.le_opNorm₂ (a p.1) (b p.2)).trans (le_of_eq (by ring))
      _ ≤ ∑ p ∈ (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∪
            (Finset.range N ×ˢ Finset.Ico (N / 2) N), ‖B‖ * ‖a p.1‖ * ‖b p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ (∑ p ∈ Finset.Ico (N / 2) N ×ˢ Finset.range N, ‖B‖ * ‖a p.1‖ * ‖b p.2‖) +
            (∑ p ∈ Finset.range N ×ˢ Finset.Ico (N / 2) N, ‖B‖ * ‖a p.1‖ * ‖b p.2‖) := hunion_le
      _ = ‖B‖ * ((∑ i ∈ Finset.Ico (N / 2) N, ‖a i‖) * (∑ j ∈ Finset.range N, ‖b j‖) +
            (∑ i ∈ Finset.range N, ‖a i‖) * (∑ j ∈ Finset.Ico (N / 2) N, ‖b j‖)) := by
          simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ ‖B‖ * ((SA - ∑ i ∈ Finset.range (N / 2), ‖a i‖) * SB +
            SA * (SB - ∑ j ∈ Finset.range (N / 2), ‖b j‖)) := by
          have h1 : 0 ≤ ∑ i ∈ Finset.Ico (N / 2) N, ‖a i‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h2 : 0 ≤ ∑ j ∈ Finset.range N, ‖b j‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h3 : 0 ≤ ∑ i ∈ Finset.range N, ‖a i‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h4 : 0 ≤ ∑ j ∈ Finset.Ico (N / 2) N, ‖b j‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h5 : 0 ≤ SA - ∑ i ∈ Finset.range (N / 2), ‖a i‖ :=
            sub_nonneg.mpr (ha_abs.sum_le_tsum _ fun _ _ => norm_nonneg _)
          have h6 : 0 ≤ SB - ∑ j ∈ Finset.range (N / 2), ‖b j‖ :=
            sub_nonneg.mpr (hb_abs.sum_le_tsum _ fun _ _ => norm_nonneg _)
          gcongr
  have hfinal := hprod.sub hdiff
  simpa only [sub_sub_cancel, sub_zero] using hfinal

end BilinearCauchy

/-! ### Section 2: Lippmann–Schwinger forward scattering and Forward Born Series -/

/-- Abstract Banach-space Lippmann–Schwinger scattering system `u = u₀ + G(η) u`, `Φ(η) = M(η) u`.
Covers both single-view scattering and full multi-illumination diffraction tomography. -/
structure LippmannSchwingerSystem (𝕜 : Type*) [RCLike 𝕜]
    (E U F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] where
  /-- Interior Green–potential coupling operator `η ↦ (u ↦ G₀(η · u))`. -/
  G : E →L[𝕜] (U →L[𝕜] U)
  /-- Far-field / measurement operator `η ↦ (u ↦ M_η u)`. -/
  M : E →L[𝕜] (U →L[𝕜] F)
  /-- Incident wavefield `u₀`. -/
  u₀ : U

namespace LippmannSchwingerSystem

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The first-Born (linearized diffraction tomography) operator `K₁(η) = M(η) u₀`. -/
noncomputable def firstBorn (S : LippmannSchwingerSystem 𝕜 E U F) : E →L[𝕜] F :=
  (ContinuousLinearMap.apply 𝕜 F S.u₀).comp S.M

@[simp] lemma firstBorn_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) :
    S.firstBorn η = S.M η S.u₀ := rfl

/-- The `n`-th iterated scattering field `(G η)^n u₀`. -/
def bornFieldTerm (S : LippmannSchwingerSystem 𝕜 E U F) : ℕ → E → U
  | 0, _ => S.u₀
  | n + 1, η => S.G η (S.bornFieldTerm n η)

/-- The `(n + 1)`-th Born scattering amplitude term `K_{n+1}(η, …, η) = M(η) ((G η)^n u₀)`. -/
def bornTerm (S : LippmannSchwingerSystem 𝕜 E U F) (n : ℕ) (η : E) : F :=
  S.M η (S.bornFieldTerm n η)

@[simp] lemma bornFieldTerm_zero (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) :
    S.bornFieldTerm 0 η = S.u₀ := rfl

@[simp] lemma bornFieldTerm_succ (S : LippmannSchwingerSystem 𝕜 E U F) (n : ℕ) (η : E) :
    S.bornFieldTerm (n + 1) η = S.G η (S.bornFieldTerm n η) := rfl

@[simp] lemma bornTerm_zero (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) :
    S.bornTerm 0 η = S.firstBorn η := rfl

lemma norm_bornFieldTerm_le (S : LippmannSchwingerSystem 𝕜 E U F) (n : ℕ) (η : E) :
    ‖S.bornFieldTerm n η‖ ≤ (‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bornFieldTerm_succ, pow_succ', mul_assoc]
    calc ‖S.G η (S.bornFieldTerm n η)‖
        ≤ ‖S.G η‖ * ‖S.bornFieldTerm n η‖ := (S.G η).le_opNorm _
      _ ≤ (‖S.G‖ * ‖η‖) * ((‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖) := by
          gcongr; exact S.G.le_opNorm η

lemma norm_bornTerm_le (S : LippmannSchwingerSystem 𝕜 E U F) (n : ℕ) (η : E) :
    ‖S.bornTerm n η‖ ≤ ‖S.M‖ * ‖η‖ * ((‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖) := by
  calc ‖S.M η (S.bornFieldTerm n η)‖
      ≤ ‖S.M η‖ * ‖S.bornFieldTerm n η‖ := (S.M η).le_opNorm _
    _ ≤ (‖S.M‖ * ‖η‖) * ((‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖) := by
        gcongr
        · exact S.M.le_opNorm η
        · exact S.norm_bornFieldTerm_le n η

/-- The exact Lippmann–Schwinger total field `u(η) = ∑' n, (G η)^n u₀`. -/
noncomputable def totalField (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : U :=
  ∑' n : ℕ, S.bornFieldTerm n η

/-- The exact nonlinear forward scattering map `Φ(η) = M(η) (u(η))`. -/
noncomputable def forwardMap (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : F :=
  S.M η (S.totalField η)

/-- The higher-order nonlinear multiple-scattering residual `N(η) = M(η) (G(η) u(η))`. -/
noncomputable def nonlinearPart (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : F :=
  S.M η (S.G η (S.totalField η))

lemma summable_norm_bornFieldTerm (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : Summable fun n => ‖S.bornFieldTerm n η‖ := by
  have hgeom : Summable fun n : ℕ => (‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖ :=
    (summable_geometric_of_lt_one (by positivity) hη).mul_right ‖S.u₀‖
  exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => S.norm_bornFieldTerm_le n η)

lemma summable_norm_bornTerm (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : Summable fun n => ‖S.bornTerm n η‖ := by
  have hgeom : Summable fun n : ℕ => ‖S.M‖ * ‖η‖ * ((‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖) :=
    ((summable_geometric_of_lt_one (by positivity) hη).mul_right ‖S.u₀‖).mul_left (‖S.M‖ * ‖η‖)
  exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => S.norm_bornTerm_le n η)

lemma norm_totalField_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖S.totalField η‖ ≤ ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) := by
  have hsum := S.summable_norm_bornFieldTerm hη
  have hgeom : Summable fun n : ℕ => (‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖ :=
    (summable_geometric_of_lt_one (by positivity) hη).mul_right ‖S.u₀‖
  calc ‖S.totalField η‖
      ≤ ∑' n, ‖S.bornFieldTerm n η‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, (‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖ :=
        hsum.tsum_le_tsum (fun n => S.norm_bornFieldTerm_le n η) hgeom
    _ = (1 - ‖S.G‖ * ‖η‖)⁻¹ * ‖S.u₀‖ := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hη]
    _ = ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) := by ring

/-- **Exact Lippmann–Schwinger equation:** whenever `‖G‖ · ‖η‖ < 1`, `u = totalField η` solves
`u = u₀ + G(η) u`. -/
theorem lippmannSchwinger_eq [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    S.totalField η = S.u₀ + S.G η (S.totalField η) := by
  have hsum : Summable fun n => S.bornFieldTerm n η :=
    (S.summable_norm_bornFieldTerm hη).of_norm
  conv_lhs => rw [totalField, hsum.tsum_eq_zero_add, bornFieldTerm_zero]
  congr 1
  rw [totalField, (S.G η).map_tsum hsum]
  rfl

/-- **Uniqueness of Lippmann–Schwinger solutions:** whenever `‖G‖ · ‖η‖ < 1`, `totalField η` is
the unique solution in `U` of `u = u₀ + G(η) u`. -/
theorem lippmannSchwinger_unique [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) {u : U} (hu : u = S.u₀ + S.G η u) :
    u = S.totalField η := by
  have hdiff : u - S.totalField η = S.G η (u - S.totalField η) := by
    rw [map_sub, ← sub_eq_iff_eq_add'.mpr hu, ← sub_eq_iff_eq_add'.mpr (S.lippmannSchwinger_eq hη)]
    abel
  have hle : ‖u - S.totalField η‖ ≤ (‖S.G‖ * ‖η‖) * ‖u - S.totalField η‖ := by
    conv_lhs => rw [hdiff]
    exact ((S.G η).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm η)
  have hzero : ‖u - S.totalField η‖ = 0 := by nlinarith [norm_nonneg (u - S.totalField η)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Decomposition of the exact nonlinear forward scattering map into first-Born plus nonlinear
multiple-scattering residual. -/
theorem forwardMap_eq_firstBorn_add_nonlinearPart [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    S.forwardMap η = S.firstBorn η + S.nonlinearPart η := by
  rw [forwardMap, S.lippmannSchwinger_eq hη, map_add, firstBorn_apply, nonlinearPart]

/-- **Exact Forward Born Series:** whenever `‖G‖ · ‖η‖ < 1`, the nonlinear scattering data
`Φ(η)` equals the absolutely convergent Born series `∑_{n=0}^∞ M(η) ((G η)^n u₀)`. -/
theorem hasSum_forwardBornSeries [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    HasSum (fun n => S.bornTerm n η) (S.forwardMap η) := by
  have hsum : HasSum (fun n => S.bornFieldTerm n η) (S.totalField η) :=
    ((S.summable_norm_bornFieldTerm hη).of_norm).hasSum
  exact (S.M η).hasSum hsum

/-- Exact first-Born approximation error bound. -/
theorem norm_forwardMap_sub_firstBorn_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖S.forwardMap η - S.firstBorn η‖ ≤
      ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by
  rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hη, add_sub_cancel_left, nonlinearPart]
  calc ‖S.M η (S.G η (S.totalField η))‖
      ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * ‖S.totalField η‖) := by
        refine ((S.M η).le_opNorm _).trans ?_
        have hM := S.M.le_opNorm η
        have hG : ‖S.G η (S.totalField η)‖ ≤ ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ :=
          ((S.G η).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm η)
        gcongr
    _ ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖))) := by
        gcongr; exact S.norm_totalField_le hη
    _ = ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by ring

/-- Lipschitz bound on the Lippmann–Schwinger total field `η ↦ totalField η`. -/
theorem norm_totalField_sub_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    {η₁ η₂ : E} (h₁ : ‖S.G‖ * ‖η₁‖ < 1) (h₂ : ‖S.G‖ * ‖η₂‖ < 1) :
    ‖S.totalField η₁ - S.totalField η₂‖ ≤
      ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖)) * ‖η₁ - η₂‖ := by
  have heq : S.totalField η₁ - S.totalField η₂ =
      S.G (η₁ - η₂) (S.totalField η₁) + S.G η₂ (S.totalField η₁ - S.totalField η₂) := by
    have h1 := S.lippmannSchwinger_eq h₁
    have h2 := S.lippmannSchwinger_eq h₂
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sub]
    nth_rw 1 [h1, h2]
    abel
  have h1_pos : 0 < 1 - ‖S.G‖ * ‖η₁‖ := sub_pos.mpr h₁
  have h2_pos : 0 < 1 - ‖S.G‖ * ‖η₂‖ := sub_pos.mpr h₂
  have hstep : ‖S.totalField η₁ - S.totalField η₂‖ ≤
      ‖S.G‖ * ‖η₁ - η₂‖ * ‖S.totalField η₁‖ +
        ‖S.G‖ * ‖η₂‖ * ‖S.totalField η₁ - S.totalField η₂‖ := by
    calc ‖S.totalField η₁ - S.totalField η₂‖
        = ‖S.G (η₁ - η₂) (S.totalField η₁) + S.G η₂ (S.totalField η₁ - S.totalField η₂)‖ :=
          congrArg norm heq
      _ ≤ ‖S.G (η₁ - η₂) (S.totalField η₁)‖ + ‖S.G η₂ (S.totalField η₁ - S.totalField η₂)‖ :=
          norm_add_le _ _
      _ ≤ ‖S.G‖ * ‖η₁ - η₂‖ * ‖S.totalField η₁‖ +
            ‖S.G‖ * ‖η₂‖ * ‖S.totalField η₁ - S.totalField η₂‖ := by
          gcongr
          · exact ((S.G (η₁ - η₂)).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm _)
          · exact ((S.G η₂).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm _)
  have hmul : (1 - ‖S.G‖ * ‖η₂‖) * ‖S.totalField η₁ - S.totalField η₂‖ ≤
      ‖S.G‖ * ‖η₁ - η₂‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η₁‖)) := by
    have htf := S.norm_totalField_le h₁
    have hle1 : (1 - ‖S.G‖ * ‖η₂‖) * ‖S.totalField η₁ - S.totalField η₂‖ ≤
        ‖S.G‖ * ‖η₁ - η₂‖ * ‖S.totalField η₁‖ := by linarith
    exact hle1.trans (by gcongr)
  have hgoal : (1 - ‖S.G‖ * ‖η₁‖) * ((1 - ‖S.G‖ * ‖η₂‖) * ‖S.totalField η₁ - S.totalField η₂‖) ≤
      ‖S.G‖ * ‖S.u₀‖ * ‖η₁ - η₂‖ := by
    have := mul_le_mul_of_nonneg_left hmul h1_pos.le
    have hrhs : (1 - ‖S.G‖ * ‖η₁‖) * (‖S.G‖ * ‖η₁ - η₂‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η₁‖))) =
        ‖S.G‖ * ‖S.u₀‖ * ‖η₁ - η₂‖ := by field_simp [h1_pos.ne']
    linarith
  have hmul' : ‖S.totalField η₁ - S.totalField η₂‖ *
      ((1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖)) ≤ ‖S.G‖ * ‖S.u₀‖ * ‖η₁ - η₂‖ := by linarith
  calc ‖S.totalField η₁ - S.totalField η₂‖
      ≤ ‖S.G‖ * ‖S.u₀‖ * ‖η₁ - η₂‖ / ((1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖)) :=
        (le_div_iff₀ (mul_pos h1_pos h2_pos)).mpr hmul'
    _ = ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖)) * ‖η₁ - η₂‖ := by ring

/-- Exact Lipschitz bound on the nonlinear multiple-scattering residual `N(η) = M(η) (G(η) u(η))`
on the closed ball `‖η‖ ≤ r` with `‖G‖ · r < 1`. -/
theorem norm_nonlinearPart_sub_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    {r : ℝ} (hr : 0 ≤ r) (hgr : ‖S.G‖ * r < 1) {η₁ η₂ : E}
    (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r) :
    ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := by
  have hg1 : ‖S.G‖ * ‖η₁‖ < 1 := lt_of_le_of_lt (by gcongr) hgr
  have hg2 : ‖S.G‖ * ‖η₂‖ < 1 := lt_of_le_of_lt (by gcongr) hgr
  have h1m_pos : 0 < 1 - ‖S.G‖ * r := sub_pos.mpr hgr
  have h1_ge : 1 - ‖S.G‖ * r ≤ 1 - ‖S.G‖ * ‖η₁‖ := by gcongr
  have h2_ge : 1 - ‖S.G‖ * r ≤ 1 - ‖S.G‖ * ‖η₂‖ := by gcongr
  have hsub_u : S.G η₁ (S.totalField η₁) = S.totalField η₁ - S.u₀ :=
    eq_sub_of_add_eq' (S.lippmannSchwinger_eq hg1).symm
  have hsub_u2 : S.G η₂ (S.totalField η₂) = S.totalField η₂ - S.u₀ :=
    eq_sub_of_add_eq' (S.lippmannSchwinger_eq hg2).symm
  have hsplit : S.nonlinearPart η₁ - S.nonlinearPart η₂ =
      S.M (η₁ - η₂) (S.G η₁ (S.totalField η₁)) + S.M η₂ (S.totalField η₁ - S.totalField η₂) := by
    simp only [nonlinearPart, map_sub, FunLike.coe_sub, Pi.sub_apply]
    rw [hsub_u, hsub_u2, map_sub, map_sub, map_sub]
    abel
  have hterm1 : ‖S.M (η₁ - η₂) (S.G η₁ (S.totalField η₁))‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) * ‖η₁ - η₂‖ := by
    have htf : ‖S.totalField η₁‖ ≤ ‖S.u₀‖ / (1 - ‖S.G‖ * r) :=
      (S.norm_totalField_le hg1).trans (div_le_div_of_nonneg_left (norm_nonneg _) h1m_pos h1_ge)
    calc ‖S.M (η₁ - η₂) (S.G η₁ (S.totalField η₁))‖
        ≤ ‖S.M‖ * ‖η₁ - η₂‖ * (‖S.G‖ * ‖η₁‖ * ‖S.totalField η₁‖) := by
          refine ((S.M (η₁ - η₂)).le_opNorm _).trans ?_
          have hM := S.M.le_opNorm (η₁ - η₂)
          have hG : ‖S.G η₁ (S.totalField η₁)‖ ≤ ‖S.G‖ * ‖η₁‖ * ‖S.totalField η₁‖ :=
            ((S.G η₁).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm _)
          gcongr
      _ ≤ ‖S.M‖ * ‖η₁ - η₂‖ * (‖S.G‖ * r * (‖S.u₀‖ / (1 - ‖S.G‖ * r))) := by gcongr
      _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) * ‖η₁ - η₂‖ := by ring
  have hterm2 : ‖S.M η₂ (S.totalField η₁ - S.totalField η₂)‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := by
    have hdu : ‖S.totalField η₁ - S.totalField η₂‖ ≤
        ‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := by
      refine (S.norm_totalField_sub_le hg1 hg2).trans ?_
      have hden : (1 - ‖S.G‖ * r) ^ 2 ≤ (1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖) := by
        rw [sq]; exact mul_le_mul h1_ge h2_ge h1m_pos.le (by linarith)
      gcongr
    calc ‖S.M η₂ (S.totalField η₁ - S.totalField η₂)‖
        ≤ ‖S.M‖ * ‖η₂‖ * ‖S.totalField η₁ - S.totalField η₂‖ :=
          ((S.M η₂).le_opNorm _).trans (by gcongr; exact S.M.le_opNorm _)
      _ ≤ ‖S.M‖ * r * (‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖) := by gcongr
      _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := by ring
  calc ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖
      = ‖S.M (η₁ - η₂) (S.G η₁ (S.totalField η₁)) +
          S.M η₂ (S.totalField η₁ - S.totalField η₂)‖ := congrArg norm hsplit
    _ ≤ ‖S.M (η₁ - η₂) (S.G η₁ (S.totalField η₁))‖ +
          ‖S.M η₂ (S.totalField η₁ - S.totalField η₂)‖ := norm_add_le _ _
    _ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) * ‖η₁ - η₂‖ +
          ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := add_le_add hterm1 hterm2
    _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := by
        field_simp [h1m_pos.ne']; ring

/-! ### Section 3: Closed-Form Inverse Born Series and Sharp Convergence Radius -/

/-- Exact recursive pair `(u_n, η_n)` of the Closed-Form Inverse Born Series for data `ϕ` and
linear inversion operator `K₁⁺`:
* `u_0 = u₀`, `η_0 = K₁⁺ ϕ`;
* `u_n = ∑_{j < n} G(η_j) u_{n - 1 - j}`;
* `η_n = - K₁⁺ (∑_{j < n} M(η_j) u_{n - j})`.
Term-for-term identical to the multilinear Moskow–Schotland Inverse Born Series `𝒦_{n+1}(ϕ)`
while computing each term in `O(n²)` bilinear operations. -/
def invBornPair (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) (ϕ : F) :
    ℕ → U × E
  | 0 => (S.u₀, K₁_inv ϕ)
  | n + 1 =>
    let uNext := ∑ j : Fin (n + 1),
      S.G (S.invBornPair K₁_inv ϕ j.1).2 (S.invBornPair K₁_inv ϕ (n - j.1)).1
    let sumM := ∑ j : Fin (n + 1),
      let uIdx := if j.1 = 0 then uNext else (S.invBornPair K₁_inv ϕ (n + 1 - j.1)).1
      S.M (S.invBornPair K₁_inv ϕ j.1).2 uIdx
    (uNext, -K₁_inv sumM)
termination_by n => n
decreasing_by all_goals omega

/-- The `n`-th field term `u_n(ϕ)` of the Closed-Form Inverse Born Series. -/
def invBornField (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) (ϕ : F) (n : ℕ) : U :=
  (S.invBornPair K₁_inv ϕ n).1

/-- The `(n + 1)`-th contrast term `𝒦_{n+1}(ϕ)` of the Closed-Form Inverse Born Series. -/
def invBornTerm (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) (ϕ : F) (n : ℕ) : E :=
  (S.invBornPair K₁_inv ϕ n).2

/-- The closed-form Inverse Born Series reconstruction `η_*(ϕ) = ∑' n, 𝒦_{n+1}(ϕ)`. -/
noncomputable def invBornSum (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) : E :=
  ∑' n : ℕ, S.invBornTerm K₁_inv ϕ n

/-- The closed-form Inverse Born Series reconstructed total field `u_*(ϕ) = ∑' n, u_n(ϕ)`. -/
noncomputable def invBornFieldSum (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) : U :=
  ∑' n : ℕ, S.invBornField K₁_inv ϕ n

@[simp] lemma invBornField_zero (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) : S.invBornField K₁_inv ϕ 0 = S.u₀ := by
  simp [invBornField, invBornPair]

@[simp] lemma invBornTerm_zero (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) : S.invBornTerm K₁_inv ϕ 0 = K₁_inv ϕ := by
  simp [invBornTerm, invBornPair]

lemma invBornField_succ (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) (n : ℕ) :
    S.invBornField K₁_inv ϕ (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        S.G (S.invBornTerm K₁_inv ϕ j) (S.invBornField K₁_inv ϕ (n - j)) := by
  rw [invBornField, invBornPair, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma invBornTerm_succ (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) (n : ℕ) :
    S.invBornTerm K₁_inv ϕ (n + 1) =
      -K₁_inv (∑ j ∈ Finset.range (n + 1),
        S.M (S.invBornTerm K₁_inv ϕ j) (S.invBornField K₁_inv ϕ (n + 1 - j))) := by
  rw [invBornTerm, invBornPair]
  dsimp only
  congr 2
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceIte, Nat.sub_zero]
    rw [invBornField_succ, ← Fin.sum_univ_eq_sum_range]
    rfl
  · simp only [hj, ↓reduceIte]
    rfl

/-- Homogeneity of the Inverse Born Series: `u_n(t • ϕ) = t^n • u_n(ϕ)` and
`η_n(t • ϕ) = t^{n+1} • η_n(ϕ)`. -/
theorem invBornPair_smul (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (t : 𝕜) (ϕ : F) :
    ∀ n : ℕ,
      S.invBornField K₁_inv (t • ϕ) n = t ^ n • S.invBornField K₁_inv ϕ n ∧
      S.invBornTerm K₁_inv (t • ϕ) n = t ^ (n + 1) • S.invBornTerm K₁_inv ϕ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [invBornField_zero, invBornTerm_zero, map_smul]
    | succ n =>
      have hu : S.invBornField K₁_inv (t • ϕ) (n + 1) =
          t ^ (n + 1) • S.invBornField K₁_inv ϕ (n + 1) := by
        rw [invBornField_succ, invBornField_succ, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        have h1 := (ih j hjlt).2
        have h2 := (ih (n - j) (by omega)).1
        rw [h1, h2, map_smul S.G, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, ← pow_add]
        congr 1; congr 1; omega
      refine ⟨hu, ?_⟩
      rw [invBornTerm_succ, invBornTerm_succ, smul_neg, ← map_smul, Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have h1 := (ih j hjlt).2
      have h2 : S.invBornField K₁_inv (t • ϕ) (n + 1 - j) =
          t ^ (n + 1 - j) • S.invBornField K₁_inv ϕ (n + 1 - j) := by
        by_cases hj0 : j = 0
        · subst hj0; simpa using hu
        · exact (ih (n + 1 - j) (by omega)).1
      rw [h1, h2, map_smul S.M, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, ← pow_add]
      congr 1; congr 1; omega

/-- Dimensionless sharp generating-function data radius `(√(1 + r) - √r)²`, where
`r = ‖K₁⁺‖ · ‖M‖ · ‖u₀‖`. -/
noncomputable def sharpDataRadius (r : ℝ) : ℝ :=
  (Real.sqrt (1 + r) - Real.sqrt r) ^ 2

/-- Dimensionless critical contraction radius `1 - √(r / (1 + r))`, where
`r = ‖K₁⁺‖ · ‖M‖ · ‖u₀‖`. -/
noncomputable def sharpContrastRadius (r : ℝ) : ℝ :=
  1 - Real.sqrt (r / (1 + r))

lemma sharpDataRadius_pos {r : ℝ} (hr : 0 ≤ r) : 0 < sharpDataRadius r := by
  rw [sharpDataRadius]
  have hlt : Real.sqrt r < Real.sqrt (1 + r) := Real.sqrt_lt_sqrt hr (by linarith)
  exact sq_pos_of_pos (sub_pos.mpr hlt)

lemma sharpDataRadius_le_one {r : ℝ} (hr : 0 ≤ r) : sharpDataRadius r ≤ 1 := by
  rw [sharpDataRadius]
  have h1 : 0 ≤ Real.sqrt (1 + r) - Real.sqrt r :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have h2 : Real.sqrt (1 + r) - Real.sqrt r ≤ 1 := by
    have hsq : (Real.sqrt (1 + r)) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have hsr : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr
    have hge : 1 ≤ Real.sqrt (1 + r) + Real.sqrt r := by
      have : 1 ≤ Real.sqrt (1 + r) := Real.one_le_sqrt.mpr (by linarith)
      linarith [Real.sqrt_nonneg r]
    nlinarith
  nlinarith

lemma sharpContrastRadius_pos {r : ℝ} (hr : 0 ≤ r) : 0 < sharpContrastRadius r := by
  rw [sharpContrastRadius]
  have hlt : r / (1 + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have : Real.sqrt (r / (1 + r)) < 1 := by
    calc Real.sqrt (r / (1 + r)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 1 := Real.sqrt_one
  linarith

lemma sharpContrastRadius_le_one (r : ℝ) : sharpContrastRadius r ≤ 1 := by
  rw [sharpContrastRadius]; linarith [Real.sqrt_nonneg (r / (1 + r))]

/-- Scalar majorant root: for `g, m, U₀, a₀ ≥ 0` with `g * a₀ < sharpDataRadius (m * U₀)`,
there exist `w_*, B_* ≥ 0` satisfying the exact generating-function equations
`B_* = U₀ + g w_* B_*` and `w_* = a₀ + m w_* (B_* - U₀)`, together with
`g w_* < sharpContrastRadius (m U₀) ≤ 1` and strict contraction constant `< 1`. -/
lemma exists_majorant_root {g m U₀ a₀ : ℝ}
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hU : 0 ≤ U₀) (ha : 0 ≤ a₀)
    (hsharp : g * a₀ < sharpDataRadius (m * U₀)) :
    ∃ w B : ℝ, 0 ≤ w ∧ 0 ≤ B ∧ g * w < sharpContrastRadius (m * U₀) ∧
      g * w < 1 ∧ B = U₀ + g * w * B ∧ w = a₀ + m * w * (B - U₀) ∧
      m * g * U₀ * w * (2 - g * w) / (1 - g * w) ^ 2 < 1 := by
  set r := m * U₀
  have hr : 0 ≤ r := mul_nonneg hm hU
  by_cases hg0 : g = 0
  · refine ⟨a₀, U₀, ha, hU, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg0, zero_mul]; exact sharpContrastRadius_pos hr
    · rw [hg0, zero_mul]; norm_num
    · simp [hg0]
    · simp
    · simp [hg0]
  have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  set x := g * a₀
  have hx0 : 0 ≤ x := mul_nonneg hg ha
  have hx_lt_one : x < 1 := hsharp.trans_le (sharpDataRadius_le_one hr)
  have hrad_id : (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 =
      1 + 2 * r - 2 * Real.sqrt (r * (1 + r)) := by
    have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have h3 : Real.sqrt (1 + r) * Real.sqrt r = Real.sqrt (r * (1 + r)) := by
      rw [← Real.sqrt_mul (by linarith), mul_comm]
    nlinarith
  have hdisc_pos : 0 < (1 - x) ^ 2 - 4 * r * x := by
    have h1 : x < 1 + 2 * r - 2 * Real.sqrt (r * (1 + r)) := by
      rwa [sharpDataRadius, hrad_id] at hsharp
    have h2 : 1 + 2 * r - x > 2 * Real.sqrt (r * (1 + r)) := by linarith
    have hsq : (2 * Real.sqrt (r * (1 + r))) ^ 2 < (1 + 2 * r - x) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (r * (1 + r))]
    have hsr : (2 * Real.sqrt (r * (1 + r))) ^ 2 = 4 * r * (1 + r) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  set Δ := (1 - x) ^ 2 - 4 * r * x
  set q := (1 + x - Real.sqrt Δ) / (2 * (1 + r))
  have hden_pos : 0 < 2 * (1 + r) := by linarith
  have hq_quad : (1 + r) * q ^ 2 - (1 + x) * q + x = 0 := by
    have hsd : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc_pos.le
    dsimp only [q]
    field_simp [hden_pos.ne']
    nlinarith
  have hq0 : 0 ≤ q := by
    refine div_nonneg ?_ hden_pos.le
    have : Δ ≤ (1 + x) ^ 2 := by dsimp only [Δ]; nlinarith
    have hle : Real.sqrt Δ ≤ 1 + x := by
      calc Real.sqrt Δ ≤ Real.sqrt ((1 + x) ^ 2) := Real.sqrt_le_sqrt this
        _ = 1 + x := Real.sqrt_sq (by linarith)
    linarith
  have hq_lt_crit : q < sharpContrastRadius r := by
    rw [sharpContrastRadius]
    have hstep1 : 1 - Real.sqrt (r / (1 + r)) =
        (1 + (1 + 2 * r - 2 * Real.sqrt (r * (1 + r)))) / (2 * (1 + r)) := by
      have hsr : Real.sqrt (r / (1 + r)) = Real.sqrt (r * (1 + r)) / (1 + r) := by
        rw [Real.sqrt_div hr, Real.sqrt_mul hr,
          div_eq_div_iff (Real.sqrt_pos.mpr (by linarith)).ne' (by linarith : (1 + r) ≠ 0)]
        have hsq : Real.sqrt (1 + r) * Real.sqrt (1 + r) = 1 + r := Real.mul_self_sqrt (by linarith)
        linear_combination -Real.sqrt r * hsq
      rw [hsr]
      field_simp [show (1 + r) ≠ 0 by linarith]
      ring
    rw [hstep1]
    have hlt1 : 1 + x < 1 + (1 + 2 * r - 2 * Real.sqrt (r * (1 + r))) := by
      have : x < 1 + 2 * r - 2 * Real.sqrt (r * (1 + r)) := by
        rwa [sharpDataRadius, hrad_id] at hsharp
      linarith
    have hsd_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hdisc_pos
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hq_lt_one : q < 1 := hq_lt_crit.trans_le (sharpContrastRadius_le_one r)
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  set w := q / g
  set B := U₀ / (1 - q)
  have hgw : g * w = q := mul_div_cancel₀ q hgpos.ne'
  refine ⟨w, B, div_nonneg hq0 hgpos.le, div_nonneg hU h1mq_pos.le, by rwa [hgw], by rwa [hgw],
    ?_, ?_, ?_⟩
  · rw [hgw]
    dsimp only [B]
    field_simp [h1mq_pos.ne']
    ring
  · have hBmU : B - U₀ = q * U₀ / (1 - q) := by
      dsimp only [B]
      field_simp [h1mq_pos.ne']
      ring
    rw [hBmU]
    have key : g * (w - a₀) = g * (m * w * (q * U₀ / (1 - q))) := by
      have h1 : g * (w - a₀) = q - x := by rw [mul_sub, hgw]
      have h2 : g * (m * w * (q * U₀ / (1 - q))) = r * q ^ 2 / (1 - q) := by
        calc g * (m * w * (q * U₀ / (1 - q)))
            = (m * U₀) * ((g * w) * q) / (1 - q) := by ring
          _ = r * q ^ 2 / (1 - q) := by rw [hgw]; ring
      rw [h1, h2, eq_div_iff h1mq_pos.ne']
      linarith [hq_quad]
    have := mul_left_cancel₀ hgpos.ne' key
    linarith
  · rw [hgw]
    have hnum : m * g * U₀ * w * (2 - q) = r * q * (2 - q) := by
      calc m * g * U₀ * w * (2 - q) = (m * U₀) * (g * w) * (2 - q) := by ring
        _ = r * q * (2 - q) := by rw [hgw]
    rw [hnum, div_lt_one (sq_pos_of_pos h1mq_pos)]
    have h1mq_gt : Real.sqrt (r / (1 + r)) < 1 - q := by
      rw [sharpContrastRadius] at hq_lt_crit; linarith
    have hsq : r / (1 + r) < (1 - q) ^ 2 := by
      calc r / (1 + r) = Real.sqrt (r / (1 + r)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (1 - q) ^ 2 := pow_lt_pow_left₀ h1mq_gt (Real.sqrt_nonneg _) two_ne_zero
    have hmul : r < (1 - q) ^ 2 * (1 + r) := (div_lt_iff₀ (by linarith)).mp hsq
    nlinarith

/-- Partial-sum majorant bound for the Closed-Form Inverse Born Series. -/
lemma invBorn_partial_sum_le (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (ϕ : F) {w B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hBeq : B = ‖S.u₀‖ + ‖S.G‖ * w * B)
    (hweq : w = ‖K₁_inv ϕ‖ + ‖K₁_inv‖ * ‖S.M‖ * w * (B - ‖S.u₀‖)) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ n‖ ≤ B) ∧
      (∑ n ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ n‖ ≤ w) := by
  intro N
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, invBornField_zero, invBornTerm_zero]
    have hBU : ‖S.u₀‖ ≤ B := by
      have hnn : 0 ≤ ‖S.G‖ * w * B := by positivity
      linarith
    have hwA : ‖K₁_inv ϕ‖ ≤ w := by
      have : 0 ≤ ‖K₁_inv‖ * ‖S.M‖ * w * (B - ‖S.u₀‖) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hBU)
      linarith
    exact ⟨hBU, hwA⟩
  | succ N ih =>
    obtain ⟨hB_prev, hw_prev⟩ := ih
    have hB_next : ∑ n ∈ Finset.range (N + 2), ‖S.invBornField K₁_inv ϕ n‖ ≤ B := by
      rw [Finset.sum_range_succ', invBornField_zero]
      have htail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ (k + 1)‖ ≤
          ‖S.G‖ * w * B := by
        calc ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ (k + 1)‖
            ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
                ‖S.G‖ * ‖S.invBornTerm K₁_inv ϕ j‖ * ‖S.invBornField K₁_inv ϕ (k - j)‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [invBornField_succ]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              exact (S.G.le_opNorm₂ _ _).trans (le_of_eq (by ring))
          _ = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                (fun p => p.1 + p.2 < N + 1),
                ‖S.G‖ * ‖S.invBornTerm K₁_inv ϕ p.1‖ * ‖S.invBornField K₁_inv ϕ p.2‖ :=
              sum_range_cauchy_eq_filter
                (fun i j => ‖S.G‖ * ‖S.invBornTerm K₁_inv ϕ i‖ *
                  ‖S.invBornField K₁_inv ϕ j‖) (N + 1)
          _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
                ‖S.G‖ * ‖S.invBornTerm K₁_inv ϕ p.1‖ * ‖S.invBornField K₁_inv ϕ p.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                positivity
          _ = ‖S.G‖ * (∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ i‖) *
                (∑ j ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ j‖) := by
              rw [Finset.sum_product]
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ ‖S.G‖ * w * B := by
              have hnn1 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ i‖ :=
                Finset.sum_nonneg fun _ _ => norm_nonneg _
              gcongr
      linarith
    refine ⟨hB_next, ?_⟩
    rw [Finset.sum_range_succ', invBornTerm_zero]
    have hB_tail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ (k + 1)‖ ≤
        B - ‖S.u₀‖ := by
      have hsplit := Finset.sum_range_succ' (fun n => ‖S.invBornField K₁_inv ϕ n‖) (N + 1)
      rw [invBornField_zero] at hsplit
      linarith
    have hw_tail : ∑ k ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ (k + 1)‖ ≤
        ‖K₁_inv‖ * ‖S.M‖ * w * (B - ‖S.u₀‖) := by
      calc ∑ k ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ (k + 1)‖
          ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
              ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ j‖ *
                ‖S.invBornField K₁_inv ϕ (k - j + 1)‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [invBornTerm_succ, norm_neg]
            refine (K₁_inv.le_opNorm _).trans ?_
            calc ‖K₁_inv‖ * ‖∑ j ∈ Finset.range (k + 1),
                    S.M (S.invBornTerm K₁_inv ϕ j) (S.invBornField K₁_inv ϕ (k + 1 - j))‖
                ≤ ‖K₁_inv‖ * ∑ j ∈ Finset.range (k + 1),
                    ‖S.M (S.invBornTerm K₁_inv ϕ j) (S.invBornField K₁_inv ϕ (k + 1 - j))‖ := by
                  gcongr; exact norm_sum_le _ _
              _ = ∑ j ∈ Finset.range (k + 1),
                    ‖K₁_inv‖ * ‖S.M (S.invBornTerm K₁_inv ϕ j)
                      (S.invBornField K₁_inv ϕ (k + 1 - j))‖ := Finset.mul_sum _ _ _
              _ ≤ ∑ j ∈ Finset.range (k + 1),
                    ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ j‖ *
                      ‖S.invBornField K₁_inv ϕ (k - j + 1)‖ := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hidx : k + 1 - j = k - j + 1 := by
                    have := Finset.mem_range.mp hj; omega
                  rw [hidx]
                  have hM := S.M.le_opNorm₂ (S.invBornTerm K₁_inv ϕ j)
                    (S.invBornField K₁_inv ϕ (k - j + 1))
                  calc ‖K₁_inv‖ * ‖S.M (S.invBornTerm K₁_inv ϕ j)
                          (S.invBornField K₁_inv ϕ (k - j + 1))‖
                      ≤ ‖K₁_inv‖ * (‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ j‖ *
                          ‖S.invBornField K₁_inv ϕ (k - j + 1)‖) := by gcongr
                    _ = ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ j‖ *
                          ‖S.invBornField K₁_inv ϕ (k - j + 1)‖ := by ring
        _ = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p => p.1 + p.2 < N + 1),
              ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ p.1‖ *
                ‖S.invBornField K₁_inv ϕ (p.2 + 1)‖ :=
            sum_range_cauchy_eq_filter
              (fun i j => ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ i‖ *
                ‖S.invBornField K₁_inv ϕ (j + 1)‖) (N + 1)
        _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
              ‖K₁_inv‖ * ‖S.M‖ * ‖S.invBornTerm K₁_inv ϕ p.1‖ *
                ‖S.invBornField K₁_inv ϕ (p.2 + 1)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              positivity
        _ = ‖K₁_inv‖ * ‖S.M‖ *
              (∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ i‖) *
              (∑ j ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ (j + 1)‖) := by
            rw [Finset.sum_product]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ ‖K₁_inv‖ * ‖S.M‖ * w * (B - ‖S.u₀‖) := by
            have hnn1 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖S.invBornTerm K₁_inv ϕ i‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            have hnn2 : 0 ≤ ∑ j ∈ Finset.range (N + 1), ‖S.invBornField K₁_inv ϕ (j + 1)‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            gcongr
    linarith

/-- **Absolute convergence and exact Lippmann–Schwinger fixed-point theorem for the Closed-Form
Inverse Born Series.** Whenever `‖G‖ · ‖K₁⁺ ϕ‖ < (√(1 + r) - √r)²` (`r = ‖K₁⁺‖ · ‖M‖ · ‖u₀‖`):
1. Both `η_n(ϕ)` and `u_n(ϕ)` are absolutely summable, with `‖G‖ · ‖η_*‖ < sharpContrastRadius r`;
2. `u_* = totalField η_*` solves the exact Lippmann–Schwinger equation for `η_*`;
3. `η_*` satisfies the exact nonlinear fixed-point equation
   `η_* = K₁⁺ ϕ - K₁⁺ (nonlinearPart η_*)` (requiring NO surjectivity of `K₁`!). -/
theorem invBorn_converges_and_fixedPoint [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) {ϕ : F}
    (hϕ : ‖S.G‖ * ‖K₁_inv ϕ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)) :
    Summable (fun n => ‖S.invBornTerm K₁_inv ϕ n‖) ∧
    Summable (fun n => ‖S.invBornField K₁_inv ϕ n‖) ∧
    ‖S.G‖ * ‖S.invBornSum K₁_inv ϕ‖ < sharpContrastRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) ∧
    S.invBornFieldSum K₁_inv ϕ = S.totalField (S.invBornSum K₁_inv ϕ) ∧
    S.invBornSum K₁_inv ϕ = K₁_inv ϕ - K₁_inv (S.nonlinearPart (S.invBornSum K₁_inv ϕ)) := by
  have hm : 0 ≤ ‖K₁_inv‖ * ‖S.M‖ := by positivity
  obtain ⟨w, B, hw, hB, hgw_crit, _, hBeq, hweq, _⟩ :=
    exists_majorant_root (norm_nonneg S.G) hm (norm_nonneg S.u₀) (norm_nonneg (K₁_inv ϕ)) hϕ
  have hpart := S.invBorn_partial_sum_le K₁_inv ϕ hw hB hBeq hweq
  have hsum_u_abs : Summable fun n => ‖S.invBornField K₁_inv ϕ n‖ := by
    refine summable_of_sum_range_le (c := B) (fun _ => norm_nonneg _) fun N => ?_
    cases N with
    | zero => simpa using hB
    | succ N => exact (hpart N).1
  have hsum_η_abs : Summable fun n => ‖S.invBornTerm K₁_inv ϕ n‖ := by
    refine summable_of_sum_range_le (c := w) (fun _ => norm_nonneg _) fun N => ?_
    cases N with
    | zero => simpa using hw
    | succ N => exact (hpart N).2
  have hη_le_w : ‖S.invBornSum K₁_inv ϕ‖ ≤ w := by
    calc ‖S.invBornSum K₁_inv ϕ‖
        ≤ ∑' n, ‖S.invBornTerm K₁_inv ϕ n‖ := norm_tsum_le_tsum_norm hsum_η_abs
      _ ≤ w := hsum_η_abs.tsum_le_of_sum_range_le fun N => by
          cases N with
          | zero => simpa using hw
          | succ N => exact (hpart N).2
  have hgη_crit : ‖S.G‖ * ‖S.invBornSum K₁_inv ϕ‖ <
      sharpContrastRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) :=
    lt_of_le_of_lt (by gcongr) hgw_crit
  have hgη1 : ‖S.G‖ * ‖S.invBornSum K₁_inv ϕ‖ < 1 :=
    hgη_crit.trans_le (sharpContrastRadius_le_one _)
  have hhas_η : HasSum (S.invBornTerm K₁_inv ϕ) (S.invBornSum K₁_inv ϕ) :=
    hsum_η_abs.of_norm.hasSum
  have hhas_u : HasSum (S.invBornField K₁_inv ϕ) (S.invBornFieldSum K₁_inv ϕ) :=
    hsum_u_abs.of_norm.hasSum
  have hLS : S.invBornFieldSum K₁_inv ϕ =
      S.u₀ + S.G (S.invBornSum K₁_inv ϕ) (S.invBornFieldSum K₁_inv ϕ) := by
    have hcauchy := hasSum_bilinear_cauchy S.G hhas_η hhas_u hsum_η_abs hsum_u_abs
    have hshift : HasSum (fun n => S.invBornField K₁_inv ϕ (n + 1))
        (S.G (S.invBornSum K₁_inv ϕ) (S.invBornFieldSum K₁_inv ϕ)) := by
      refine hcauchy.congr_fun fun n => ?_
      rw [invBornField_succ]
    have hu_eq := hhas_u.tsum_eq
    rw [hsum_u_abs.of_norm.tsum_eq_zero_add, invBornField_zero, hshift.tsum_eq] at hu_eq
    exact hu_eq.symm
  have hu_eq_tf : S.invBornFieldSum K₁_inv ϕ = S.totalField (S.invBornSum K₁_inv ϕ) :=
    S.lippmannSchwinger_unique hgη1 hLS
  have hsum_u1_abs : Summable fun n => ‖S.invBornField K₁_inv ϕ (n + 1)‖ :=
    hsum_u_abs.comp_injective Nat.succ_injective
  have hhas_u1 : HasSum (fun n => S.invBornField K₁_inv ϕ (n + 1))
      (S.invBornFieldSum K₁_inv ϕ - S.u₀) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hhas_u
    simpa [Finset.sum_range_one, invBornField_zero] using h1
  have hM_cauchy := hasSum_bilinear_cauchy S.M hhas_η hhas_u1 hsum_η_abs hsum_u1_abs
  have hM_eq : S.M (S.invBornSum K₁_inv ϕ) (S.invBornFieldSum K₁_inv ϕ - S.u₀) =
      S.nonlinearPart (S.invBornSum K₁_inv ϕ) := by
    rw [nonlinearPart, ← hu_eq_tf]
    congr 1
    exact (eq_sub_of_add_eq' hLS.symm).symm
  have hK_tail : HasSum (fun n => S.invBornTerm K₁_inv ϕ (n + 1))
      (-K₁_inv (S.nonlinearPart (S.invBornSum K₁_inv ϕ))) := by
    rw [← hM_eq]
    have h1 := (K₁_inv.hasSum hM_cauchy).neg
    refine h1.congr_fun fun n => ?_
    rw [invBornTerm_succ]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have : n + 1 - j = n - j + 1 := by have := Finset.mem_range.mp hj; omega
    rw [this]
  have hfp : S.invBornSum K₁_inv ϕ =
      K₁_inv ϕ - K₁_inv (S.nonlinearPart (S.invBornSum K₁_inv ϕ)) := by
    have h := hhas_η.tsum_eq
    rw [hsum_η_abs.of_norm.tsum_eq_zero_add, invBornTerm_zero, hK_tail.tsum_eq] at h
    rw [sub_eq_add_neg]
    exact h.symm
  exact ⟨hsum_η_abs, hsum_u_abs, hgη_crit, hu_eq_tf, hfp⟩

/-- **Exact Closed-Form Nonlinear Inversion Theorem (data-ball version).**
Suppose `K₁⁺` is a bounded left inverse of the first-Born operator `K₁` (`K₁⁺ (K₁ η) = η`).
Then for EVERY contrast `η` in the critical Lippmann–Schwinger ball
`‖G‖ · ‖η‖ < 1 - √(r / (1 + r))` whose exact nonlinear scattering data `ϕ = Φ(η)` satisfies
`‖G‖ · ‖K₁⁺ ϕ‖ < (√(1 + r) - √r)²` (`r = ‖K₁⁺‖ · ‖M‖ · ‖u₀‖`), the Closed-Form Inverse Born
Series converges absolutely and recovers `η` **exactly**:
`HasSum (invBornTerm S K₁⁺ (Φ η)) η`. -/
theorem inverseBornSeries_recovers_of_data_bound [CompleteSpace E] [CompleteSpace U]
    [CompleteSpace F] (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (hleft : ∀ x : E, K₁_inv (S.firstBorn x) = x) {η : E}
    (hη_ball : ‖S.G‖ * ‖η‖ < sharpContrastRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖))
    (hdata : ‖S.G‖ * ‖K₁_inv (S.forwardMap η)‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)) :
    HasSum (S.invBornTerm K₁_inv (S.forwardMap η)) η := by
  obtain ⟨hsum_abs, _, hηstar_ball, _, hfp_star⟩ :=
    S.invBorn_converges_and_fixedPoint K₁_inv hdata
  set ηstar := S.invBornSum K₁_inv (S.forwardMap η)
  suffices heq : ηstar = η by
    have hhs : HasSum (S.invBornTerm K₁_inv (S.forwardMap η)) ηstar := hsum_abs.of_norm.hasSum
    rwa [heq] at hhs
  set r := ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  have hη1 : ‖S.G‖ * ‖η‖ < 1 := hη_ball.trans_le (sharpContrastRadius_le_one r)
  have hfp_true : η = K₁_inv (S.forwardMap η) - K₁_inv (S.nonlinearPart η) := by
    rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hη1, map_add, hleft η, add_sub_cancel_right]
  set R := max ‖ηstar‖ ‖η‖
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_right _ _)
  have hgR_crit : ‖S.G‖ * R < sharpContrastRadius r := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg S.G)]
    exact max_lt hηstar_ball hη_ball
  have hgR1 : ‖S.G‖ * R < 1 := hgR_crit.trans_le (sharpContrastRadius_le_one r)
  have h1m_pos : 0 < 1 - ‖S.G‖ * R := sub_pos.mpr hgR1
  have hL_lt_one : ‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
      (1 - ‖S.G‖ * R) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos h1m_pos)]
    have hgt : Real.sqrt (r / (1 + r)) < 1 - ‖S.G‖ * R := by
      rw [sharpContrastRadius] at hgR_crit; linarith
    have hsq : r / (1 + r) < (1 - ‖S.G‖ * R) ^ 2 := by
      calc r / (1 + r) = Real.sqrt (r / (1 + r)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (1 - ‖S.G‖ * R) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hmul : r < (1 - ‖S.G‖ * R) ^ 2 * (1 + r) := (div_lt_iff₀ (by linarith)).mp hsq
    have hlhs : ‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) =
        r * (‖S.G‖ * R) * (2 - ‖S.G‖ * R) := by dsimp only [r]; ring
    rw [hlhs]; nlinarith
  have hdiff : ‖ηstar - η‖ ≤
      (‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2) *
        ‖ηstar - η‖ := by
    have hsub : ηstar - η = -K₁_inv (S.nonlinearPart ηstar - S.nonlinearPart η) := by
      calc ηstar - η
          = (K₁_inv (S.forwardMap η) - K₁_inv (S.nonlinearPart ηstar)) -
              (K₁_inv (S.forwardMap η) - K₁_inv (S.nonlinearPart η)) := by
            rw [← hfp_star, ← hfp_true]
        _ = -K₁_inv (S.nonlinearPart ηstar - S.nonlinearPart η) := by rw [map_sub]; abel
    calc ‖ηstar - η‖
        = ‖K₁_inv (S.nonlinearPart ηstar - S.nonlinearPart η)‖ := by rw [hsub, norm_neg]
      _ ≤ ‖K₁_inv‖ * ‖S.nonlinearPart ηstar - S.nonlinearPart η‖ := K₁_inv.le_opNorm _
      _ ≤ ‖K₁_inv‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
            (1 - ‖S.G‖ * R) ^ 2 * ‖ηstar - η‖) := by
          gcongr
          exact S.norm_nonlinearPart_sub_le hR_nn hgR1 (le_max_left _ _) (le_max_right _ _)
      _ = (‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
            (1 - ‖S.G‖ * R) ^ 2) * ‖ηstar - η‖ := by ring
  have hzero : ‖ηstar - η‖ = 0 := by nlinarith [norm_nonneg (ηstar - η)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

lemma sharpDataRadius_le_sharpContrastRadius {r : ℝ} (hr : 0 ≤ r) :
    sharpDataRadius r ≤ sharpContrastRadius r := by
  rw [sharpDataRadius, sharpContrastRadius]
  have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hprod : Real.sqrt (1 + r) * Real.sqrt r = Real.sqrt (r * (1 + r)) := by
    rw [← Real.sqrt_mul (by linarith), mul_comm]
  have hsr : Real.sqrt (r / (1 + r)) = Real.sqrt (r * (1 + r)) / (1 + r) := by
    rw [Real.sqrt_div hr, Real.sqrt_mul hr,
      div_eq_div_iff (Real.sqrt_pos.mpr (by linarith)).ne' (by linarith : (1 + r) ≠ 0)]
    have hsq : Real.sqrt (1 + r) * Real.sqrt (1 + r) = 1 + r := Real.mul_self_sqrt (by linarith)
    linear_combination -Real.sqrt r * hsq
  have hle : r ≤ Real.sqrt (r * (1 + r)) := by
    rw [Real.le_sqrt hr (by positivity)]; nlinarith
  have h1r_pos : 0 < 1 + r := by linarith
  rw [hsr]
  have hkey : (1 + r) * ((Real.sqrt (1 + r) - Real.sqrt r) ^ 2) ≤
      (1 + r) * (1 - Real.sqrt (r * (1 + r)) / (1 + r)) := by
    have hrhs : (1 + r) * (1 - Real.sqrt (r * (1 + r)) / (1 + r)) =
        1 + r - Real.sqrt (r * (1 + r)) := by field_simp [h1r_pos.ne']
    rw [hrhs]
    have hsq : (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 =
        1 + 2 * r - 2 * Real.sqrt (r * (1 + r)) := by nlinarith
    rw [hsq]
    have hge : 1 + 2 * r ≤ 2 * Real.sqrt (r * (1 + r)) + 1 := by linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt (r * (1 + r)) - 2 * r := by linarith
    nlinarith
  exact le_of_mul_le_mul_left hkey h1r_pos

/-- **Exact Closed-Form Nonlinear Inversion Theorem (pure contrast-ball version).**
Every contrast `η` satisfying the single explicit norm condition
`‖G‖ · ‖η‖ < sharpDataRadius r / 2` (`r = ‖K₁⁺‖ · ‖M‖ · ‖u₀‖`) is recovered in closed form
by the Inverse Born Series `HasSum (invBornTerm S K₁⁺ (Φ η)) η`. -/
theorem inverseBornSeries_recovers_of_contrast_bound [CompleteSpace E] [CompleteSpace U]
    [CompleteSpace F] (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E)
    (hleft : ∀ x : E, K₁_inv (S.firstBorn x) = x) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) / 2) :
    HasSum (S.invBornTerm K₁_inv (S.forwardMap η)) η := by
  set r := ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  set q := ‖S.G‖ * ‖η‖
  have hq0 : 0 ≤ q := by positivity
  have hx_pos : 0 < sharpDataRadius r := sharpDataRadius_pos hr
  have hx_le : sharpDataRadius r ≤ 1 := sharpDataRadius_le_one hr
  have hq_lt_x : q < sharpDataRadius r := by linarith
  have hq_lt_half : q < 1 / 2 := by linarith
  have hq1 : q < 1 := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hη_ball : q < sharpContrastRadius r :=
    hq_lt_x.trans_le (sharpDataRadius_le_sharpContrastRadius hr)
  have hdata : ‖S.G‖ * ‖K₁_inv (S.forwardMap η)‖ < sharpDataRadius r := by
    have hK_le : ‖K₁_inv (S.forwardMap η)‖ ≤
        ‖η‖ + ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q) := by
      rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, map_add, hleft η]
      calc ‖η + K₁_inv (S.nonlinearPart η)‖
          ≤ ‖η‖ + ‖K₁_inv (S.nonlinearPart η)‖ := norm_add_le _ _
        _ ≤ ‖η‖ + ‖K₁_inv‖ * ‖S.nonlinearPart η‖ := by gcongr; exact K₁_inv.le_opNorm _
        _ ≤ ‖η‖ + ‖K₁_inv‖ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q)) := by
            gcongr
            have := S.norm_forwardMap_sub_firstBorn_le hq1
            rwa [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, add_sub_cancel_left] at this
        _ = ‖η‖ + ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q) := by ring
    have hmul_le : ‖S.G‖ * ‖K₁_inv (S.forwardMap η)‖ ≤ q + r * q ^ 2 / (1 - q) := by
      calc ‖S.G‖ * ‖K₁_inv (S.forwardMap η)‖
          ≤ ‖S.G‖ * (‖η‖ + ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q)) := by gcongr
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
  exact S.inverseBornSeries_recovers_of_data_bound K₁_inv hleft hη_ball hdata

/-- **Exponential truncation error bound for the Closed-Form Inverse Born Series.**
If `0 < ρ < 1` and `‖G‖ · ‖K₁⁺ ϕ‖ < ρ · sharpDataRadius r`, then the `N`-term closed-form
Inverse Born partial sum approximates the exact reconstruction `invBornSum` with geometric
rate `ρ^{N + 1}`:
`‖η_*(ϕ) - ∑_{n < N} η_n(ϕ)‖ ≤ ρ^{N + 1} · ∑' n, ‖η_n(ρ⁻¹ • ϕ)‖`. -/
theorem norm_invBornSum_sub_partial_le [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) {ϕ : F} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hϕ : ‖S.G‖ * ‖K₁_inv ϕ‖ < ρ * sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)) (N : ℕ) :
    ‖S.invBornSum K₁_inv ϕ - ∑ n ∈ Finset.range N, S.invBornTerm K₁_inv ϕ n‖ ≤
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K₁_inv (((ρ⁻¹ : ℝ) : 𝕜) • ϕ) n‖ := by
  set ϕ' : F := ((ρ⁻¹ : ℝ) : 𝕜) • ϕ
  have hnorm_inv : ‖((ρ⁻¹ : ℝ) : 𝕜)‖ = ρ⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hρ0)]
  have hϕ' : ‖S.G‖ * ‖K₁_inv ϕ'‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) := by
    rw [map_smul, norm_smul, hnorm_inv]
    have : ‖S.G‖ * (ρ⁻¹ * ‖K₁_inv ϕ‖) = (‖S.G‖ * ‖K₁_inv ϕ‖) / ρ := by ring
    rw [this, div_lt_iff₀ hρ0]
    linarith
  have hsum' : Summable fun n => ‖S.invBornTerm K₁_inv ϕ' n‖ :=
    (S.invBorn_converges_and_fixedPoint K₁_inv hϕ').1
  have hϕ_rad : ‖S.G‖ * ‖K₁_inv ϕ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) := by
    have hpos := sharpDataRadius_pos (by positivity : 0 ≤ ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)
    nlinarith
  have hsum : Summable fun n => ‖S.invBornTerm K₁_inv ϕ n‖ :=
    (S.invBorn_converges_and_fixedPoint K₁_inv hϕ_rad).1
  have hscale : ∀ n : ℕ, ‖S.invBornTerm K₁_inv ϕ n‖ =
      ρ ^ (n + 1) * ‖S.invBornTerm K₁_inv ϕ' n‖ := by
    intro n
    have hEq : ϕ = ((ρ : ℝ) : 𝕜) • ϕ' := by
      dsimp only [ϕ']
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hρ0.ne', RCLike.ofReal_one, one_smul]
    conv_lhs => rw [hEq]
    rw [(S.invBornPair_smul K₁_inv ((ρ : ℝ) : 𝕜) ϕ' n).2, norm_smul, norm_pow,
      RCLike.norm_ofReal, abs_of_pos hρ0]
  have htail_eq : S.invBornSum K₁_inv ϕ - ∑ n ∈ Finset.range N, S.invBornTerm K₁_inv ϕ n =
      ∑' k : ℕ, S.invBornTerm K₁_inv ϕ (k + N) := by
    have h := hsum.of_norm.sum_add_tsum_nat_add N
    exact (eq_sub_of_add_eq' h).symm
  have hsum_tail : Summable fun k => ‖S.invBornTerm K₁_inv ϕ (k + N)‖ :=
    (summable_nat_add_iff N).mpr hsum
  have hsum_tail' : Summable fun k => ρ ^ (N + 1) * ‖S.invBornTerm K₁_inv ϕ' (k + N)‖ :=
    ((summable_nat_add_iff N).mpr hsum').mul_left (ρ ^ (N + 1))
  rw [htail_eq]
  calc ‖∑' k : ℕ, S.invBornTerm K₁_inv ϕ (k + N)‖
      ≤ ∑' k : ℕ, ‖S.invBornTerm K₁_inv ϕ (k + N)‖ := norm_tsum_le_tsum_norm hsum_tail
    _ ≤ ∑' k : ℕ, ρ ^ (N + 1) * ‖S.invBornTerm K₁_inv ϕ' (k + N)‖ := by
        refine hsum_tail.tsum_le_tsum (fun k => ?_) hsum_tail'
        rw [hscale (k + N)]
        have hpow : ρ ^ (k + N + 1) ≤ ρ ^ (N + 1) :=
          pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
        gcongr
    _ = ρ ^ (N + 1) * ∑' k : ℕ, ‖S.invBornTerm K₁_inv ϕ' (k + N)‖ := tsum_mul_left
    _ ≤ ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K₁_inv ϕ' n‖ := by
        have hsplit := hsum'.sum_add_tsum_nat_add N
        have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, ‖S.invBornTerm K₁_inv ϕ' n‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Lipschitz stability of the Closed-Form Inverse Born Series reconstruction.**
For any two scattering datasets `ϕ₁, ϕ₂` within the sharp data radius
`‖G‖ · ‖K₁⁺ ϕᵢ‖ < sharpDataRadius r`, the reconstructions `η₁, η₂` satisfy
`(1 - L) · ‖η₁ - η₂‖ ≤ ‖K₁⁺(ϕ₁ - ϕ₂)‖` with strict contraction constant `L < 1` determined by
`R = max ‖η₁‖ ‖η₂‖`. -/
theorem norm_invBornSum_sub_le [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K₁_inv : F →L[𝕜] E) {ϕ₁ ϕ₂ : F}
    (h₁ : ‖S.G‖ * ‖K₁_inv ϕ₁‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖))
    (h₂ : ‖S.G‖ * ‖K₁_inv ϕ₂‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)) :
    let R := max ‖S.invBornSum K₁_inv ϕ₁‖ ‖S.invBornSum K₁_inv ϕ₂‖
    let L := ‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    L < 1 ∧ ‖S.invBornSum K₁_inv ϕ₁ - S.invBornSum K₁_inv ϕ₂‖ ≤
      (1 - L)⁻¹ * ‖K₁_inv (ϕ₁ - ϕ₂)‖ := by
  obtain ⟨_, _, hη1_crit, _, hfp1⟩ := S.invBorn_converges_and_fixedPoint K₁_inv h₁
  obtain ⟨_, _, hη2_crit, _, hfp2⟩ := S.invBorn_converges_and_fixedPoint K₁_inv h₂
  set η₁ := S.invBornSum K₁_inv ϕ₁
  set η₂ := S.invBornSum K₁_inv ϕ₂
  set R := max ‖η₁‖ ‖η₂‖
  set r := ‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖
  set L := ‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
  have hr : 0 ≤ r := by positivity
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hgR_crit : ‖S.G‖ * R < sharpContrastRadius r := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg S.G)]
    exact max_lt hη1_crit hη2_crit
  have hgR1 : ‖S.G‖ * R < 1 := hgR_crit.trans_le (sharpContrastRadius_le_one r)
  have h1m_pos : 0 < 1 - ‖S.G‖ * R := sub_pos.mpr hgR1
  have hL_lt : L < 1 := by
    dsimp only [L]
    rw [div_lt_one (sq_pos_of_pos h1m_pos)]
    have hgt : Real.sqrt (r / (1 + r)) < 1 - ‖S.G‖ * R := by
      rw [sharpContrastRadius] at hgR_crit; linarith
    have hsq : r / (1 + r) < (1 - ‖S.G‖ * R) ^ 2 := by
      calc r / (1 + r) = Real.sqrt (r / (1 + r)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (1 - ‖S.G‖ * R) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hmul : r < (1 - ‖S.G‖ * R) ^ 2 * (1 + r) := (div_lt_iff₀ (by linarith)).mp hsq
    have hlhs : ‖K₁_inv‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) =
        r * (‖S.G‖ * R) * (2 - ‖S.G‖ * R) := by dsimp only [r]; ring
    rw [hlhs]; nlinarith
  refine ⟨hL_lt, ?_⟩
  have hdiff_eq : η₁ - η₂ =
      K₁_inv (ϕ₁ - ϕ₂) - K₁_inv (S.nonlinearPart η₁ - S.nonlinearPart η₂) := by
    rw [map_sub, map_sub]; nth_rw 1 [hfp1, hfp2]; abel
  have hstep : ‖η₁ - η₂‖ ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ + L * ‖η₁ - η₂‖ := by
    calc ‖η₁ - η₂‖
        = ‖K₁_inv (ϕ₁ - ϕ₂) - K₁_inv (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ :=
          congrArg norm hdiff_eq
      _ ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ + ‖K₁_inv (S.nonlinearPart η₁ - S.nonlinearPart η₂)‖ :=
          norm_sub_le _ _
      _ ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ + ‖K₁_inv‖ * ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖ := by
          gcongr; exact K₁_inv.le_opNorm _
      _ ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ + L * ‖η₁ - η₂‖ := by
          have hlip := S.norm_nonlinearPart_sub_le hR_nn hgR1 (le_max_left _ _) (le_max_right _ _)
          have hmul : ‖K₁_inv‖ * ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖ ≤ L * ‖η₁ - η₂‖ := by
            calc ‖K₁_inv‖ * ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖
                ≤ ‖K₁_inv‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
                    (1 - ‖S.G‖ * R) ^ 2 * ‖η₁ - η₂‖) := by gcongr
              _ = L * ‖η₁ - η₂‖ := by dsimp only [L]; ring
          linarith
  have h1mL_pos : 0 < 1 - L := sub_pos.mpr hL_lt
  have hmul_le : (1 - L) * ‖η₁ - η₂‖ ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ := by linarith
  calc ‖η₁ - η₂‖
      ≤ ‖K₁_inv (ϕ₁ - ϕ₂)‖ / (1 - L) := (le_div_iff₀' h1mL_pos).mpr hmul_le
    _ = (1 - L)⁻¹ * ‖K₁_inv (ϕ₁ - ϕ₂)‖ := by ring

end LippmannSchwingerSystem

/-! ### Section 4: Fourier Diffraction Theorem and Ewald-Ball Coverage in `ℝᵈ` -/

section FourierDiffraction

open FourierTransform

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- **First-Born far-field scattering amplitude in `ℝᵈ`:**
for wavenumber `k`, scattering contrast `η : ℝᵈ → ℂ`, observation direction `ω`, and incident
wave direction `θ`, `bornAmplitude k η ω θ = 𝓕 η ((k / (2π)) • (ω - θ))`. -/
noncomputable def bornAmplitude (k : ℝ) (η : ℝᵈ → ℂ) (ω θ : ℝᵈ) : ℂ :=
  𝓕 η ((k / (2 * Real.pi)) • (ω - θ))

/-- **Fourier Diffraction Theorem (integral identity):**
for wavenumber `k`, `bornAmplitude k η ω θ = ∫ x, exp (-i k ⟨x, ω - θ⟩) * η(x) dx`. -/
theorem bornAmplitude_eq_integral (k : ℝ) (η : ℝᵈ → ℂ) (ω θ : ℝᵈ) :
    bornAmplitude k η ω θ =
      ∫ x : ℝᵈ, Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω - θ⟫ : ℂ))) * η x := by
  rw [bornAmplitude, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨0, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- **Ewald-Ball Coverage Theorem (`d ≥ 2`):**
Every momentum-transfer vector `ξ ∈ closedBall (0 : ℝᵈ) (2 * k)` (`k > 0`) is realized by an
explicit pair of unit scattering directions `ω, θ ∈ S^{d-1}` with `k • (ω - θ) = ξ`. -/
theorem ewald_ball_coverage (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k) {ξ : ℝᵈ} (hξ : ‖ξ‖ ≤ 2 * k) :
    ∃ ω θ : ℝᵈ, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ k • (ω - θ) = ξ := by
  have hex_orth : ∃ e : ℝᵈ, ‖e‖ = 1 ∧ ⟪ξ, e⟫ = 0 := by
    set S : Submodule ℝ ℝᵈ := Submodule.span ℝ {ξ}
    have hfin : Module.finrank ℝ S ≤ 1 := by
      simpa using finrank_span_le_card ({ξ} : Set ℝᵈ)
    have htot : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
      simpa [finrank_euclideanSpace, Fintype.card_fin] using
        Submodule.finrank_add_finrank_orthogonal S
    have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
    have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : Sᗮ)
    have hv_ne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn_pos),
        inv_mul_cancel₀ hvn_pos.ne']
    · rw [real_inner_smul_right, hv ξ (Submodule.subset_span (Set.mem_singleton ξ)), mul_zero]
  obtain ⟨e, he_norm, he_orth⟩ := hex_orth
  set u : ℝᵈ := (2 * k)⁻¹ • ξ
  set t : ℝ := ‖ξ‖ / (2 * k)
  have hu_norm : ‖u‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * k))]
    dsimp only [t]
    ring
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 2 * k)).mpr hξ
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hu_orth : ⟪u, s • e⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero]
  refine ⟨u + s • e, -u + s • e, ?_, ?_, ?_⟩
  · have hsq : ‖u + s • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, hu_orth, mul_zero, add_zero, hu_norm, norm_smul, Real.norm_eq_abs,
        he_norm, mul_one, sq_abs, hs_sq]
      ring
    nlinarith [norm_nonneg (u + s • e)]
  · have hsq : ‖-u + s • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_neg_left, hu_orth, neg_zero, mul_zero, add_zero, norm_neg,
        hu_norm, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs, hs_sq]
      ring
    nlinarith [norm_nonneg (-u + s • e)]
  · have hsub : (u + s • e) - (-u + s • e) = (2 : ℝ) • u := by
      rw [two_smul]; abel
    rw [hsub, smul_smul, show k * 2 = 2 * k by ring]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * k) ≠ 0), one_smul]

/-- **Ewald-ball Fourier sampling theorem (`d ≥ 2`):**
Every spatial frequency `ζ` in the Ewald ball `‖ζ‖ ≤ k / π` is measured directly by
`bornAmplitude k η ω θ` for unit directions `ω, θ ∈ S^{d-1}`. -/
theorem bornAmplitude_recovers_fourier_on_ewaldBall (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k)
    (η : ℝᵈ → ℂ) {ζ : ℝᵈ} (hζ : ‖ζ‖ ≤ k / Real.pi) :
    ∃ ω θ : ℝᵈ, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ bornAmplitude k η ω θ = 𝓕 η ζ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piζ : ‖(2 * Real.pi) • ζ‖ ≤ 2 * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have := (le_div_iff₀ hpi).mp hζ
    linarith
  obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage hd hk h2piζ
  refine ⟨ω, θ, hω, hθ, ?_⟩
  rw [bornAmplitude]
  refine congrArg (𝓕 η) ?_
  calc (k / (2 * Real.pi)) • (ω - θ)
      = (2 * Real.pi)⁻¹ • (k • (ω - θ)) := by rw [smul_smul]; ring_nf
    _ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) := by rw [hcov]
    _ = ζ := by rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

/-- **Closed-form first-Born diffraction tomography inversion for Ewald-bandlimited scatterers:**
If two Schwartz scatterers `η₁, η₂ ∈ 𝓢(ℝᵈ, ℂ)` (`d ≥ 2`) are bandlimited to the Ewald ball
`‖ζ‖ ≤ k / π` and produce identical first-Born far-field amplitudes on `S^{d-1} × S^{d-1}`, then
`η₁ = η₂` identically. -/
theorem eq_of_bornAmplitude_eq_of_ewaldBandlimited (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k)
    {η₁ η₂ : 𝓢(ℝᵈ, ℂ)}
    (hsupp₁ : ∀ ζ : ℝᵈ, k / Real.pi < ‖ζ‖ → 𝓕 (⇑η₁) ζ = 0)
    (hsupp₂ : ∀ ζ : ℝᵈ, k / Real.pi < ‖ζ‖ → 𝓕 (⇑η₂) ζ = 0)
    (hamp : ∀ ω θ : ℝᵈ, ‖ω‖ = 1 → ‖θ‖ = 1 →
      bornAmplitude k (⇑η₁) ω θ = bornAmplitude k (⇑η₂) ω θ) :
    η₁ = η₂ := by
  have hF : (𝓕 η₁ : 𝓢(ℝᵈ, ℂ)) = 𝓕 η₂ := by
    ext ζ
    change 𝓕 (⇑η₁) ζ = 𝓕 (⇑η₂) ζ
    by_cases hζ : ‖ζ‖ ≤ k / Real.pi
    · have h2piζ : ‖(2 * Real.pi) • ζ‖ ≤ 2 * k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have := (le_div_iff₀ Real.pi_pos).mp hζ
        linarith
      obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage hd hk h2piζ
      have hfreq : (k / (2 * Real.pi)) • (ω - θ) = ζ := by
        calc (k / (2 * Real.pi)) • (ω - θ)
            = (2 * Real.pi)⁻¹ • (k • (ω - θ)) := by rw [smul_smul]; ring_nf
          _ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) := by rw [hcov]
          _ = ζ := by rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]
      have h := hamp ω θ hω hθ
      rwa [bornAmplitude, bornAmplitude, hfreq] at h
    · push Not at hζ
      exact (hsupp₁ ζ hζ).trans (hsupp₂ ζ hζ).symm
  calc η₁ = 𝓕⁻ (𝓕 η₁) := (fourierInv_fourier_eq η₁).symm
    _ = 𝓕⁻ (𝓕 η₂) := by rw [hF]
    _ = η₂ := fourierInv_fourier_eq η₂

end FourierDiffraction

end MathlibExt.Analysis.Scattering.InverseBornSeries
