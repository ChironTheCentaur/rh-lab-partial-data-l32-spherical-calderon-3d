/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock

/-!
# Refutation of the Berger–Coburn heat-flow conjecture on the Fock space

We disprove the Berger–Coburn conjecture on the Fock space `F²(ℂ, dμ)` by constructing an
admissible measurable symbol `g : ℂ → ℂ` (meaning `g k_a ∈ L²(dμ)` for every normalized coherent
state `k_a`) whose Toeplitz form `T_g` is bounded on the span of the coherent states while its
`t = 1/4` heat transform `H_{1/4} g` is unbounded.

## Method

Starting from the Berger–Coburn blocks `g_R = blockSymbol R` (`BergerCoburnBlock`), each block
satisfies `H_{1/4} g_R(0) = 1`, `|g_R| ≤ e^{R²}`, and Toeplitz bound `√2 / R`. By Fubini's
theorem and the Riemann–Lebesgue lemma (`tendsto_integral_exp_inner_smul_cocompact`), each
`g_R(z)` decays to `0` as `|z| → ∞`. Truncating `g_{R_n}` to a large disk `B(0, L_n)` outside
which `|g_{R_n}| ≤ ε_n` perturbs both the Toeplitz norm and `H_{1/4} g_{R_n}(0)` by at most `ε_n`.
Translating the compactly supported truncated blocks `(n + 1) h_n(· - a_n)` onto widely separated
disjoint disks `B(a_n, L_n)` yields a measurable symbol `g = ∑' n, (n + 1) h_n(· - a_n)` that:

* is admissible (`g k_a ∈ L²(dμ)` for all `a ∈ ℂ`),
* has bounded Toeplitz form (the sum of the Toeplitz norms is at most `1/2`),
* has unbounded heat transform (`‖H_{1/4} g(a_N)‖ ≥ (N + 1) / 2` for every `N`).

Reference: Sam Looi, *A counterexample to the Berger–Coburn conjecture*, arXiv:2601.20859 (2026);
C. A. Berger and L. A. Coburn, *Heat flow and Berezin–Toeplitz estimates*, Amer. J. Math. 116
(1994).
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation

open MeasureTheory Complex Filter Topology
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock

/-! ### Decay at infinity of `blockSymbol R` via Riemann–Lebesgue -/

/-- The plane wave `e_ξ(z) = e^{i⟨ξ, z⟩}` written as a Mathlib additive character. -/
theorem planeWave_eq_fourierChar (ξ z : ℂ) :
    planeWave ξ z = (Real.fourierChar (-(inner ℝ ξ ((-(2 * Real.pi)⁻¹ : ℝ) • z))) : ℂ) := by
  rw [planeWave, Real.fourierChar_apply, inner_smul_right, neg_mul, neg_neg]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The slice kernel `φ_R(u) = ∫_{η ∈ B_R} 1_{B_R}(u + η) e^{|u|²/4} dη`. -/
noncomputable def blockConvKernel (R : ℝ) (u : ℂ) : ℂ :=
  ∫ η in disk R, (disk R).indicator (fun _ => (Real.exp (‖u‖ ^ 2 / 4) : ℂ)) (u + η)

/-- `blockSymbol R` written as a single Fourier integral of `blockConvKernel R`. -/
theorem blockSymbol_eq_fourier (R : ℝ) (z : ℂ) :
    blockSymbol R z =
      ((blockArea R ^ 2)⁻¹ : ℝ) * ∫ u : ℂ, planeWave u z * blockConvKernel R u := by
  have h1 : ∫ p, blockAmp p * planeWave (p.1 - p.2) z ∂blockMeasure R =
      ∫ η in disk R, ∫ ξ in disk R, blockAmp (ξ, η) * planeWave (ξ - η) z := by
    rw [blockMeasure_eq_prod, integral_prod_symm]
    rw [← blockMeasure_eq_prod]
    refine (integrable_blockAmp R).norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have := continuous_blockAmp
      have := continuous_planeWave
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, norm_planeWave, mul_one]
  have h2 : ∀ η : ℂ, ∫ ξ in disk R, blockAmp (ξ, η) * planeWave (ξ - η) z =
      ∫ u : ℂ, (disk R).indicator
        (fun ξ => (Real.exp (‖u‖ ^ 2 / 4) : ℂ) * planeWave u z) (u + η) := by
    intro η
    rw [← integral_indicator (measurableSet_disk R),
      ← integral_add_right_eq_self _ η]
    congr 1 with u
    by_cases hu : u + η ∈ disk R
    · simp [hu, blockAmp]
    · simp [hu]
  have hint_swap : Integrable
      (Function.uncurry fun (η u : ℂ) =>
        (disk R).indicator (fun ξ => (Real.exp (‖u‖ ^ 2 / 4) : ℂ) * planeWave u z) (u + η))
      ((volume.restrict (disk R)).prod (volume : Measure ℂ)) := by
    have hsupp : ∀ p : ℂ × ℂ, p.1 ∈ disk R → p.2 + p.1 ∈ disk R →
        p.2 ∈ disk (2 * max R 0) := by
      intro p h1 h2
      simp only [disk, Metric.mem_ball, dist_zero_right] at h1 h2 ⊢
      have hR0 : R ≤ max R 0 := le_max_left R 0
      have hsub := norm_sub_le (p.2 + p.1) p.1
      rw [add_sub_cancel_right] at hsub
      linarith
    have hbound_int : Integrable
        (Function.uncurry fun (_ : ℂ) (u : ℂ) =>
          (disk (2 * max R 0)).indicator (fun _ => Real.exp (R ^ 2)) u)
        ((volume.restrict (disk R)).prod (volume : Measure ℂ)) := by
      have h1 : Integrable (fun _ : ℂ => (1 : ℝ)) (volume.restrict (disk R)) :=
        integrable_const 1
      have h2 : Integrable ((disk (2 * max R 0)).indicator (fun _ : ℂ => Real.exp (R ^ 2))) :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          (measurableSet_disk _)
      refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun ⟨_, _⟩ => ?_)
      simp
    refine hbound_int.mono' ?_ ?_
    · have hcont : Continuous (fun p : ℂ × ℂ =>
          (Real.exp (‖p.2‖ ^ 2 / 4) : ℂ) * planeWave p.2 z) := by
        have := continuous_planeWave; fun_prop
      have hms : MeasurableSet {p : ℂ × ℂ | p.2 + p.1 ∈ disk R} :=
        (measurableSet_disk R).preimage (continuous_snd.add continuous_fst).measurable
      have heq : (Function.uncurry fun (η u : ℂ) =>
          (disk R).indicator (fun _ => (Real.exp (‖u‖ ^ 2 / 4) : ℂ) * planeWave u z) (u + η)) =
          {p : ℂ × ℂ | p.2 + p.1 ∈ disk R}.indicator
            (fun p : ℂ × ℂ => (Real.exp (‖p.2‖ ^ 2 / 4) : ℂ) * planeWave p.2 z) := by
        ext ⟨η, u⟩
        by_cases h : u + η ∈ disk R <;> simp [Set.indicator, h]
      rw [heq]
      exact hcont.aestronglyMeasurable.indicator hms
    · have hae : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (disk R)).prod (volume : Measure ℂ)),
          p.1 ∈ disk R :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_disk R))
      filter_upwards [hae] with ⟨η, u⟩ hη
      simp only [Function.uncurry_apply_pair]
      by_cases hu : u + η ∈ disk R
      · have hu2 : u ∈ disk (2 * max R 0) := hsupp (η, u) hη hu
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu2, norm_mul, norm_planeWave,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hamp := norm_blockAmp_le (R := R) (p := (u + η, η)) ⟨hu, hη⟩
        rw [blockAmp, add_sub_cancel_right, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le] at hamp
        exact hamp
      · simp only [Set.indicator_of_notMem hu, norm_zero]
        by_cases hu2 : u ∈ disk (2 * max R 0)
        · simp [hu2, (Real.exp_pos _).le]
        · simp [hu2]
  rw [blockSymbol, h1]
  congr 1
  simp_rw [h2]
  rw [integral_integral_swap hint_swap]
  congr 1 with u
  rw [blockConvKernel, ← integral_const_mul]
  congr 1 with η
  by_cases hu : u + η ∈ disk R <;> simp [hu, mul_comm]

/-- **Riemann–Lebesgue decay of the Berger–Coburn block:** `g_R(z) → 0` as `|z| → ∞`. -/
theorem tendsto_blockSymbol_cocompact (R : ℝ) :
    Tendsto (blockSymbol R) (cocompact ℂ) (𝓝 0) := by
  have hrl := tendsto_integral_exp_inner_smul_cocompact (blockConvKernel R)
  have hne : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  let e : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (-(2 * Real.pi)⁻¹ : ℝ) hne
  have hc : Tendsto e (cocompact ℂ) (cocompact ℂ) := e.toCocompactMap.cocompact_tendsto'
  have hcomp : Tendsto (fun z : ℂ => ∫ u : ℂ, planeWave u z * blockConvKernel R u)
      (cocompact ℂ) (𝓝 0) := by
    have heq : (fun z : ℂ => ∫ u : ℂ, planeWave u z * blockConvKernel R u) =
        (fun w : ℂ => ∫ u : ℂ, (Real.fourierChar (-inner ℝ u w) : ℂ) • blockConvKernel R u) ∘
          e := by
      ext z
      simp only [Function.comp_apply, e, Homeomorph.smulOfNeZero_apply, smul_eq_mul,
        planeWave_eq_fourierChar]
    rw [heq]
    exact hrl.comp hc
  have hmul := hcomp.const_mul (((blockArea R ^ 2)⁻¹ : ℝ) : ℂ)
  rw [mul_zero] at hmul
  have hfn : blockSymbol R =
      fun z : ℂ => ((blockArea R ^ 2)⁻¹ : ℝ) * ∫ u : ℂ, planeWave u z * blockConvKernel R u :=
    funext (blockSymbol_eq_fourier R)
  rw [hfn]
  exact hmul

/-- For every `R` and `ε > 0`, there is a radius `L ≥ 1` outside which `‖blockSymbol R z‖ ≤ ε`. -/
theorem exists_cutoff_radius (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) L → ‖blockSymbol R z‖ ≤ ε := by
  have ht := (Metric.tendsto_nhds.1 (tendsto_blockSymbol_cocompact R)) ε hε
  rw [Filter.eventually_iff, Filter.mem_cocompact] at ht
  obtain ⟨K, hK, hKsub⟩ := ht
  obtain ⟨L₀, hL₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  refine ⟨max L₀ 1, le_max_right _ _, fun z hz => ?_⟩
  have hzK : z ∉ K := fun h => hz (Metric.ball_subset_ball (le_max_left L₀ 1) (hL₀ h))
  have hlt : dist (blockSymbol R z) 0 < ε := hKsub hzK
  rw [dist_zero_right] at hlt
  exact hlt.le

/-! ### Compactly supported truncated blocks -/

/-- The compactly supported truncation of `blockSymbol R` to `B(0, L)`. -/
noncomputable def truncBlock (R L : ℝ) : ℂ → ℂ :=
  (Metric.ball (0 : ℂ) L).indicator (blockSymbol R)

/-- The exterior tail `(B(0, L))ᶜ · blockSymbol R`. -/
noncomputable def tailBlock (R L : ℝ) : ℂ → ℂ :=
  (Metric.ball (0 : ℂ) L)ᶜ.indicator (blockSymbol R)

theorem truncBlock_add_tailBlock (R L : ℝ) (z : ℂ) :
    truncBlock R L z + tailBlock R L z = blockSymbol R z := by
  by_cases h : z ∈ Metric.ball (0 : ℂ) L <;> simp [truncBlock, tailBlock, h]

theorem measurable_truncBlock (R L : ℝ) : Measurable (truncBlock R L) :=
  (measurable_blockSymbol R).indicator measurableSet_ball

theorem measurable_tailBlock (R L : ℝ) : Measurable (tailBlock R L) :=
  (measurable_blockSymbol R).indicator measurableSet_ball.compl

theorem norm_truncBlock_le {R : ℝ} (hR : 0 < R) (L : ℝ) (z : ℂ) :
    ‖truncBlock R L z‖ ≤ Real.exp (R ^ 2) := by
  by_cases h : z ∈ Metric.ball (0 : ℂ) L
  · simpa [truncBlock, h] using norm_blockSymbol_le hR z
  · simp [truncBlock, h, (Real.exp_pos _).le]

theorem truncBlock_eq_zero_of_notMem (R L : ℝ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) L) :
    truncBlock R L z = 0 := by
  simp [truncBlock, hz]

theorem norm_tailBlock_le {R L ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ z, z ∉ Metric.ball (0 : ℂ) L → ‖blockSymbol R z‖ ≤ ε) (z : ℂ) :
    ‖tailBlock R L z‖ ≤ ε := by
  by_cases h : z ∈ Metric.ball (0 : ℂ) L
  · simp [tailBlock, h, hε]
  · simpa [tailBlock, h] using htail z h

/-- Integrability of `g * f * φ̄` against `fockMeasure` for any bounded measurable `g`. -/
theorem integrable_mul_combo_fock {g : ℂ → ℂ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable (fun z => g z * combo a c z * (starRingEnd ℂ) (combo b d z)) fockMeasure := by
  have hf := memLp_combo a c
  have hφ := memLp_combo b d
  have hprod : Integrable (fun z => ‖combo a c z‖ * ‖combo b d z‖) fockMeasure := by
    simpa [Pi.mul_def] using hf.norm.integrable_mul hφ.norm
  have hmeas : AEStronglyMeasurable
      (fun z => g z * combo a c z * (starRingEnd ℂ) (combo b d z)) fockMeasure := by
    have h1 := hg.aestronglyMeasurable.mul hf.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z => (starRingEnd ℂ) (combo b d z)) fockMeasure :=
      (Complex.continuous_conj.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
    exact h1.mul h2
  refine (hprod.const_mul M).mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Complex.norm_conj]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM z) (by positivity)

/-- Toeplitz form bound for a bounded symbol `g`: `|⟨g f, φ⟩| ≤ M ‖f‖ ‖φ‖`. -/
theorem norm_integral_combo_le_of_norm_le {g : ℂ → ℂ} {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ‖∫ z, g z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      M * l2Norm (combo a c) * l2Norm (combo b d) := by
  have hf := memLp_combo a c
  have hφ := memLp_combo b d
  have hint : Integrable (fun z => ‖combo a c z‖ * ‖combo b d z‖) fockMeasure := by
    simpa [Pi.mul_def] using hf.norm.integrable_mul hφ.norm
  calc ‖∫ z, g z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖
      ≤ ∫ z, ‖g z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ∂fockMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * (‖combo a c z‖ * ‖combo b d z‖) ∂fockMeasure := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul M) (Filter.Eventually.of_forall fun z => ?_)
        simp only [norm_mul, Complex.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM z) (by positivity)
    _ = M * ∫ z, ‖combo a c z‖ * ‖combo b d z‖ ∂fockMeasure := integral_const_mul _ _
    _ ≤ M * (l2Norm (combo a c) * l2Norm (combo b d)) := by
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
        gcongr; exact integral_norm_mul_norm_le hf hφ
    _ = M * l2Norm (combo a c) * l2Norm (combo b d) := by ring

/-- Toeplitz form bound for `truncBlock R L`: at most `√2 / R + ε`. -/
theorem norm_integral_truncBlock_combo_le {R L ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (htail : ∀ z, z ∉ Metric.ball (0 : ℂ) L → ‖blockSymbol R z‖ ≤ ε)
    {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ‖∫ z, truncBlock R L z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      (Real.sqrt 2 / R + ε) * l2Norm (combo a c) * l2Norm (combo b d) := by
  have hsplit : (fun z => truncBlock R L z * combo a c z * (starRingEnd ℂ) (combo b d z)) =
      fun z => blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) -
        tailBlock R L z * combo a c z * (starRingEnd ℂ) (combo b d z) := by
    ext z
    have h := truncBlock_add_tailBlock R L z
    linear_combination (combo a c z * (starRingEnd ℂ) (combo b d z)) * h
  rw [hsplit, integral_sub
    (integrable_mul_combo_fock (measurable_blockSymbol R) (norm_blockSymbol_le hR) a c b d)
    (integrable_mul_combo_fock (measurable_tailBlock R L) (norm_tailBlock_le hε htail) a c b d)]
  have h1 := norm_integral_blockSymbol_combo_le hR a c b d
  have h2 := norm_integral_combo_le_of_norm_le (norm_tailBlock_le hε htail) a c b d
  calc ‖(∫ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure) -
          ∫ z, tailBlock R L z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖
      ≤ ‖∫ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ +
          ‖∫ z, tailBlock R L z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d) +
          ε * l2Norm (combo a c) * l2Norm (combo b d) := add_le_add h1 h2
    _ = (Real.sqrt 2 / R + ε) * l2Norm (combo a c) * l2Norm (combo b d) := by ring

/-- Weyl-translated Toeplitz form bound for `truncBlock R L (· - a₀)`. -/
theorem norm_integral_truncBlock_sub_combo_le {R L ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (htail : ∀ z, z ∉ Metric.ball (0 : ℂ) L → ‖blockSymbol R z‖ ≤ ε) (a₀ : ℂ)
    {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ‖∫ z, truncBlock R L (z - a₀) * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      (Real.sqrt 2 / R + ε) * l2Norm (combo a c) * l2Norm (combo b d) := by
  rw [integral_comp_sub_eq_weyl]
  have h := norm_integral_truncBlock_combo_le hR hε htail
    (fun i => a i - a₀) (fun i => c i * weylPhase a₀ (a i))
    (fun i => b i - a₀) (fun i => d i * weylPhase a₀ (b i))
  simpa only [← weyl_combo, l2Norm_weyl] using h

/-- Lower bound on `‖H_{1/4} (truncBlock R L) 0‖ ≥ 1 - ε`. -/
theorem one_sub_le_norm_heatTransform_truncBlock {R L ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (htail : ∀ z, z ∉ Metric.ball (0 : ℂ) L → ‖blockSymbol R z‖ ≤ ε) :
    1 - ε ≤ ‖heatTransform (truncBlock R L) 0‖ := by
  have hint_g : ∀ g : ℂ → ℂ, Measurable g → ∀ M : ℝ, (∀ w, ‖g w‖ ≤ M) →
      Integrable fun w : ℂ => g w * (Real.exp (-‖(0 : ℂ) - w‖ ^ 2) : ℂ) := by
    intro g hg M hM
    refine ((integrable_heatKernel 0).const_mul M).mono' ?_
      (Filter.Eventually.of_forall fun w => ?_)
    · exact hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hM w) (Real.exp_pos _).le
  have hsum : heatTransform (truncBlock R L) 0 + heatTransform (tailBlock R L) 0 =
      heatTransform (blockSymbol R) 0 := by
    rw [heatTransform, heatTransform, heatTransform, ← mul_add, ← integral_add
      (hint_g _ (measurable_truncBlock R L) _ (norm_truncBlock_le hR L))
      (hint_g _ (measurable_tailBlock R L) _ (norm_tailBlock_le hε htail))]
    congr 2 with w
    rw [← add_mul, truncBlock_add_tailBlock]
  have h0 := heatTransform_blockSymbol_zero hR
  have htail_bd := norm_heatTransform_le_of_norm_le _ ε (norm_tailBlock_le hε htail) 0
  have htri : ‖heatTransform (blockSymbol R) 0‖ ≤
      ‖heatTransform (truncBlock R L) 0‖ + ‖heatTransform (tailBlock R L) 0‖ := by
    rw [← hsum]; exact norm_add_le _ _
  rw [h0, norm_one] at htri
  linarith

/-- Off-support Gaussian decay of `H_{1/4} (truncBlock R L)`: if `L + d ≤ ‖z‖` with `0 ≤ d`,
then `‖H_{1/4} (truncBlock R L) z‖ ≤ L² e^{R² - d²}`. -/
theorem norm_heatTransform_truncBlock_le {R L d : ℝ} (hR : 0 < R) (hL : 0 < L) (hd : 0 ≤ d)
    {z : ℂ} (hz : L + d ≤ ‖z‖) :
    ‖heatTransform (truncBlock R L) z‖ ≤ L ^ 2 * Real.exp (R ^ 2 - d ^ 2) := by
  rw [heatTransform, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hint_ind : Integrable
      ((Metric.ball (0 : ℂ) L).indicator fun _ : ℂ => Real.exp (R ^ 2 - d ^ 2)) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hle : ‖∫ w, truncBlock R L w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖ ≤
      ∫ w, (Metric.ball (0 : ℂ) L).indicator (fun _ => Real.exp (R ^ 2 - d ^ 2)) w := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint_ind
      (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Metric.ball (0 : ℂ) L
    · simp only [Set.indicator_of_mem hw, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hw' : ‖w‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hzw : d ≤ ‖z - w‖ := by
        have := norm_sub_norm_le z w
        linarith
      have hexp : Real.exp (-‖z - w‖ ^ 2) ≤ Real.exp (-d ^ 2) := by
        gcongr
      calc ‖truncBlock R L w‖ * Real.exp (-‖z - w‖ ^ 2)
          ≤ Real.exp (R ^ 2) * Real.exp (-d ^ 2) :=
            mul_le_mul (norm_truncBlock_le hR L w) hexp (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (R ^ 2 - d ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
    · simp [truncBlock, hw]
  have hint_val : ∫ w, (Metric.ball (0 : ℂ) L).indicator (fun _ => Real.exp (R ^ 2 - d ^ 2)) w =
      Real.pi * L ^ 2 * Real.exp (R ^ 2 - d ^ 2) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      show (volume.real (Metric.ball (0 : ℂ) L)) = Real.pi * L ^ 2 by
        rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hL.le]
        simp [mul_comm]]
  calc Real.pi⁻¹ * ‖∫ w, truncBlock R L w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖
      ≤ Real.pi⁻¹ * (Real.pi * L ^ 2 * Real.exp (R ^ 2 - d ^ 2)) := by
        gcongr; exact hle.trans_eq hint_val
    _ = L ^ 2 * Real.exp (R ^ 2 - d ^ 2) := by field_simp

/-! ### Elementary exponential-decay inequalities -/

/-- `e^{-k} ≤ 2^{-k}` for every `k : ℕ`. -/
theorem exp_neg_nat_le_inv_two_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (2⁻¹ : ℝ) ^ k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos h2
  calc Real.exp (-(k : ℝ)) = Real.exp (k * (-1)) := by ring_nf
    _ = (Real.exp (-1)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ (2⁻¹ : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h1 k

/-- For any `x, y : ℝ`, `(x - y)² ≥ x² / 2 - y²`. -/
theorem sq_sub_ge_half_sq_sub_sq (x y : ℝ) : x ^ 2 / 2 - y ^ 2 ≤ (x - y) ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * y)]

/-! ### Construction of the counterexample symbol -/

/-- Block radius sequence `R_n = 4 (n + 1) 2^{n + 2}`. -/
noncomputable def blockRadius (n : ℕ) : ℝ := 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)

theorem blockRadius_pos (n : ℕ) : 0 < blockRadius n := by
  unfold blockRadius; positivity

/-- Tail tolerance sequence `ε_n = 1 / ((n + 1) 2^{n + 3})`. -/
noncomputable def tailTol (n : ℕ) : ℝ := (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 3))⁻¹

theorem tailTol_pos (n : ℕ) : 0 < tailTol n := by
  unfold tailTol; positivity

theorem tailTol_le_eighth (n : ℕ) : tailTol n ≤ 1 / 8 := by
  unfold tailTol
  have h1 : (8 : ℝ) ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 3) := by
    have hp : (8 : ℝ) ≤ (2 : ℝ) ^ (n + 3) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 3) := by
            gcongr
            · norm_num
            · omega
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    nlinarith
  rw [one_div]
  exact inv_anti₀ (by norm_num) h1

/-- Toeplitz weight budget: `(n + 1)(√2 / R_n + ε_n) ≤ 2^{-(n + 2)}`. -/
theorem block_toeplitz_budget (n : ℕ) :
    ((n : ℝ) + 1) * (Real.sqrt 2 / blockRadius n + tailTol n) ≤ (2⁻¹ : ℝ) ^ (n + 2) := by
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
  have h1 : ((n : ℝ) + 1) * (Real.sqrt 2 / blockRadius n) ≤ 2⁻¹ * (2⁻¹ : ℝ) ^ (n + 2) := by
    unfold blockRadius
    calc ((n : ℝ) + 1) * (Real.sqrt 2 / (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)))
        = Real.sqrt 2 / (4 * (2 : ℝ) ^ (n + 2)) := by field_simp
      _ ≤ 2 / (4 * (2 : ℝ) ^ (n + 2)) := by gcongr
      _ = 2⁻¹ * (2⁻¹ : ℝ) ^ (n + 2) := by rw [inv_pow]; field_simp; ring
  have h2' : ((n : ℝ) + 1) * tailTol n = 2⁻¹ * (2⁻¹ : ℝ) ^ (n + 2) := by
    unfold tailTol
    rw [pow_succ, inv_pow]
    field_simp
  linarith

/-- Spatial cutoff radius `L_n ≥ 1` where `|blockSymbol (R_n)| ≤ ε_n` outside `B(0, L_n)`. -/
noncomputable def cutoffRadius (n : ℕ) : ℝ :=
  (exists_cutoff_radius (blockRadius n) (tailTol_pos n)).choose

theorem one_le_cutoffRadius (n : ℕ) : 1 ≤ cutoffRadius n :=
  (exists_cutoff_radius (blockRadius n) (tailTol_pos n)).choose_spec.1

theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n :=
  lt_of_lt_of_le one_pos (one_le_cutoffRadius n)

theorem cutoffRadius_spec (n : ℕ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) (cutoffRadius n)) :
    ‖blockSymbol (blockRadius n) z‖ ≤ tailTol n :=
  (exists_cutoff_radius (blockRadius n) (tailTol_pos n)).choose_spec.2 z hz

/-- Separation scale `G_n = 4 (R_n² + L_n² + n + 4)`. -/
noncomputable def sepScale (n : ℕ) : ℝ :=
  4 * (blockRadius n ^ 2 + cutoffRadius n ^ 2 + (n : ℝ) + 4)

theorem sepScale_pos (n : ℕ) : 0 < sepScale n := by
  unfold sepScale; positivity

theorem sepScale_sq_bound (n : ℕ) :
    2 * blockRadius n ^ 2 + 2 * ((n : ℝ) + 1) + cutoffRadius n ^ 2 + ((n : ℝ) + 4) ≤
      sepScale n ^ 2 / 4 := by
  set S := blockRadius n ^ 2 + cutoffRadius n ^ 2 + (n : ℝ) + 4
  have hS : 4 ≤ S := by
    have : (0 : ℝ) ≤ blockRadius n ^ 2 := sq_nonneg _
    have : (0 : ℝ) ≤ cutoffRadius n ^ 2 := sq_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsq : sepScale n ^ 2 / 4 = 4 * S ^ 2 := by
    unfold sepScale; ring
  rw [hsq]
  nlinarith

/-- Real-axis center coordinates `A_n` defined recursively with wide pairwise gaps. -/
noncomputable def centerCoord : ℕ → ℝ
  | 0 => cutoffRadius 0 + sepScale 0 + 1
  | n + 1 =>
      centerCoord n + cutoffRadius n + cutoffRadius (n + 1) + sepScale n + sepScale (n + 1) + 1

/-- Complex centers `a_n = (A_n : ℂ)`. -/
noncomputable def centerPt (n : ℕ) : ℂ := (centerCoord n : ℂ)

theorem centerCoord_ge (n : ℕ) : cutoffRadius n + sepScale n ≤ centerCoord n := by
  cases n with
  | zero => simp only [centerCoord]; linarith
  | succ n =>
    have h0 : 0 ≤ centerCoord n := by
      induction n with
      | zero =>
        simp only [centerCoord]
        linarith [cutoffRadius_pos 0, sepScale_pos 0]
      | succ k ih =>
        simp only [centerCoord]
        linarith [cutoffRadius_pos k, cutoffRadius_pos (k + 1),
          sepScale_pos k, sepScale_pos (k + 1)]
    simp only [centerCoord]
    linarith [cutoffRadius_pos n, sepScale_pos n]

theorem centerCoord_step (n : ℕ) :
    centerCoord n + cutoffRadius n + cutoffRadius (n + 1) + sepScale n + sepScale (n + 1) ≤
      centerCoord (n + 1) := by
  simp only [centerCoord]; linarith

theorem centerCoord_sub_ge {m n : ℕ} (hmn : m < n) :
    cutoffRadius m + cutoffRadius n + sepScale m + sepScale n ≤ centerCoord n - centerCoord m := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hmn) with hlt | rfl
    · have hk := ih hlt
      have hs := centerCoord_step k
      linarith [cutoffRadius_pos k, sepScale_pos k]
    · have hs := centerCoord_step m
      linarith

theorem norm_centerPt_sub_ge {m n : ℕ} (hne : m ≠ n) :
    cutoffRadius m + cutoffRadius n + sepScale m + sepScale n ≤ ‖centerPt n - centerPt m‖ := by
  rw [centerPt, centerPt, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := centerCoord_sub_ge hlt
    exact h.trans (le_abs_self _)
  · have h := centerCoord_sub_ge hgt
    rw [abs_sub_comm]
    linarith [le_abs_self (centerCoord m - centerCoord n)]

/-- The disks `B(a_n, L_n)` are pairwise disjoint. -/
theorem pairwiseDisjoint_centerBall :
    Pairwise fun m n => Disjoint (Metric.ball (centerPt m) (cutoffRadius m))
      (Metric.ball (centerPt n) (cutoffRadius n)) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro z hm hn
  rw [Metric.mem_ball, dist_eq_norm] at hm hn
  have hsep := norm_centerPt_sub_ge hne
  have htri : ‖centerPt n - centerPt m‖ ≤ ‖z - centerPt m‖ + ‖z - centerPt n‖ := by
    have : centerPt n - centerPt m = (z - centerPt m) - (z - centerPt n) := by ring
    rw [this]
    exact norm_sub_le _ _
  linarith [sepScale_pos m, sepScale_pos n]

/-- The `n`-th summand `term n z = (n + 1) · truncBlock R_n L_n (z - a_n)`. -/
noncomputable def term (n : ℕ) (z : ℂ) : ℂ :=
  (((n : ℝ) + 1 : ℝ) : ℂ) * truncBlock (blockRadius n) (cutoffRadius n) (z - centerPt n)

/-- The counterexample symbol `g(z) = ∑' n, term n z` (at most one nonzero term at every `z`). -/
noncomputable def counterSymbol (z : ℂ) : ℂ := ∑' n : ℕ, term n z

theorem term_eq_zero_of_notMem (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (centerPt n) (cutoffRadius n)) : term n z = 0 := by
  have hz' : z - centerPt n ∉ Metric.ball (0 : ℂ) (cutoffRadius n) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  simp [term, truncBlock_eq_zero_of_notMem _ _ hz']

theorem term_eq_zero_of_ne {m n : ℕ} (hne : m ≠ n) {z : ℂ}
    (hz : z ∈ Metric.ball (centerPt n) (cutoffRadius n)) : term m z = 0 :=
  term_eq_zero_of_notMem m (Set.disjoint_right.1 (pairwiseDisjoint_centerBall hne) hz)

theorem counterSymbol_eq_term {n : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (centerPt n) (cutoffRadius n)) : counterSymbol z = term n z := by
  rw [counterSymbol, tsum_eq_single n]
  intro m hne
  exact term_eq_zero_of_ne hne hz

theorem counterSymbol_eq_zero_of_notMem {z : ℂ}
    (hz : ∀ n, z ∉ Metric.ball (centerPt n) (cutoffRadius n)) : counterSymbol z = 0 := by
  rw [counterSymbol]
  simp [fun n => term_eq_zero_of_notMem n (hz n)]

theorem measurable_term (n : ℕ) : Measurable (term n) := by
  unfold term
  exact measurable_const.mul ((measurable_truncBlock _ _).comp (measurable_id.sub measurable_const))

/-- `counterSymbol` is measurable (pointwise limit of finite partial sums). -/
theorem measurable_counterSymbol : Measurable counterSymbol := by
  refine measurable_of_tendsto_metrizable
    (f := fun N z => ∑ n ∈ Finset.range N, term n z)
    (fun N => Finset.measurable_sum _ fun n _ => measurable_term n) ?_
  rw [tendsto_pi_nhds]
  intro z
  by_cases h : ∃ n, z ∈ Metric.ball (centerPt n) (cutoffRadius n)
  · obtain ⟨n₀, hn₀⟩ := h
    rw [counterSymbol_eq_term hn₀]
    refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
    rw [Finset.sum_eq_single n₀]
    · intro m _ hne; exact term_eq_zero_of_ne hne hn₀
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  · push Not at h
    rw [counterSymbol_eq_zero_of_notMem h]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
    exact Finset.sum_eq_zero fun n _ => term_eq_zero_of_notMem n (h n)

/-! ### Admissibility: `counterSymbol · k_a ∈ L²(dμ)` for every `a ∈ ℂ` -/

/-- Super-exponential `L²(dμ)` decay of each summand against any coherent state `k_a`. -/
theorem integral_norm_term_mul_coherent_sq_le (a : ℂ) (n : ℕ) :
    ∫ z, ‖term n z * coherent a z‖ ^ 2 ∂fockMeasure ≤
      Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n := by
  rw [integral_fockMeasure]
  have hint_ind : Integrable
      ((Metric.ball (centerPt n) (cutoffRadius n)).indicator fun _ : ℂ =>
        (2 * Real.pi)⁻¹ * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2) *
          Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4)) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hle : ∫ z, fockDensity z • ‖term n z * coherent a z‖ ^ 2 ≤
      ∫ z, (Metric.ball (centerPt n) (cutoffRadius n)).indicator
        (fun _ => (2 * Real.pi)⁻¹ * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2) *
          Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4)) z := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by
        simp only [Pi.zero_apply, smul_eq_mul]
        exact mul_nonneg (fockDensity_nonneg z) (sq_nonneg _)) hint_ind
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.ball (centerPt n) (cutoffRadius n)
    · simp only [Set.indicator_of_mem hz, smul_eq_mul, norm_mul, mul_pow]
      rw [← mul_assoc, mul_comm (fockDensity z), mul_assoc, fockDensity_mul_norm_coherent_sq]
      have hterm : ‖term n z‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2) := by
        rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        have htb := norm_truncBlock_le (blockRadius_pos n) (cutoffRadius n) (z - centerPt n)
        have hsq : ‖truncBlock (blockRadius n) (cutoffRadius n) (z - centerPt n)‖ ^ 2 ≤
            Real.exp (2 * blockRadius n ^ 2) := by
          calc ‖truncBlock (blockRadius n) (cutoffRadius n) (z - centerPt n)‖ ^ 2
              ≤ Real.exp (blockRadius n ^ 2) ^ 2 := by gcongr
            _ = Real.exp (2 * blockRadius n ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hz_norm : sepScale n ≤ ‖z‖ := by
        have hball : ‖z - centerPt n‖ < cutoffRadius n := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hA := centerCoord_ge n
        have hAnorm : centerCoord n ≤ ‖centerPt n‖ := by
          rw [centerPt, Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self _
        have htri := norm_sub_norm_le (centerPt n) z
        rw [norm_sub_rev] at htri
        linarith
      have hexp : Real.exp (-‖z - a‖ ^ 2 / 2) ≤
          Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by
        gcongr
        have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
        have hsq1 : (‖z‖ - ‖a‖) ^ 2 ≤ ‖z - a‖ ^ 2 := by
          rcases le_total 0 (‖z‖ - ‖a‖) with hpos | hneg
          · exact pow_le_pow_left₀ hpos htri 2
          · have h2 : ‖a‖ - ‖z‖ ≤ ‖z - a‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le a z
            have : (‖z‖ - ‖a‖) ^ 2 = (‖a‖ - ‖z‖) ^ 2 := by ring
            rw [this]
            exact pow_le_pow_left₀ (by linarith) h2 2
        have hsq2 := sq_sub_ge_half_sq_sub_sq ‖z‖ ‖a‖
        have hsq3 : sepScale n ^ 2 ≤ ‖z‖ ^ 2 := by
          exact pow_le_pow_left₀ (sepScale_pos n).le hz_norm 2
        linarith
      calc ‖term n z‖ ^ 2 * ((2 * Real.pi)⁻¹ * Real.exp (-‖z - a‖ ^ 2 / 2))
          ≤ (((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2)) *
              ((2 * Real.pi)⁻¹ * Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4)) := by
            exact mul_le_mul hterm (mul_le_mul_of_nonneg_left hexp (by positivity))
              (by positivity) (by positivity)
        _ = (2 * Real.pi)⁻¹ * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2) *
              Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by ring
    · simp [term_eq_zero_of_notMem n hz, hz]
  have hint_val : ∫ z, (Metric.ball (centerPt n) (cutoffRadius n)).indicator
        (fun _ => (2 * Real.pi)⁻¹ * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * blockRadius n ^ 2) *
          Real.exp (‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4)) z =
      (2⁻¹ : ℝ) * cutoffRadius n ^ 2 * ((n : ℝ) + 1) ^ 2 *
        Real.exp (2 * blockRadius n ^ 2 + ‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      show (volume.real (Metric.ball (centerPt n) (cutoffRadius n))) =
        Real.pi * cutoffRadius n ^ 2 by
        rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (cutoffRadius_pos n).le]
        simp [mul_comm]]
    rw [mul_assoc _ (Real.exp (2 * blockRadius n ^ 2)), ← Real.exp_add]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring_nf
  have hpoly : cutoffRadius n ^ 2 * ((n : ℝ) + 1) ^ 2 ≤
      Real.exp (cutoffRadius n ^ 2 + 2 * ((n : ℝ) + 1)) := by
    have hL : cutoffRadius n ^ 2 ≤ Real.exp (cutoffRadius n ^ 2) := by
      linarith [Real.add_one_le_exp (cutoffRadius n ^ 2)]
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ Real.exp (2 * ((n : ℝ) + 1)) := by
      have h := Real.add_one_le_exp ((n : ℝ) + 1)
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ Real.exp ((n : ℝ) + 1) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      simpa [← Real.exp_nat_mul] using hsq
    rw [Real.exp_add]
    exact mul_le_mul hL hn1 (by positivity) (Real.exp_pos _).le
  refine hle.trans (hint_val.le.trans ?_)
  calc (2⁻¹ : ℝ) * cutoffRadius n ^ 2 * ((n : ℝ) + 1) ^ 2 *
          Real.exp (2 * blockRadius n ^ 2 + ‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4)
      ≤ 1 * (cutoffRadius n ^ 2 * ((n : ℝ) + 1) ^ 2) *
          Real.exp (2 * blockRadius n ^ 2 + ‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by
        have : (2⁻¹ : ℝ) ≤ 1 := by norm_num
        have hnn : 0 ≤ cutoffRadius n ^ 2 * ((n : ℝ) + 1) ^ 2 *
            Real.exp (2 * blockRadius n ^ 2 + ‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by positivity
        nlinarith
    _ ≤ Real.exp (cutoffRadius n ^ 2 + 2 * ((n : ℝ) + 1)) *
          Real.exp (2 * blockRadius n ^ 2 + ‖a‖ ^ 2 / 2 - sepScale n ^ 2 / 4) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (‖a‖ ^ 2 / 2) *
          Real.exp (2 * blockRadius n ^ 2 + 2 * ((n : ℝ) + 1) + cutoffRadius n ^ 2 -
            sepScale n ^ 2 / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (‖a‖ ^ 2 / 2) * Real.exp (-(n : ℝ)) := by
        gcongr
        linarith [sepScale_sq_bound n]
    _ ≤ Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n := by
        gcongr
        exact exp_neg_nat_le_inv_two_pow n

theorem integrable_term_mul_coherent_sq (a : ℂ) (n : ℕ) :
    Integrable (fun z => ‖term n z * coherent a z‖ ^ 2) fockMeasure := by
  have hM : ∀ z, ‖term n z‖ ≤ ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2) := fun z => by
    rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (norm_truncBlock_le (blockRadius_pos n) (cutoffRadius n) (z - centerPt n)) (by positivity)
  exact integrable_norm_mul_coherent_sq_of_norm_le (term n) (measurable_term n) _ hM a

/-- **`counterSymbol` is admissible:** `g k_a ∈ L²(dμ)` for every `a ∈ ℂ`. -/
theorem integrable_counterSymbol_mul_coherent_sq (a : ℂ) :
    Integrable (fun z => ‖counterSymbol z * coherent a z‖ ^ 2) fockMeasure := by
  have hcoh : Measurable (coherent a) := by unfold coherent; fun_prop
  have hmeas : AEStronglyMeasurable (fun z => ‖counterSymbol z * coherent a z‖ ^ 2) fockMeasure :=
    (((measurable_counterSymbol.mul hcoh).norm).pow_const 2).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : ∀ z, ‖‖counterSymbol z * coherent a z‖ ^ 2‖ₑ =
      ∑' n : ℕ, ‖‖term n z * coherent a z‖ ^ 2‖ₑ := by
    intro z
    by_cases h : ∃ n, z ∈ Metric.ball (centerPt n) (cutoffRadius n)
    · obtain ⟨n₀, hn₀⟩ := h
      rw [counterSymbol_eq_term hn₀, tsum_eq_single n₀]
      intro m hne
      simp [term_eq_zero_of_ne hne hn₀]
    · push Not at h
      rw [counterSymbol_eq_zero_of_notMem h]
      simp [fun n => term_eq_zero_of_notMem n (h n)]
  simp_rw [hpt]
  rw [lintegral_tsum (f := fun n z => ‖‖term n z * coherent a z‖ ^ 2‖ₑ) fun n =>
      (((((measurable_term n).mul hcoh).norm).pow_const 2).eNorm).aemeasurable]
  have hconv : ∀ n, ∫⁻ z, ‖‖term n z * coherent a z‖ ^ 2‖ₑ ∂fockMeasure =
      ENNReal.ofReal (∫ z, ‖term n z * coherent a z‖ ^ 2 ∂fockMeasure) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_term_mul_coherent_sq a n)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1 with z
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hconv]
  have hgeom : Summable fun n : ℕ => Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using summable_geometric_two.mul_left (Real.exp (‖a‖ ^ 2 / 2))
  calc ∑' n, ENNReal.ofReal (∫ z, ‖term n z * coherent a z‖ ^ 2 ∂fockMeasure)
      ≤ ∑' n, ENNReal.ofReal (Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n) :=
        tsum_le_tsum fun n =>
          ENNReal.ofReal_le_ofReal (integral_norm_term_mul_coherent_sq_le a n)
    _ = ENNReal.ofReal (∑' n, Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Toeplitz boundedness of `counterSymbol` -/

theorem l2Norm_term_mul_coherent_le (a : ℂ) (n : ℕ) :
    l2Norm (fun z => term n z * coherent a z) ≤
      Real.exp (‖a‖ ^ 2 / 4) * (Real.sqrt 2⁻¹) ^ n := by
  rw [l2Norm]
  have hle := integral_norm_term_mul_coherent_sq_le a n
  have hnn : 0 ≤ ∫ z, ‖term n z * coherent a z‖ ^ 2 ∂fockMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  calc (∫ z, ‖term n z * coherent a z‖ ^ 2 ∂fockMeasure) ^ (1 / 2 : ℝ)
      ≤ (Real.exp (‖a‖ ^ 2 / 2) * (2⁻¹ : ℝ) ^ n) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hnn hle (by positivity)
    _ = (Real.exp (‖a‖ ^ 2 / 2)) ^ (1 / 2 : ℝ) * ((2⁻¹ : ℝ) ^ n) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (Real.exp_pos _).le (by positivity)
    _ = Real.exp (‖a‖ ^ 2 / 4) * (Real.sqrt 2⁻¹) ^ n := by
        congr 1
        · rw [← Real.exp_mul]; congr 1; ring
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]

theorem summable_integral_norm_term_combo {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Summable fun n : ℕ =>
      ∫ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ∂fockMeasure := by
  have hgeom : Summable fun n : ℕ => (Real.sqrt 2⁻¹) ^ n :=
    summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' one_pos]; norm_num)
  set C : ℝ := (∑ i : Fin m, ‖c i‖ * Real.exp (‖a i‖ ^ 2 / 4)) * l2Norm (combo b d)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    (hgeom.mul_left C)
  have hpt : ∀ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ≤
      ∑ i : Fin m, ‖c i‖ * (‖term n z * coherent (a i) z‖ * ‖combo b d z‖) := by
    intro z
    rw [norm_mul, norm_mul, Complex.norm_conj, combo]
    calc ‖term n z‖ * ‖∑ i, c i * coherent (a i) z‖ * ‖combo b d z‖
        ≤ ‖term n z‖ * (∑ i, ‖c i * coherent (a i) z‖) * ‖combo b d z‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i, ‖c i‖ * (‖term n z * coherent (a i) z‖ * ‖combo b d z‖) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul]; ring
  have hint_i : ∀ i : Fin m,
      Integrable (fun z => ‖term n z * coherent (a i) z‖ * ‖combo b d z‖) fockMeasure := by
    intro i
    have h1 : MemLp (fun z => term n z * coherent (a i) z) 2 fockMeasure := by
      have hmeas : AEStronglyMeasurable (fun z => term n z * coherent (a i) z) fockMeasure :=
        ((measurable_term n).mul (by unfold coherent; fun_prop)).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq_norm hmeas).2 (integrable_term_mul_coherent_sq (a i) n)
    simpa [Pi.mul_def] using h1.norm.integrable_mul (memLp_combo b d).norm
  have h1 : ∫ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ∂fockMeasure ≤
      ∑ i : Fin m, ‖c i‖ * ∫ z, ‖term n z * coherent (a i) z‖ * ‖combo b d z‖ ∂fockMeasure := by
    calc ∫ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ∂fockMeasure
        ≤ ∫ z, ∑ i : Fin m, ‖c i‖ * (‖term n z * coherent (a i) z‖ * ‖combo b d z‖)
            ∂fockMeasure :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_finsetSum _ fun i _ => (hint_i i).const_mul _)
            (Filter.Eventually.of_forall hpt)
      _ = ∑ i : Fin m, ‖c i‖ * ∫ z, ‖term n z * coherent (a i) z‖ * ‖combo b d z‖ ∂fockMeasure := by
          rw [integral_finsetSum _ fun i _ => (hint_i i).const_mul _]
          refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  refine h1.trans ?_
  calc ∑ i : Fin m, ‖c i‖ * ∫ z, ‖term n z * coherent (a i) z‖ * ‖combo b d z‖ ∂fockMeasure
      ≤ ∑ i : Fin m, ‖c i‖ *
          (l2Norm (fun z => term n z * coherent (a i) z) * l2Norm (combo b d)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmeas : AEStronglyMeasurable (fun z => term n z * coherent (a i) z) fockMeasure :=
          ((measurable_term n).mul (by unfold coherent; fun_prop)).aestronglyMeasurable
        exact integral_norm_mul_norm_le
          ((memLp_two_iff_integrable_sq_norm hmeas).2 (integrable_term_mul_coherent_sq (a i) n))
          (memLp_combo b d)
    _ ≤ ∑ i : Fin m, ‖c i‖ *
          ((Real.exp (‖a i‖ ^ 2 / 4) * (Real.sqrt 2⁻¹) ^ n) * l2Norm (combo b d)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (l2Norm_term_mul_coherent_le (a i) n) (by
            unfold l2Norm; positivity)) (norm_nonneg _)
    _ = C * (Real.sqrt 2⁻¹) ^ n := by
        simp only [C, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **`counterSymbol` has bounded Toeplitz form** (with constant `1/2`). -/
theorem toeplitzBounded_counterSymbol : ToeplitzBounded counterSymbol := by
  refine ⟨1 / 2, fun m m' a c b d => ?_⟩
  have hpt : ∀ z, counterSymbol z * combo a c z * (starRingEnd ℂ) (combo b d z) =
      ∑' n : ℕ, term n z * combo a c z * (starRingEnd ℂ) (combo b d z) := by
    intro z
    by_cases h : ∃ n, z ∈ Metric.ball (centerPt n) (cutoffRadius n)
    · obtain ⟨n₀, hn₀⟩ := h
      rw [counterSymbol_eq_term hn₀, tsum_eq_single n₀]
      intro k hne; simp [term_eq_zero_of_ne hne hn₀]
    · push Not at h
      rw [counterSymbol_eq_zero_of_notMem h]
      simp [fun k => term_eq_zero_of_notMem k (h k)]
  have hint_n : ∀ n : ℕ, Integrable
      (fun z => term n z * combo a c z * (starRingEnd ℂ) (combo b d z)) fockMeasure := fun n =>
    integrable_mul_combo_fock (measurable_term n) (fun z => by
      rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_truncBlock_le (blockRadius_pos n) (cutoffRadius n) (z - centerPt n)) (by positivity))
      a c b d
  have hsum_lint : ∑' n : ℕ,
      ∫⁻ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ₑ ∂fockMeasure ≠ ⊤ := by
    have hconv : ∀ n,
        ∫⁻ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ₑ ∂fockMeasure =
        ENNReal.ofReal
          (∫ z, ‖term n z * combo a c z * (starRingEnd ℂ) (combo b d z)‖ ∂fockMeasure) := by
      intro n
      rw [ofReal_integral_eq_lintegral_ofReal (hint_n n).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      congr 1 with z
      rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (summable_integral_norm_term_combo a c b d)]
    exact ENNReal.ofReal_ne_top
  simp_rw [hpt]
  rw [integral_tsum (fun n => (hint_n n).aestronglyMeasurable) hsum_lint]
  have hterm_bd : ∀ n : ℕ,
      ‖∫ z, term n z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
        (2⁻¹ : ℝ) ^ (n + 2) * (l2Norm (combo a c) * l2Norm (combo b d)) := by
    intro n
    have hpull : (fun z => term n z * combo a c z * (starRingEnd ℂ) (combo b d z)) =
        fun z => (((n : ℝ) + 1 : ℝ) : ℂ) *
          (truncBlock (blockRadius n) (cutoffRadius n) (z - centerPt n) *
            combo a c z * (starRingEnd ℂ) (combo b d z)) := by
      ext z; unfold term; ring
    rw [hpull, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_integral_truncBlock_sub_combo_le (blockRadius_pos n) (tailTol_pos n).le
      (fun _ hz => cutoffRadius_spec n hz) (centerPt n) a c b d
    have hl2 : 0 ≤ l2Norm (combo a c) * l2Norm (combo b d) := by
      unfold l2Norm; positivity
    calc ((n : ℝ) + 1) *
            ‖∫ z, truncBlock (blockRadius n) (cutoffRadius n) (z - centerPt n) *
              combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖
        ≤ ((n : ℝ) + 1) * ((Real.sqrt 2 / blockRadius n + tailTol n) *
            l2Norm (combo a c) * l2Norm (combo b d)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((n : ℝ) + 1) * (Real.sqrt 2 / blockRadius n + tailTol n)) *
            (l2Norm (combo a c) * l2Norm (combo b d)) := by ring
      _ ≤ (2⁻¹ : ℝ) ^ (n + 2) * (l2Norm (combo a c) * l2Norm (combo b d)) :=
          mul_le_mul_of_nonneg_right (block_toeplitz_budget n) hl2
  have hgeom2 : Summable fun n : ℕ =>
      (2⁻¹ : ℝ) ^ (n + 2) * (l2Norm (combo a c) * l2Norm (combo b d)) := by
    rw [show (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 2) * (l2Norm (combo a c) * l2Norm (combo b d))) =
      fun n => ((1 / 4 : ℝ) * (l2Norm (combo a c) * l2Norm (combo b d))) * (1 / 2 : ℝ) ^ n by
      ext n; rw [pow_add, one_div]; norm_num; ring]
    exact summable_geometric_two.mul_left _
  have hsumm : Summable fun n : ℕ =>
      ‖∫ z, term n z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hgeom2
  calc ‖∑' n, ∫ z, term n z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖
      ≤ ∑' n, ‖∫ z, term n z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n, (2⁻¹ : ℝ) ^ (n + 2) * (l2Norm (combo a c) * l2Norm (combo b d)) :=
        Summable.tsum_le_tsum hterm_bd hsumm hgeom2
    _ = (1 / 4 : ℝ) * (l2Norm (combo a c) * l2Norm (combo b d)) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
        rw [← tsum_mul_left]
        congr 1 with n
        rw [pow_add, one_div]; norm_num; ring
    _ = 1 / 2 * l2Norm (combo a c) * l2Norm (combo b d) := by
        rw [tsum_geometric_two]; ring

/-! ### Unboundedness of `heatTransform counterSymbol` -/

theorem norm_heatTransform_term_off_le {N n : ℕ} (hne : n ≠ N) :
    ‖heatTransform (term n) (centerPt N)‖ ≤ (2⁻¹ : ℝ) ^ (n + 4) := by
  have hpull : heatTransform (term n) (centerPt N) =
      (((n : ℝ) + 1 : ℝ) : ℂ) *
        heatTransform (truncBlock (blockRadius n) (cutoffRadius n)) (centerPt N - centerPt n) := by
    rw [← heatTransform_comp_sub, heatTransform, heatTransform]
    simp only [term, mul_assoc]
    rw [integral_const_mul]
    ring
  rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdist : cutoffRadius n + sepScale n ≤ ‖centerPt N - centerPt n‖ := by
    have := norm_centerPt_sub_ge hne
    linarith [cutoffRadius_pos N, sepScale_pos N]
  have h1 := norm_heatTransform_truncBlock_le (blockRadius_pos n) (cutoffRadius_pos n)
    (sepScale_pos n).le hdist
  have hpoly : ((n : ℝ) + 1) * cutoffRadius n ^ 2 ≤
      Real.exp (((n : ℝ) + 1) + cutoffRadius n ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp ((n : ℝ) + 1)])
      (by linarith [Real.add_one_le_exp (cutoffRadius n ^ 2)]) (by positivity) (Real.exp_pos _).le
  calc ((n : ℝ) + 1) *
          ‖heatTransform (truncBlock (blockRadius n) (cutoffRadius n))
            (centerPt N - centerPt n)‖
      ≤ ((n : ℝ) + 1) * (cutoffRadius n ^ 2 * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (((n : ℝ) + 1) * cutoffRadius n ^ 2) *
          Real.exp (blockRadius n ^ 2 - sepScale n ^ 2) := by ring
    _ ≤ Real.exp (((n : ℝ) + 1) + cutoffRadius n ^ 2) *
          Real.exp (blockRadius n ^ 2 - sepScale n ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (blockRadius n ^ 2 + ((n : ℝ) + 1) + cutoffRadius n ^ 2 - sepScale n ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-((n + 4 : ℕ) : ℝ)) := by
        gcongr
        have hb := sepScale_sq_bound n
        have hS0 : 0 ≤ sepScale n ^ 2 := sq_nonneg _
        have hR0 : 0 ≤ blockRadius n ^ 2 := sq_nonneg _
        push_cast
        linarith
    _ ≤ (2⁻¹ : ℝ) ^ (n + 4) := exp_neg_nat_le_inv_two_pow (n + 4)

theorem heatTransform_counterSymbol_eq_tsum (N : ℕ) :
    heatTransform counterSymbol (centerPt N) =
      ∑' n : ℕ, heatTransform (term n) (centerPt N) := by
  have hpt : ∀ w : ℂ, counterSymbol w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ) =
      ∑' n : ℕ, term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ) := by
    intro w
    by_cases h : ∃ n, w ∈ Metric.ball (centerPt n) (cutoffRadius n)
    · obtain ⟨n₀, hn₀⟩ := h
      rw [counterSymbol_eq_term hn₀, tsum_eq_single n₀]
      intro k hne; simp [term_eq_zero_of_ne hne hn₀]
    · push Not at h
      rw [counterSymbol_eq_zero_of_notMem h]
      simp [fun k => term_eq_zero_of_notMem k (h k)]
  have hint_n : ∀ n : ℕ, Integrable
      (fun w : ℂ => term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)) := by
    intro n
    set M := ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2)
    refine ((integrable_heatKernel (centerPt N)).const_mul M).mono'
      ((measurable_term n).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htb : ‖term n w‖ ≤ M := by
      rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_truncBlock_le (blockRadius_pos n) (cutoffRadius n) (w - centerPt n)) (by positivity)
    exact mul_le_mul_of_nonneg_right htb (Real.exp_pos _).le
  have hnorm_off : ∀ n : ℕ, n ≠ N →
      ∫ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ ≤
        Real.pi * (2⁻¹ : ℝ) ^ (n + 4) := by
    intro n hne
    have hdist : cutoffRadius n + sepScale n ≤ ‖centerPt N - centerPt n‖ := by
      have := norm_centerPt_sub_ge hne
      linarith [cutoffRadius_pos N, sepScale_pos N]
    have hint_ind : Integrable
        ((Metric.ball (centerPt n) (cutoffRadius n)).indicator fun _ : ℂ =>
          ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)) :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hle : ∫ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ ≤
        ∫ w, (Metric.ball (centerPt n) (cutoffRadius n)).indicator
          (fun _ => ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)) w := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint_ind
        (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Metric.ball (centerPt n) (cutoffRadius n)
      · simp only [Set.indicator_of_mem hw, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have htb : ‖term n w‖ ≤ ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2) := by
          rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (norm_truncBlock_le (blockRadius_pos n) (cutoffRadius n) (w - centerPt n))
            (by positivity)
        have hzw : sepScale n ≤ ‖centerPt N - w‖ := by
          have hw' : ‖w - centerPt n‖ < cutoffRadius n := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw
          have : centerPt N - centerPt n = (centerPt N - w) + (w - centerPt n) := by ring
          have htri := norm_add_le (centerPt N - w) (w - centerPt n)
          rw [← this] at htri
          linarith
        have hsep0 : 0 ≤ sepScale n := (sepScale_pos n).le
        have hexp : Real.exp (-‖centerPt N - w‖ ^ 2) ≤ Real.exp (-sepScale n ^ 2) := by gcongr
        calc ‖term n w‖ * Real.exp (-‖centerPt N - w‖ ^ 2)
            ≤ (((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2)) * Real.exp (-sepScale n ^ 2) :=
              mul_le_mul htb hexp (Real.exp_pos _).le (by positivity)
          _ = ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2) := by
              rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      · simp [term_eq_zero_of_notMem n hw, hw]
    have hval : ∫ w, (Metric.ball (centerPt n) (cutoffRadius n)).indicator
          (fun _ => ((n : ℝ) + 1) * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)) w =
        Real.pi * (((n : ℝ) + 1) * cutoffRadius n ^ 2 *
          Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)) := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        show (volume.real (Metric.ball (centerPt n) (cutoffRadius n))) =
          Real.pi * cutoffRadius n ^ 2 by
          rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (cutoffRadius_pos n).le]
          simp [mul_comm]]
      ring
    refine hle.trans (hval.le.trans ?_)
    have hpoly : ((n : ℝ) + 1) * cutoffRadius n ^ 2 ≤
        Real.exp (((n : ℝ) + 1) + cutoffRadius n ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp ((n : ℝ) + 1)])
        (by linarith [Real.add_one_le_exp (cutoffRadius n ^ 2)]) (by positivity) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    calc ((n : ℝ) + 1) * cutoffRadius n ^ 2 * Real.exp (blockRadius n ^ 2 - sepScale n ^ 2)
        ≤ Real.exp (((n : ℝ) + 1) + cutoffRadius n ^ 2) *
            Real.exp (blockRadius n ^ 2 - sepScale n ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp (blockRadius n ^ 2 + ((n : ℝ) + 1) + cutoffRadius n ^ 2 - sepScale n ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((n + 4 : ℕ) : ℝ)) := by
          gcongr
          have hb := sepScale_sq_bound n
          have hS0 : 0 ≤ sepScale n ^ 2 := sq_nonneg _
          have hR0 : 0 ≤ blockRadius n ^ 2 := sq_nonneg _
          push_cast
          linarith
      _ ≤ (2⁻¹ : ℝ) ^ (n + 4) := exp_neg_nat_le_inv_two_pow (n + 4)
  have hsumm_int : Summable fun n : ℕ =>
      ∫ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ := by
    have hgeom4 : Summable fun n : ℕ => Real.pi * (2⁻¹ : ℝ) ^ (n + 4) := by
      have : (fun n : ℕ => Real.pi * (2⁻¹ : ℝ) ^ (n + 4)) =
          fun n => (Real.pi / 16) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_add, one_div]; norm_num; ring
      rw [this]
      exact summable_geometric_two.mul_left _
    have hmaj : Summable fun n : ℕ =>
        (if n = N then ∫ w : ℂ, ‖term N w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ else 0) +
          Real.pi * (2⁻¹ : ℝ) ^ (n + 4) :=
      (hasSum_ite_eq N _).summable.add hgeom4
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hmaj
    by_cases h : n = N
    · subst h; simp only [ite_true]; linarith [show (0 : ℝ) ≤ Real.pi * (2⁻¹ : ℝ) ^ (n + 4) by
        positivity]
    · simp only [h, ite_false, zero_add]; exact hnorm_off n h
  have hsum_lint : ∑' n : ℕ,
      ∫⁻ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ₑ ≠ ⊤ := by
    have hconv : ∀ n, ∫⁻ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖ₑ =
        ENNReal.ofReal (∫ w : ℂ, ‖term n w * (Real.exp (-‖centerPt N - w‖ ^ 2) : ℂ)‖) := fun n => by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_n n).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      congr 1 with w
      rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsumm_int]
    exact ENNReal.ofReal_ne_top
  rw [heatTransform]
  simp_rw [hpt]
  rw [integral_tsum (fun n => (hint_n n).aestronglyMeasurable) hsum_lint]
  rw [← tsum_mul_left]
  rfl

/-- At `z = a_N`, `‖H_{1/4} counterSymbol(a_N)‖ ≥ (N + 1) / 2`. -/
theorem half_succ_le_norm_heatTransform_counterSymbol (N : ℕ) :
    ((N : ℝ) + 1) / 2 ≤ ‖heatTransform counterSymbol (centerPt N)‖ := by
  rw [heatTransform_counterSymbol_eq_tsum N]
  have hmain : (7 / 8 : ℝ) * ((N : ℝ) + 1) ≤ ‖heatTransform (term N) (centerPt N)‖ := by
    have hpull : heatTransform (term N) (centerPt N) =
        (((N : ℝ) + 1 : ℝ) : ℂ) *
          heatTransform (truncBlock (blockRadius N) (cutoffRadius N)) 0 := by
      have hsub := heatTransform_comp_sub (truncBlock (blockRadius N) (cutoffRadius N))
        (centerPt N) (centerPt N)
      rw [sub_self] at hsub
      rw [← hsub, heatTransform, heatTransform]
      simp only [term, mul_assoc]
      rw [integral_const_mul]
      ring
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := one_sub_le_norm_heatTransform_truncBlock (blockRadius_pos N) (tailTol_pos N).le
      (fun _ hz => cutoffRadius_spec N hz)
    have h2 := tailTol_le_eighth N
    have h3 : (7 / 8 : ℝ) ≤ ‖heatTransform (truncBlock (blockRadius N) (cutoffRadius N)) 0‖ := by
      linarith
    nlinarith
  let rest : ℕ → ℂ := fun n => if n = N then 0 else heatTransform (term n) (centerPt N)
  have hgeom4 : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 4) := by
    have : (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 4)) = fun n => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [pow_add, one_div]; norm_num; ring
    rw [this]
    exact summable_geometric_two.mul_left _
  have hrest_bd : ∀ n, ‖rest n‖ ≤ (2⁻¹ : ℝ) ^ (n + 4) := fun n => by
    dsimp only [rest]
    by_cases h : n = N
    · simp only [h, ite_true, norm_zero]; positivity
    · simp only [h, ite_false]; exact norm_heatTransform_term_off_le h
  have hrest_summ : Summable fun n => ‖rest n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hrest_bd hgeom4
  have hrest_norm : ‖∑' n, rest n‖ ≤ 1 / 8 := by
    calc ‖∑' n, rest n‖
        ≤ ∑' n, ‖rest n‖ := norm_tsum_le_tsum_norm hrest_summ
      _ ≤ ∑' n, (2⁻¹ : ℝ) ^ (n + 4) := Summable.tsum_le_tsum hrest_bd hrest_summ hgeom4
      _ = (1 / 16 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
          rw [← tsum_mul_left]
          congr 1 with n; rw [pow_add, one_div]; norm_num; ring
      _ = 1 / 8 := by rw [tsum_geometric_two]; norm_num
  have hdecomp : (∑' n, heatTransform (term n) (centerPt N)) =
      heatTransform (term N) (centerPt N) + ∑' n, rest n := by
    have hpt : (fun n => heatTransform (term n) (centerPt N)) =
        fun n => (if n = N then heatTransform (term N) (centerPt N) else 0) + rest n := by
      ext n; dsimp only [rest]; by_cases h : n = N <;> simp [h]
    rw [hpt, Summable.tsum_add (hasSum_ite_eq N _).summable hrest_summ.of_norm, tsum_ite_eq]
  rw [hdecomp]
  have htri := norm_sub_norm_le (heatTransform (term N) (centerPt N)) (-(∑' n, rest n))
  rw [sub_neg_eq_add, norm_neg] at htri
  have hn1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  linarith

/-- The heat transform `H_{1/4} counterSymbol` is unbounded on `ℂ`. -/
theorem not_bounded_heatTransform_counterSymbol :
    ¬ ∃ M : ℝ, ∀ z : ℂ, ‖heatTransform counterSymbol z‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
  have h1 := half_succ_le_norm_heatTransform_counterSymbol N
  have h2 := hM (centerPt N)
  linarith

/-! ### Disproof of the Berger–Coburn conjecture -/

/-- **Counterexample to the Berger–Coburn conjecture:** an explicit measurable admissible symbol
with bounded Toeplitz form and unbounded `t = 1/4` heat transform. -/
theorem bergerCoburn_counterexample :
    ∃ g : ℂ → ℂ, Measurable g ∧
      (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded g ∧
      ¬ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M :=
  ⟨counterSymbol, measurable_counterSymbol, integrable_counterSymbol_mul_coherent_sq,
    toeplitzBounded_counterSymbol, not_bounded_heatTransform_counterSymbol⟩

/-- **Refutation of the Berger–Coburn conjecture** in the exact statement of
`WantedExt/Analysis/BergerCoburnHeatFlowWanted.lean`. -/
theorem conjecture_refuted :
    ¬ ∀ g : ℂ → ℂ, Measurable g →
        (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) →
        (ToeplitzBounded g ↔ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M) := by
  intro hconj
  obtain ⟨g, hg, hadm, hT, hunb⟩ := bergerCoburn_counterexample
  exact hunb ((hconj g hg hadm).1 hT)

end MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
