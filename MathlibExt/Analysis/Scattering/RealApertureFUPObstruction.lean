/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# The Born-branch FUP hypothesis fails for every bounded (physical) aperture

The Born branch of `closedForm_nonlinear_diffraction_tomography_master_theorem` and of
`nonlinear_diffraction_tomography_3D_unified_pillar` takes, as a hypothesis,

  `‖spatialProj X hX * spectralProj (jointMask Y) _‖ ≤ α` with `α < 1`,

where `X` is the scatterer support and `jointMask Y = ⋂ j, Y j` is the set of frequencies that
**no** view observes (the data of view `j` is `P_{(Y j)ᶜ}` of the scattered source, see
`helmholtzMaskedMeasBilin`). On main this hypothesis is discharged only for porous
"super-Ewald" witness masks, whose unobserved set is a small bounded ball, i.e. whose
*observed* set contains every frequency outside that ball.

A real measurement at wavenumber `k` only sees frequencies on the Ewald sphere, all inside the
Ewald ball `closedBall 0 (|k| / π)` (the convention of `superEwaldMask3D_outside_ewaldBall`). So
for real data every observed band `(Y j)ᶜ` is bounded. This file proves that then the
hypothesis can never hold:

* `norm_spatialProj_mul_spectralProj_eq_one`: if `0 < volume X < ∞` and `Yᶜ` is bounded
  (in any dimension `d ≥ 1`), then `‖P_X P_Y‖ = 1`.
* `not_norm_spatialProj_mul_spectralProj_jointMask_le_of_ewald`: for any finite family of views
  whose observed bands lie in their Ewald balls, no `α < 1` bounds `‖P_X P_{jointMask Y}‖`.

Proof: modulate `1_X` by `x ↦ 𝐞 ⟪x, ξ₀⟫`. The modulated function `g` is still supported in `X`,
and its Fourier transform is `𝓕 1_X (· - ξ₀)`, which by Riemann–Lebesgue is uniformly small
on the bounded observed band once `‖ξ₀‖` is large. So `P_Y g ≈ g` and `P_X P_Y g ≈ g`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.RealApertureFUPObstruction

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

section Obstruction

variable {d : ℕ}

/-- The modulated indicator `x ↦ 1_X(x) 𝐞 ⟪x, ξ₀⟫`. -/
def modIndicator (X : Set (Rd d)) (ξ₀ : Rd d) : Rd d → ℂ :=
  X.indicator fun x => (𝐞 ⟪x, ξ₀⟫ : ℂ)

theorem norm_modIndicator (X : Set (Rd d)) (ξ₀ x : Rd d) :
    ‖modIndicator X ξ₀ x‖ = ‖X.indicator (fun _ => (1 : ℂ)) x‖ := by
  unfold modIndicator
  by_cases hx : x ∈ X <;> simp [hx]

theorem aestronglyMeasurable_modIndicator {X : Set (Rd d)} (hX : MeasurableSet X) (ξ₀ : Rd d) :
    AEStronglyMeasurable (modIndicator X ξ₀) volume := by
  unfold modIndicator
  refine (Continuous.aestronglyMeasurable ?_).indicator hX
  exact continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))

theorem integrable_modIndicator {X : Set (Rd d)} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (ξ₀ : Rd d) : Integrable (modIndicator X ξ₀) volume := by
  have hmeas := aestronglyMeasurable_modIndicator hX ξ₀
  unfold modIndicator at hmeas ⊢
  rw [integrable_indicator_iff hX]
  refine Measure.integrableOn_of_bounded (M := 1) hXfin ?_ (ae_of_all _ fun x => ?_)
  · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable
  · simp

theorem memLp_modIndicator {X : Set (Rd d)} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (ξ₀ : Rd d) : MemLp (modIndicator X ξ₀) 2 volume := by
  have : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hXfin
  unfold modIndicator
  rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
  refine MemLp.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
  · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable
  · simp

/-- The Fourier transform of the modulated indicator is the translated Fourier transform of
`1_X`. -/
theorem fourier_modIndicator (X : Set (Rd d)) (ξ₀ ξ : Rd d) :
    𝓕 (modIndicator X ξ₀) ξ = 𝓕 (X.indicator fun _ => (1 : ℂ)) (ξ - ξ₀) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  congr 1
  ext v
  unfold modIndicator
  by_cases hv : v ∈ X
  · simp only [Set.indicator_of_mem hv, Circle.smul_def, smul_eq_mul, mul_one]
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right]
    congr 3
    ring
  · simp [Set.indicator_of_notMem hv]

/-- **Riemann–Lebesgue on a bounded band.** For every `δ > 0` and every radius `K` there is a
modulation frequency `ξ₀` such that `‖𝓕 (modIndicator X ξ₀)‖ ≤ δ` on `closedBall 0 K`. -/
theorem exists_fourier_modIndicator_small (hd : 0 < d) (X : Set (Rd d)) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ξ₀ : Rd d, ∀ ξ ∈ closedBall (0 : Rd d) K, ‖𝓕 (modIndicator X ξ₀) ξ‖ ≤ δ := by
  have hRL := tendsto_integral_exp_inner_smul_cocompact
    (V := Rd d) (E := ℂ) (X.indicator fun _ => (1 : ℂ))
  have hev : ∀ᶠ w in cocompact (Rd d),
      ‖∫ v, 𝐞 (-⟪v, w⟫) • (X.indicator fun _ => (1 : ℂ)) v‖ < δ := by
    have := (Metric.tendsto_nhds.mp hRL) δ hδ
    simpa [dist_eq_norm] using this
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, Filter.eventually_comap,
    Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let e : Rd d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨(|M| + |K| + 1) • e, fun ξ hξ => ?_⟩
  rw [fourier_modIndicator, Real.fourier_eq]
  refine (hM ‖ξ - (|M| + |K| + 1) • e‖ ?_ (ξ - (|M| + |K| + 1) • e) rfl).le
  have hξK : ‖ξ‖ ≤ |K| := (mem_closedBall_zero_iff.mp hξ).trans (le_abs_self K)
  have h1 : ‖(|M| + |K| + 1) • e‖ = |M| + |K| + 1 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ‖(|M| + |K| + 1) • e‖ - ‖ξ‖ ≤ ‖ξ - (|M| + |K| + 1) • e‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  linarith [le_abs_self M]

/-- **Main obstruction.** In any dimension `d ≥ 1`, if the support `X` has positive finite
measure and the observed frequency band `Yᶜ` is bounded, then `‖P_X P_Y‖ = 1`. -/
theorem norm_spatialProj_mul_spectralProj_eq_one (hd : 0 < d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤)
    {K : ℝ} (hYc : Yᶜ ⊆ closedBall (0 : Rd d) K) :
    ‖spatialProj X hX * spectralProj Y hY‖ = 1 := by
  set T := spatialProj X hX * spectralProj Y hY
  refine le_antisymm ?_ ?_
  · calc ‖T‖ ≤ ‖spatialProj X hX‖ * ‖spectralProj Y hY‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_spatialProj_le_one X hX) (norm_spectralProj_le_one Y hY)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- The common `L²` norm `N` of every modulated indicator.
  set B : Set (Rd d) := closedBall (0 : Rd d) K
  set N : ℝ := ((volume X) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal with hN
  set VB : ℝ := ((volume B) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal with hVB
  have hNpos : 0 < N := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (ENNReal.rpow_pos hXpos hXfin).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hXfin
  have hVB0 : 0 ≤ VB := ENNReal.toReal_nonneg
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  -- Norm of the `L²` class of a modulated indicator.
  have hnormg : ∀ ξ₀ : Rd d, ‖(memLp_modIndicator hX hXfin ξ₀).toLp (modIndicator X ξ₀)‖ = N := by
    intro ξ₀
    rw [Lp.norm_toLp, hN]
    congr 1
    rw [eLpNorm_congr_norm_ae (g := X.indicator fun _ => (1 : ℂ))
      (aestronglyMeasurable_modIndicator hX ξ₀)
      ((aestronglyMeasurable_const).indicator hX)
      (ae_of_all _ fun x => norm_modIndicator X ξ₀ x),
      eLpNorm_indicator_const hX.nullMeasurableSet (by norm_num) (by norm_num)]
    simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε * N / (VB + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨ξ₀, hξ₀⟩ := exists_fourier_modIndicator_small hd X K hδ
  set g := (memLp_modIndicator hX hXfin ξ₀).toLp (modIndicator X ξ₀)
  have hgcoe : (g : Rd d → ℂ) =ᵐ[volume] modIndicator X ξ₀ :=
    (memLp_modIndicator hX hXfin ξ₀).coeFn_toLp
  -- `g` is supported in `X`.
  have hPXg : spatialProj X hX g = g := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX g, hgcoe] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2]
      unfold modIndicator
      rw [Set.indicator_of_notMem hx]
  -- The unobserved-complement part of `g` is small.
  have hsmall : ‖spectralProj Yᶜ hY.compl g‖ ≤ δ * VB := by
    rw [← Lp.norm_fourier_eq, fourier_spectralProj, Lp.norm_def,
      eLpNorm_congr_ae (spatialProj_coeFn Yᶜ hY.compl (𝓕 g))]
    have hF : ((𝓕 g : L2R d) : Rd d → ℂ) =ᵐ[volume] 𝓕 (modIndicator X ξ₀) :=
      (fourier_ae_eq_L2_Rd (integrable_modIndicator hX hXfin ξ₀)
        (memLp_modIndicator hX hXfin ξ₀)).symm
    have hle : eLpNorm (Yᶜ.indicator ((𝓕 g : L2R d) : Rd d → ℂ)) 2 volume ≤
        eLpNorm (B.indicator fun _ => (δ : ℂ)) 2 volume := by
      refine eLpNorm_mono_ae
        ((Lp.aestronglyMeasurable (𝓕 g : L2R d)).indicator hY.compl) ?_
      filter_upwards [hF] with ξ hξ
      by_cases hξY : ξ ∈ Yᶜ
      · have hξB : ξ ∈ B := hYc hξY
        rw [Set.indicator_of_mem hξY, Set.indicator_of_mem hξB, hξ, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ]
        exact hξ₀ ξ hξB
      · rw [Set.indicator_of_notMem hξY, norm_zero]
        exact norm_nonneg _
    rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num)
      (by norm_num)] at hle
    calc (eLpNorm (Yᶜ.indicator ((𝓕 g : L2R d) : Rd d → ℂ)) 2 volume).toReal
        ≤ (‖(δ : ℂ)‖ₑ * volume B ^ (1 / (2 : ℝ≥0∞).toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin)) hle
      _ = δ * VB := by
          rw [ENNReal.toReal_mul, hVB]
          congr 1
          simp [abs_of_pos hδ]
  -- `T g = g - P_X P_{Yᶜ} g`.
  have hTg : T g = g - spatialProj X hX (spectralProj Yᶜ hY.compl g) := by
    have hsum := congrArg (fun A : L2R d →L[ℂ] L2R d => A g) (spectralProj_add_compl Y hY)
    simp only [add_apply] at hsum
    have hPY : spectralProj Y hY g = g - spectralProj Yᶜ hY.compl g := eq_sub_of_add_eq hsum
    change spatialProj X hX (spectralProj Y hY g) = _
    rw [hPY, map_sub, hPXg]
  have hTlow : N - δ * VB ≤ ‖T‖ * N := by
    calc N - δ * VB ≤ ‖g‖ - ‖spatialProj X hX (spectralProj Yᶜ hY.compl g)‖ := by
          rw [hnormg ξ₀]
          have := (spatialProj X hX).le_opNorm (spectralProj Yᶜ hY.compl g)
          have h1 := norm_spatialProj_le_one X hX
          nlinarith [norm_nonneg (spectralProj Yᶜ hY.compl g)]
      _ ≤ ‖T g‖ := by rw [hTg]; exact norm_sub_norm_le _ _
      _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ = ‖T‖ * N := by rw [hnormg ξ₀]
  have hδVB : δ * VB ≤ ε * N := by
    have : δ * VB = ε * N * (VB / (VB + 1)) := by
      simp only [δ]; field_simp
    rw [this]
    have : VB / (VB + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [mul_pos hε hNpos]
  have : N * 1 ≤ N * (‖T‖ + ε) := by nlinarith
  exact le_of_mul_le_mul_left this hNpos

/-- No contraction constant `α < 1` exists for a bounded observed band. -/
theorem not_norm_spatialProj_mul_spectralProj_le_of_bounded (hd : 0 < d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤)
    {K : ℝ} (hYc : Yᶜ ⊆ closedBall (0 : Rd d) K) {α : ℝ} (hα1 : α < 1) :
    ¬ ‖spatialProj X hX * spectralProj Y hY‖ ≤ α := by
  rw [norm_spatialProj_mul_spectralProj_eq_one hd hX hY hXpos hXfin hYc]
  exact not_le.mpr hα1

/-- **Multi-view form, the exact hypothesis of the Born branch.** If every view `j` at
wavenumber `k j` observes only frequencies in its Ewald ball `closedBall 0 (|k j| / π)`, the
scatterer support `X` has positive measure and lies in a ball, then no `α < 1` satisfies
`‖P_X P_{jointMask Y}‖ ≤ α`. -/
theorem not_norm_spatialProj_mul_spectralProj_jointMask_le_of_ewald (hd : 0 < d)
    {ι : Type*} [Finite ι] (k : ι → ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : Rd d) R) (hXpos : 0 < volume X)
    (hEwald : ∀ j, (Y j)ᶜ ⊆ closedBall (0 : Rd d) (|k j| / Real.pi)) {α : ℝ} (hα1 : α < 1) :
    ¬ ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α := by
  have := Fintype.ofFinite ι
  have hXfin : volume X ≠ ⊤ :=
    (measure_mono hXsub).trans_lt measure_closedBall_lt_top |>.ne
  refine not_norm_spatialProj_mul_spectralProj_le_of_bounded hd hX _ hXpos hXfin
    (K := ∑ j, |k j| / Real.pi) ?_ hα1
  intro ξ hξ
  simp only [jointMask, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hξ
  obtain ⟨j, hj⟩ := hξ
  have hball := mem_closedBall_zero_iff.mp (hEwald j hj)
  refine mem_closedBall_zero_iff.mpr (hball.trans ?_)
  exact Finset.single_le_sum (f := fun j => |k j| / Real.pi)
    (fun i _ => div_nonneg (abs_nonneg _) Real.pi_pos.le) (Finset.mem_univ j)

end Obstruction

section BornBranch

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-- **The Born-branch hypothesis of the master theorem, for real 3D data.** With the hypothesis
`hnorm` of `closedForm_nonlinear_diffraction_tomography_master_theorem` and `α < 1`, a scatterer
support of positive volume inside a ball, and views whose observed bands lie in their Ewald
balls `closedBall 0 (|k j| / π)`, we get `False`: the Born branch is vacuous for real data. -/
theorem born_branch_fup_hypothesis_false_of_ewald {ι : Type*} [Finite ι] (k : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (hXpos : 0 < volume X)
    (hEwald : ∀ j, (Y j)ᶜ ⊆ closedBall (0 : R3) (|k j| / Real.pi)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα1 : α < 1) : False :=
  not_norm_spatialProj_mul_spectralProj_jointMask_le_of_ewald (d := 3) (by norm_num) k hX Y hY
    hXsub hXpos hEwald hα1 hnorm

end BornBranch

end MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
