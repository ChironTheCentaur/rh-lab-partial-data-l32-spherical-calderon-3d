/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-!
# The cross terms of the Bukhgeim uniqueness identity vanish in `L²(dz₀)` (DT link 5, L2b-3)

In Blåsten–Imanuvilov–Yamamoto's uniqueness identity for bounded potentials, the two cross terms
have the form

`a · ∫ P(z) (S(z) - S(z₀)) e^{2π i a (x - x₀)(y - y₀)} dz`

with `P = ∂̄⁻¹(q₁ - q₂) ∈ L¹ ∩ L²` and `S = ∂⁻¹ q₂` bounded. Since the moment is the centre
average (`bukhgeimMoment_eq_centreAvg`), this is
`(a E_a (P S) - P S)(z₀) - S(z₀) (a E_a P - P)(z₀)`, and both brackets tend to `0` in `L²(dz₀)` by
`BukhgeimCentreAverageConvergence.tendsto_eLpNorm_centreAvg_sub` (BIY Lemma 3.3, `s = 0`).
No Calderón–Zygmund estimate is needed.

* `tendsto_eLpNorm_crossTerm`: the abstract statement, for `P ∈ L¹ ∩ L²` and measurable bounded `S`.
* `enorm_kernelApply_le_of_isCauchyType`, `exists_bound_kernelApply_of_isCauchyType`: a
  Cauchy-type integral operator on `D_ρ` (`∂̄⁻¹`, `∂⁻¹`, and their twisted forms) sends bounded
  functions to bounded functions, with an explicit constant valid at every point of `ℂ`.
* `tendsto_eLpNorm_crossTerm_cauchyType`: the cross term with `S` the Cauchy-type transform of a
  bounded measurable `q` on `D_ρ`, read in real coordinates `z ↦ z.1 + i z.2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D

open MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-! ### Moments are centre averages -/

/-- The Bukhgeim moment of `g` at `z₀` is the centre average of `g` at `z₀`. -/
theorem bukhgeimMoment_eq_centreAvg (g : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    bukhgeimMoment g a z₀ = centreAvg a g z₀ := by
  unfold bukhgeimMoment centreAvg
  congr 1; ext z
  rw [← chirp_neg_neg a (z₀.1 - z.1) (z₀.2 - z.2), neg_sub, neg_sub]

theorem centreAvg_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) (a : ℝ) (z : ℝ × ℝ) :
    centreAvg a (fun z₀ => c * f z₀) z = c * centreAvg a f z := by
  unfold centreAvg
  rw [← integral_const_mul]
  congr 1; ext z₀; ring

/-- **The cross-term identity.** -/
theorem crossTerm_eq {P S : ℝ × ℝ → ℂ} (hP : Integrable P) (hPS : Integrable fun z => P z * S z)
    (a : ℝ) (z₀ : ℝ × ℝ) :
    (a : ℂ) * bukhgeimMoment (fun z => P z * (S z - S z₀)) a z₀ =
      ((a : ℂ) * centreAvg a (fun z => P z * S z) z₀ - P z₀ * S z₀) -
        S z₀ * ((a : ℂ) * centreAvg a P z₀ - P z₀) := by
  have e : (fun z => P z * (S z - S z₀)) = fun z => P z * S z - S z₀ * P z := by
    ext z; ring
  rw [bukhgeimMoment_eq_centreAvg, e, centreAvg_sub hPS (hP.const_mul _), centreAvg_const_mul]
  ring

/-! ### The abstract cross term -/

/-- **Cross terms vanish in `L²(dz₀)`.** For `P ∈ L¹ ∩ L²(ℝ²)` and a measurable `S` bounded by
`M`, `a ∫ P(z) (S(z) - S(z₀)) e^{2π i a (x - x₀)(y - y₀)} dz → 0` in `L²(dz₀)` as `a → ∞`. -/
theorem tendsto_eLpNorm_crossTerm {P S : ℝ × ℝ → ℂ} {M : ℝ≥0} (hP1 : Integrable P)
    (hP2 : MemLp P 2) (hS : AEStronglyMeasurable S volume) (hSM : ∀ z, ‖S z‖ ≤ M) :
    Tendsto (fun a : ℝ => eLpNorm (fun z₀ => (a : ℂ) *
      bukhgeimMoment (fun z => P z * (S z - S z₀)) a z₀) 2 volume) atTop (𝓝 0) := by
  have hPS1 : Integrable fun z => P z * S z :=
    (hP1.bdd_mul (c := M) hS (Eventually.of_forall hSM)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have hPS2 : MemLp (fun z => P z * S z) 2 := by
    refine (hP2.const_mul (M : ℂ)).of_le (hP2.aestronglyMeasurable.mul hS)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hSM z) (norm_nonneg _)
  have hA := tendsto_eLpNorm_centreAvg_sub hPS1 hPS2
  have hB := tendsto_eLpNorm_centreAvg_sub hP1 hP2
  have hU : Tendsto (fun a : ℝ =>
      eLpNorm (fun z => (a : ℂ) * centreAvg a (fun z => P z * S z) z - P z * S z) 2 volume +
        (M : ℝ≥0∞) * eLpNorm (fun z => (a : ℂ) * centreAvg a P z - P z) 2 volume) atTop
      (𝓝 (0 + (M : ℝ≥0∞) * 0)) :=
    hA.add (ENNReal.Tendsto.const_mul hB (Or.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
    fun a => ?_
  have e : (fun z₀ => (a : ℂ) * bukhgeimMoment (fun z => P z * (S z - S z₀)) a z₀) =
      (fun z => (a : ℂ) * centreAvg a (fun z => P z * S z) z - P z * S z) -
        fun z => S z * ((a : ℂ) * centreAvg a P z - P z) := by
    ext z₀; rw [crossTerm_eq hP1 hPS1, Pi.sub_apply]
  rw [e]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl ?_)
  have hBm : AEStronglyMeasurable (fun z => (a : ℂ) * centreAvg a P z - P z) volume :=
    ((continuous_const.mul (continuous_centreAvg hP1 a)).aestronglyMeasurable).sub
      hP2.aestronglyMeasurable
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (hS.mul hBm)
    (Eventually.of_forall fun z => ?_) 2
  rw [Pi.mul_apply, eNorm_mul]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hSM z)

/-! ### Cauchy-type transforms of bounded functions are bounded -/

/-- Near the diagonal a Cauchy-type kernel is below the cut Coulomb kernel, and away from it below
the constant `1 / (π R)`. -/
theorem enorm_le_cut_add_of_isCauchyType {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) {R : ℝ}
    (hR : 0 < R) (p : ℂ × ℂ) :
    ‖k p‖ₑ ≤ coulombCut R p + ENNReal.ofReal (π⁻¹ * R⁻¹) := by
  by_cases h : dist p.1 p.2 < R
  · exact (hk.enorm_le_cut h).trans le_self_add
  · replace h := not_lt.1 h
    refine le_add_left ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hk.le p).trans ?_)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hR h) (inv_nonneg.2 pi_pos.le)

/-- The row integral of a Cauchy-type kernel over `D_ρ`, at any point `z ∈ ℂ`. -/
theorem lintegral_row_le_of_isCauchyType {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) {R : ℝ}
    (hR : 0 < R) (z : ℂ) :
    ∫⁻ ζ, ‖k (z, ζ)‖ₑ ∂μD ρ ≤
      ENNReal.ofReal (2 * R) + ENNReal.ofReal (π⁻¹ * R⁻¹) * volume (disc ρ) := by
  calc ∫⁻ ζ, ‖k (z, ζ)‖ₑ ∂μD ρ
      ≤ ∫⁻ ζ, (coulombCut R (z, ζ) + ENNReal.ofReal (π⁻¹ * R⁻¹)) ∂μD ρ :=
        lintegral_mono fun ζ => enorm_le_cut_add_of_isCauchyType hk hR _
    _ = ∫⁻ ζ, coulombCut R (z, ζ) ∂μD ρ + ENNReal.ofReal (π⁻¹ * R⁻¹) * volume (disc ρ) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (2 * R) + ENNReal.ofReal (π⁻¹ * R⁻¹) * volume (disc ρ) := by
        gcongr
        rw [← lintegral_coulombCut_row R z]
        exact setLIntegral_le_lintegral _ _

/-- **`L^∞ → L^∞` bound for Cauchy-type operators on `D_ρ`**, valid at every point of `ℂ`. -/
theorem enorm_kernelApply_le_of_isCauchyType {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ)
    {R : ℝ} (hR : 0 < R) {q : ℂ → ℂ} {M : ℝ≥0} (hq : ∀ᵐ ζ ∂μD ρ, ‖q ζ‖ₑ ≤ M) (z : ℂ) :
    ‖kernelApply (μD ρ) k q z‖ₑ ≤
      M * (ENNReal.ofReal (2 * R) + ENNReal.ofReal (π⁻¹ * R⁻¹) * volume (disc ρ)) := by
  refine (enorm_kernelApply_le k q z).trans ?_
  calc ∫⁻ ζ, ‖k (z, ζ)‖ₑ * ‖q ζ‖ₑ ∂μD ρ
      ≤ ∫⁻ ζ, ‖k (z, ζ)‖ₑ * (M : ℝ≥0∞) ∂μD ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hq] with ζ h
        gcongr
    _ = (∫⁻ ζ, ‖k (z, ζ)‖ₑ ∂μD ρ) * M := lintegral_mul_const' _ _ ENNReal.coe_ne_top
    _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact lintegral_row_le_of_isCauchyType hk ρ hR z

theorem exists_bound_kernelApply_of_isCauchyType {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k)
    (ρ : ℝ) {q : ℂ → ℂ} {M : ℝ≥0} (hq : ∀ ζ, ‖q ζ‖ ≤ M) :
    ∃ C : ℝ≥0, ∀ z, ‖kernelApply (μD ρ) k q z‖ ≤ C := by
  set B : ℝ≥0∞ := M * (ENNReal.ofReal (2 * 1) + ENNReal.ofReal (π⁻¹ * 1⁻¹) * volume (disc ρ))
  have hB : B ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)
  have hq' : ∀ᵐ ζ ∂μD ρ, ‖q ζ‖ₑ ≤ M := Eventually.of_forall fun ζ => by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hq ζ)
  refine ⟨B.toNNReal, fun z => ?_⟩
  have h := enorm_kernelApply_le_of_isCauchyType hk ρ one_pos hq' z
  rw [← ofReal_norm] at h
  rw [ENNReal.coe_toNNReal_eq_toReal]
  exact (ENNReal.ofReal_le_iff_le_toReal hB).1 h

/-! ### The cross term with a Cauchy-type `S` -/

/-- Real coordinates `z ↦ z.1 + i z.2`, the convention of `bukhgeimPhase_eq_chirp`. -/
def toC (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem measurable_toC : Measurable toC := by unfold toC; fun_prop

theorem measurable_kernelApply {k : ℂ × ℂ → ℂ} (hk : Measurable k) (ρ : ℝ) {q : ℂ → ℂ}
    (hq : Measurable q) : Measurable (kernelApply (μD ρ) k q) := by
  have h : StronglyMeasurable fun p : ℂ × ℂ => k p * q p.2 :=
    (hk.mul (hq.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := μD ρ)).measurable

/-- **The BIY cross term for a bounded contrast.** For `P ∈ L¹ ∩ L²(ℝ²)` and `S` a Cauchy-type
transform on `D_ρ` (`∂̄⁻¹` or `∂⁻¹`) of a bounded measurable `q`,
`a ∫ P(z) (S(z) - S(z₀)) e^{2π i a (x - x₀)(y - y₀)} dz → 0` in `L²(dz₀)`. -/
theorem tendsto_eLpNorm_crossTerm_cauchyType {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ)
    {q : ℂ → ℂ} (hqm : Measurable q) {M : ℝ≥0} (hq : ∀ ζ, ‖q ζ‖ ≤ M) {P : ℝ × ℝ → ℂ}
    (hP1 : Integrable P) (hP2 : MemLp P 2) :
    Tendsto (fun a : ℝ => eLpNorm (fun z₀ => (a : ℂ) * bukhgeimMoment (fun z => P z *
      (kernelApply (μD ρ) k q (toC z) - kernelApply (μD ρ) k q (toC z₀))) a z₀) 2 volume) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_bound_kernelApply_of_isCauchyType hk ρ hq
  exact tendsto_eLpNorm_crossTerm (S := fun z => kernelApply (μD ρ) k q (toC z)) hP1 hP2
    ((measurable_kernelApply hk.meas ρ hqm).comp measurable_toC).aestronglyMeasurable
    fun z => hC _

end MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D
