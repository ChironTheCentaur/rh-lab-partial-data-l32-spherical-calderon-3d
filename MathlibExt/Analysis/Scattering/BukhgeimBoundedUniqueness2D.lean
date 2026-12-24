/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D
public import MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

/-!
# Averaged uniqueness for bounded contrasts in 2D (DT link 5, rung R5)

The pieces of the bounded-contrast series (R1-R4b) are assembled into the averaged Bukhgeim
argument of Blåsten–Imanuvilov–Yamamoto / Cârstea–Wang: equal exterior data force equal
**bounded measurable** potentials, with no regularity beyond `L^∞`.

## Headlines

* `ae_eq_of_exteriorDataSubset_of_bounded`: if `q₁, q₂` are bounded, measurable, agree outside
  `D_ρ`, and the exterior data of `q₁` are contained in those of `q₂`
  (`BukhgeimCauchyData2D.ExteriorDataSubset`), then `q₁ = q₂` almost everywhere.
* `ae_eq_of_exteriorData_helmholtz_of_bounded`: the same for Helmholtz contrasts
  `k² (1 + η)`, `k ≠ 0`, `η` bounded measurable and vanishing outside `D_ρ`.

## Proof outline

* CGO solutions `u₁ = e^Φ + e^{Φ̄} W₁` for `q₁` (R4b) and `u₂` = conjugate of the CGO for
  `conj q₂` at `-σ`, built on `D_{ρ+2}` with a smooth cutoff `χ = 1` on `D̄_ρ`, so they are
  weak solutions on all of `D_ρ` and #765's weak Alessandrini identity applies (`isWeakSol_cgo`).
* `u₁ u₂ = e + W₁ + conj W₂ + ē W₁ conj W₂` (`cgo_pair_mul`).
* Leading part of `W` is `B = ∂⁻¹(e χ (S − S(z₀)))`; by antisymmetry of `∂⁻¹`
  (`integral_mul_kernelApply_conj`) and the transfer `ℂ ≃ ℝ²` the pairing `∫ (q₁ − q₂) B` is
  the cross term of `BukhgeimCrossTerms2D`, which tends to `0` in `L²(dz₀)` after scaling by `a`
  (`tendsto_eLpNorm_integral_mul_neumannInit`, and its `-σ` form by conjugation).
* `W − B` is `O(|σ|^{-1/2-6/11})` and the mixed term `O(|σ|^{-12/11})`, both `o(1/|σ|)` uniformly
  in `z₀` (`norm_neumannSol_sub_init_le`, `norm_pairing_sub_le`).
* Hence the averaged moment is `o(1/a)` in `L²(dz₀)` and
  `BukhgeimCentreAverage2D.ae_eq_zero_of_remainder_sq_isLittleO` gives `q₁ − q₂ = 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Laplacian
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D
open MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/-! ### `∂⁻¹` is antisymmetric on bounded functions -/

section Transpose
variable {ρ : ℝ}

theorem conjCauchyKernel_swap (z ζ : ℂ) :
    conjCauchyKernel (z, ζ) = -conjCauchyKernel (ζ, z) := by
  simp only [conjCauchyKernel]
  rw [← neg_sub ζ z, map_neg, mul_neg, inv_neg]

/-- The Cauchy-type kernel is integrable on `D_ρ × D_ρ`. -/
theorem integrable_kernel_prod {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) :
    Integrable k ((μD ρ).prod (μD ρ)) := by
  refine ⟨hk.meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hk.meas.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun z =>
    lintegral_row_le_of_isCauchyType hk ρ one_pos z) ?_
  rw [lintegral_const]
  refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩) ?_
  rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top

/-- **Antisymmetry of `∂⁻¹`** on bounded measurable functions on `D_ρ`. -/
theorem integral_mul_kernelApply_conj {f g : ℂ → ℂ} (hf : Measurable f) (hg : Measurable g)
    {F G : ℝ} (hF : ∀ z, ‖f z‖ ≤ F) (hG : ∀ z, ‖g z‖ ≤ G) :
    ∫ z, f z * kernelApply (μD ρ) conjCauchyKernel g z ∂μD ρ =
      -∫ ζ, kernelApply (μD ρ) conjCauchyKernel f ζ * g ζ ∂μD ρ := by
  have hk := integrable_kernel_prod isCauchyType_conjCauchyKernel ρ
  have hint : Integrable (fun p : ℂ × ℂ => f p.1 * (conjCauchyKernel p * g p.2))
      ((μD ρ).prod (μD ρ)) := by
    refine (hk.norm.const_mul (F * G)).mono' ((hf.comp measurable_fst).mul
      (isCauchyType_conjCauchyKernel.meas.mul (hg.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul]
    have h1 := hF p.1; have h2 := hG p.2
    have h0 : 0 ≤ ‖conjCauchyKernel p‖ := norm_nonneg _
    calc ‖f p.1‖ * (‖conjCauchyKernel p‖ * ‖g p.2‖) ≤ F * (‖conjCauchyKernel p‖ * G) := by
          gcongr; exact (norm_nonneg _).trans h1
      _ = F * G * ‖conjCauchyKernel p‖ := by ring
  unfold kernelApply
  have e1 : ∫ z, f z * ∫ ζ, conjCauchyKernel (z, ζ) * g ζ ∂μD ρ ∂μD ρ =
      ∫ z, ∫ ζ, f z * (conjCauchyKernel (z, ζ) * g ζ) ∂μD ρ ∂μD ρ := by
    congr 1; ext z; rw [integral_const_mul]
  rw [e1, integral_integral_swap hint, ← integral_neg]
  congr 1; ext ζ
  rw [← integral_mul_const, ← integral_neg]
  congr 1; ext z
  rw [conjCauchyKernel_swap]; ring

end Transpose

/-! ### From `ℂ` to `ℝ²` -/

section Transfer

@[simp] theorem toC_re (z : ℝ × ℝ) : (toC z).re = z.1 := by simp [toC]
@[simp] theorem toC_im (z : ℝ × ℝ) : (toC z).im = z.2 := by simp [toC]

theorem toC_eq (z : ℝ × ℝ) : toC z = Complex.measurableEquivRealProd.symm z := by
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd]

theorem integral_comp_toC (H : ℂ → ℂ) : ∫ z : ℝ × ℝ, H (toC z) = ∫ w, H w := by
  simp_rw [toC_eq]
  exact (Complex.volume_preserving_equiv_real_prod.symm _).integral_comp' H

theorem toC_notMem_disc {ρ : ℝ} {z : ℝ × ℝ} (hz : z ∉ Metric.closedBall (0 : ℝ × ℝ) ρ) :
    toC z ∉ disc ρ := by
  intro h
  apply hz
  have h' : ‖toC z‖ < ρ := by simpa [disc] using h
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · have := Complex.abs_re_le_norm (toC z); rw [toC_re] at this
    rw [Real.norm_eq_abs]; linarith
  · have := Complex.abs_im_le_norm (toC z); rw [toC_im] at this
    rw [Real.norm_eq_abs]; linarith

/-- A bounded measurable function cut to `D_ρ`, read in real coordinates, is in every `L^p`. -/
theorem memLp_indicator_toC {P : ℂ → ℂ} (hP : Measurable P) {C : ℝ} (hC : ∀ w, ‖P w‖ ≤ C)
    (ρ : ℝ) (p : ℝ≥0∞) : MemLp (fun z => (disc ρ).indicator P (toC z)) p volume := by
  have hm : Measurable fun z => (disc ρ).indicator P (toC z) :=
    (hP.indicator Metric.isOpen_ball.measurableSet).comp measurable_toC
  have htop : MemLp (fun z => (disc ρ).indicator P (toC z)) ∞ volume :=
    memLp_top_of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun z =>
      (norm_indicator_le_norm_self _ _).trans (hC _))
  exact htop.mono_exponent_of_measure_support_ne_top (s := Metric.closedBall (0 : ℝ × ℝ) ρ)
    (fun z hz => indicator_of_notMem (toC_notMem_disc hz) _) measure_closedBall_lt_top.ne le_top

theorem enorm_conj' (w : ℂ) : ‖conj w‖ₑ = ‖w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]

/-- Conjugation does not change any `L^p` seminorm (no measurability needed). -/
theorem eLpNorm_conj {α : Type*} [MeasurableSpace α] (h : α → ℂ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => conj (h x)) p μ = eLpNorm h p μ := by
  have hm : AEStronglyMeasurable (fun x => conj (h x)) μ ↔ AEStronglyMeasurable h μ :=
    ⟨fun hh => by simpa using Complex.continuous_conj.comp_aestronglyMeasurable hh,
      fun hh => Complex.continuous_conj.comp_aestronglyMeasurable hh⟩
  unfold eLpNorm eLpNorm' eLpNormEssSup
  simp_rw [enorm_conj']
  rw [hm]

theorem eLpNorm_neg_conj {α : Type*} [MeasurableSpace α] (h : α → ℂ) (p : ℝ≥0∞)
    (μ : Measure α) : eLpNorm (fun x => -conj (h x)) p μ = eLpNorm h p μ := by
  rw [show (fun x => -conj (h x)) = -fun x => conj (h x) from rfl, eLpNorm_neg, eLpNorm_conj]

end Transfer

/-! ### The initial correction is a BIY cross term -/

section CrossTerm
variable {ρ : ℝ} (z₀ : ℂ) (σ : ℝ)
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} (hχm : Measurable χ) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)

/-- `S = ∂̄⁻¹(-q/4)` on `D_ρ`, as a function on all of `ℂ`. -/
abbrev sFun (ρ : ℝ) (q : ℂ → ℂ) : ℂ → ℂ :=
  kernelApply (μD ρ) cauchyKernel (fun z => -(1 / 4 : ℂ) * q z)

/-- The cross-term amplitude `χ ∂⁻¹ f`. -/
abbrev pFun (ρ : ℝ) (χ f : ℂ → ℂ) (w : ℂ) : ℂ := kernelApply (μD ρ) conjCauchyKernel f w * χ w

include hq in
theorem measurable_sFun : Measurable (sFun ρ q) :=
  measurable_kernelApply isCauchyType_cauchyKernel.meas ρ (measurable_const.mul hq)

include hQ in
theorem exists_bound_sFun : ∃ C : ℝ≥0, ∀ z, ‖sFun ρ q z‖ ≤ C :=
  exists_bound_kernelApply_of_isCauchyType isCauchyType_cauchyKernel ρ (M := Q) fun z => by
    rw [norm_mul]; norm_num; linarith [hQ z, norm_nonneg (q z)]

theorem cauchyT_qLp : cauchyT ρ (qLp hq hQ ρ : ℂ → ℂ) = sFun ρ q :=
  kernelApply_congr (qLp_ae_eq hq hQ)

include hχm in
theorem measurable_pFun {f : ℂ → ℂ} (hf : Measurable f) : Measurable (pFun ρ χ f) :=
  (measurable_kernelApply isCauchyType_conjCauchyKernel.meas ρ hf).mul hχm

include hCχ in
theorem exists_bound_pFun {f : ℂ → ℂ} {F : ℝ≥0} (hF : ∀ z, ‖f z‖ ≤ F) :
    ∃ C : ℝ, ∀ z, ‖pFun ρ χ f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_kernelApply_of_isCauchyType isCauchyType_conjCauchyKernel ρ hF
  refine ⟨C * Cχ, fun z => ?_⟩
  rw [pFun, norm_mul]
  exact mul_le_mul (hC z) (hCχ z) (norm_nonneg _) C.2

/-- **The initial-correction pairing, transposed.** With `c = S(z₀)`,
`∫ f B = -∫ (χ ∂⁻¹ f) e^{2iσψ} (S - S(z₀))` on `D_ρ`. -/
theorem integral_mul_neumannInit {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ} (hF : ∀ z, ‖f z‖ ≤ F) :
    ∫ z, f z * neumannInit z₀ σ hq hQ hχm hCχ ρ (sFun ρ q z₀) z ∂μD ρ =
      -∫ ζ, pFun ρ χ f ζ * bukhgeimPhase z₀ σ ζ * (sFun ρ q ζ - sFun ρ q z₀) ∂μD ρ := by
  obtain ⟨Cs, hCs⟩ := exists_bound_sFun (ρ := ρ) hQ
  set c := sFun ρ q z₀
  have e1 : ∫ z, f z * neumannInit z₀ σ hq hQ hχm hCχ ρ c z ∂μD ρ =
      ∫ z, f z * kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ *
        (χ ζ * (sFun ρ q ζ - c))) z ∂μD ρ := by
    refine integral_congr_ae ?_
    filter_upwards [neumannInit_ae_eq z₀ σ hq hQ hχm hCχ c] with z hz
    rw [hz, cauchyT_qLp hq hQ]
  rw [e1, integral_mul_kernelApply_conj
    (g := fun ζ => bukhgeimPhase z₀ σ ζ * (χ ζ * (sFun ρ q ζ - c))) hf
    ((measurable_bukhgeimPhase z₀ σ).mul
      (hχm.mul ((measurable_sFun hq).sub measurable_const))) hF
      (G := 1 * (Cχ * (Cs + ‖c‖))) fun ζ => ?_]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [pFun]; ring
  · rw [norm_mul, norm_bukhgeimPhase, norm_mul]
    gcongr
    · exact hCχ ζ
    · exact (norm_sub_le _ _).trans (by gcongr; exact hCs ζ)

/-- **The initial-correction pairing is a Bukhgeim moment** (real coordinates, `a = 2σ/π`). -/
theorem integral_mul_neumannInit_eq_moment {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ}
    (hF : ∀ z, ‖f z‖ ≤ F) (z₀' : ℝ × ℝ) :
    ∫ z, f z * neumannInit (toC z₀') σ hq hQ hχm hCχ ρ (sFun ρ q (toC z₀')) z ∂μD ρ =
      -bukhgeimMoment (fun z => (disc ρ).indicator (pFun ρ χ f) (toC z) *
        (sFun ρ q (toC z) - sFun ρ q (toC z₀'))) (2 * σ / π) z₀' := by
  rw [integral_mul_neumannInit (toC z₀') σ hq hQ hχm hCχ hf hF]
  congr 1
  unfold bukhgeimMoment
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_comp_toC]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases h : toC z ∈ disc ρ
  · rw [indicator_of_mem h, indicator_of_mem h, bukhgeimPhase_eq_chirp, toC_re, toC_im,
      toC_re, toC_im]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]; ring

/-- **The initial-correction cross term vanishes in `L²(dz₀)`**: with `σ = π a / 2`,
`a ∫ f B_{z₀} → 0` in `L²(dz₀)` as `a → ∞`. -/
theorem tendsto_eLpNorm_integral_mul_neumannInit {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ≥0}
    (hF : ∀ z, ‖f z‖ ≤ F) :
    Tendsto (fun a : ℝ => eLpNorm (fun z₀' : ℝ × ℝ => (a : ℂ) *
      ∫ z, f z * neumannInit (toC z₀') (π * a / 2) hq hQ hχm hCχ ρ (sFun ρ q (toC z₀')) z
        ∂μD ρ) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_bound_pFun (ρ := ρ) hCχ hF
  have hP := fun p => memLp_indicator_toC (measurable_pFun hχm hf) hC ρ p
  have h := tendsto_eLpNorm_crossTerm_cauchyType isCauchyType_cauchyKernel ρ
    (q := fun z => -(1 / 4 : ℂ) * q z) (measurable_const.mul hq) (M := Q) (fun z => by
      rw [norm_mul]; norm_num; linarith [hQ z, norm_nonneg (q z)])
    (memLp_one_iff_integrable.1 (hP 1)) (hP 2)
  refine h.congr fun a => ?_
  symm
  rw [← eLpNorm_neg]
  congr 1; ext z₀'
  rw [Pi.neg_apply, integral_mul_neumannInit_eq_moment (π * a / 2) hq hQ hχm hCχ hf
    (F := F) hF z₀', show 2 * (π * a / 2) / π = a by field_simp, mul_neg, neg_neg]

theorem chirp_neg (a s t : ℝ) : chirp (-a) s t = conj (chirp a s t) := by
  unfold chirp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem bukhgeimMoment_neg (G : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    bukhgeimMoment G (-a) z₀ = conj (bukhgeimMoment (fun z => conj (G z)) a z₀) := by
  unfold bukhgeimMoment
  rw [← integral_conj]
  congr 1; ext z
  rw [chirp_neg, map_mul, Complex.conj_conj]

/-- **The cross term for the opposite phase** `σ = -π a / 2` also vanishes in `L²(dz₀)`. -/
theorem tendsto_eLpNorm_integral_mul_neumannInit_neg {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ≥0}
    (hF : ∀ z, ‖f z‖ ≤ F) :
    Tendsto (fun a : ℝ => eLpNorm (fun z₀' : ℝ × ℝ => (a : ℂ) *
      ∫ z, f z * neumannInit (toC z₀') (-(π * a / 2)) hq hQ hχm hCχ ρ (sFun ρ q (toC z₀')) z
        ∂μD ρ) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_bound_pFun (ρ := ρ) hCχ hF
  obtain ⟨Cs, hCs⟩ := exists_bound_sFun (ρ := ρ) hQ
  set P : ℝ × ℝ → ℂ := fun z => (disc ρ).indicator (pFun ρ χ f) (toC z)
  have hP := fun p => memLp_indicator_toC (measurable_pFun hχm hf) hC ρ p
  have hP' : ∀ p, MemLp (fun z => conj (P z)) p volume := fun p => by
    unfold MemLp; rw [eLpNorm_conj]; exact hP p
  have h := tendsto_eLpNorm_crossTerm (P := fun z => conj (P z))
    (S := fun z => conj (sFun ρ q (toC z))) (M := Cs)
    (memLp_one_iff_integrable.1 (hP' 1)) (hP' 2)
    ((Complex.continuous_conj.measurable.comp
      ((measurable_sFun hq).comp measurable_toC)).aestronglyMeasurable)
    (fun z => by rw [Complex.norm_conj]; exact hCs _)
  refine h.congr fun a => ?_
  rw [← eLpNorm_neg_conj]
  congr 1; ext z₀'
  rw [integral_mul_neumannInit_eq_moment (-(π * a / 2)) hq hQ hχm hCχ hf (F := F) hF z₀',
    show 2 * -(π * a / 2) / π = -a by field_simp, bukhgeimMoment_neg, map_mul,
    Complex.conj_ofReal, mul_neg]
  simp only [P, map_mul, map_sub]

end CrossTerm

/-! ### Uniform bounds on the remainder -/

section Uniform

theorem initSup_mono {ρ b Cχ C'χ Q : ℝ} {c c' : ℂ} (h : ‖c‖ ≤ ‖c'‖) (hρ : 0 ≤ ρ) (hb : 2 < b)
    (hCχ : 0 ≤ Cχ) (hC'χ : 0 ≤ C'χ) : initSup ρ b Cχ C'χ Q c ≤ initSup ρ b Cχ C'χ Q c' := by
  unfold initSup supConst cutDerivConst
  have := holdConst_nonneg hρ hb; have := discVol_nonneg ρ
  gcongr

theorem initL2_mono {ρ Cχ C'χ Q : ℝ} {c c' : ℂ} (h : ‖c‖ ≤ ‖c'‖) (hρ : 0 ≤ ρ)
    (hCχ : 0 ≤ Cχ) (hC'χ : 0 ≤ C'χ) : initL2 ρ Cχ C'χ Q c ≤ initL2 ρ Cχ C'χ Q c' := by
  unfold initL2 sobConst cutDerivConst
  have := discVol_nonneg ρ; have := radialConst_nonneg
  gcongr

/-- **`W - B = S W` is small**: `‖W - B‖ ≤ 2 initSup stepL2 |σ|^{-1/2} |σ|^{-6/11}`. -/
theorem norm_neumannSol_sub_init_le {ρ r : ℝ} (hρ : 0 < ρ) (hrρ : r < ρ) {q : ℂ → ℂ}
    (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q) {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχs : ∀ z, r < ‖z‖ → χ z = 0) {Cχ : ℝ≥0}
    (hCχ : ∀ z, ‖χ z‖ ≤ Cχ) {C'χ : ℝ} (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b)
    {σ : ℝ} (hσ : neumannThreshold ρ b Cχ C'χ Q ≤ |σ|) (z₀ c : ℂ) :
    ‖neumannSol z₀ hq hQ hχ hCχ c σ ρ - neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c‖ ≤
      2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q *
        (|σ| ^ (-(1 / 2 : ℝ)) * |σ| ^ (-(6 / 11 : ℝ))) := by
  have h1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  have hsmall := small_of_threshold hσ
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hI := initSup_nonneg c hρ.le hb Cχ.2 hC'χ0 Q.2
  have hs0 : 0 ≤ |σ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg σ) _
  have hK0 : 0 ≤ 2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg zero_le_two hI) hs0
  have e := neumannSol_eq z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall
  rw [e, add_sub_cancel_left]
  have h2 := norm_neumannOp_le z₀ hq hQ hCχ hρ hrρ hχ hχs hC'χ h1 _ hK0
    (ae_norm_neumannSol_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall)
  rw [norm_zero, add_zero, cutDerivConst_zero,
    show (Cχ : ℝ) * (cauchySup ρ * ((Q : ℝ) / 4 * (2 * initSup ρ b Cχ C'χ Q c *
      |σ| ^ (-(1 / 2 : ℝ))))) = (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
        (Cχ * cauchySup ρ * ((Q : ℝ) / 4)) by ring,
    show (Q : ℝ) / 4 * (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
      cutDerivConst ρ 2 Cχ C'χ 1 0 = (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
        ((Q : ℝ) / 4 * cutDerivConst ρ 2 Cχ C'χ 1 0) by ring, sobConst_mul] at h2
  unfold stepL2
  refine h2.trans (le_of_eq ?_)
  ring

/-- Cauchy–Schwarz against a bounded function on `D_ρ`. -/
theorem norm_integral_mul_lp_le {ρ : ℝ} {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ}
    (hF : ∀ z, ‖f z‖ ≤ F) (U : Lp ℂ 2 (μD ρ)) :
    ‖∫ z, f z * U z ∂μD ρ‖ ≤ (eLpNorm f 2 (μD ρ)).toReal * ‖U‖ := by
  have hfm : MemLp f 2 (μD ρ) :=
    MemLp.of_bound hf.aestronglyMeasurable F (Eventually.of_forall hF)
  refine (BukhgeimCauchyData2D.norm_integral_mul_le_of_memLp hfm (Lp.memLp U)).trans
    (le_of_eq ?_)
  rw [Lp.norm_def]

/-- The mixed term: `|∫ U f conj V| ≤ F ‖U‖ ‖V‖` for `|f| ≤ F`. -/
theorem norm_integral_mul_mul_conj_le {ρ : ℝ} {f : ℂ → ℂ} (hf : Measurable f) {F : ℝ≥0}
    (hF : ∀ z, ‖f z‖ ≤ F) (U V : Lp ℂ 2 (μD ρ)) :
    ‖∫ z, U z * f z * conj (V z) ∂μD ρ‖ ≤ F * ‖U‖ * ‖V‖ := by
  have hfU : MemLp (fun z => U z * f z) 2 (μD ρ) :=
    BukhgeimCauchyData2D.memLp_mul_of_bound (Lp.memLp U) hf.aestronglyMeasurable hF
  have hV : MemLp (fun z => conj (V z)) 2 (μD ρ) := by
    unfold MemLp; rw [eLpNorm_conj]; exact Lp.memLp V
  refine (BukhgeimCauchyData2D.norm_integral_mul_le_of_memLp hfU hV).trans ?_
  have e1 : eLpNorm (fun z => conj (V z)) 2 (μD ρ) = eLpNorm V 2 (μD ρ) := eLpNorm_conj _ _ _
  have e2 : eLpNorm (fun z => U z * f z) 2 (μD ρ) ≤ F • eLpNorm U 2 (μD ρ) :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hfU.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [eNorm_mul, mul_comm]; gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hF z)) 2
  have hne : F • eLpNorm U 2 (μD ρ) ≠ ⊤ := by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top U)
  have e3 := ENNReal.toReal_mono hne e2
  rw [ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul] at e3
  rw [e1, Lp.norm_def V, Lp.norm_def U]
  exact mul_le_mul_of_nonneg_right e3 ENNReal.toReal_nonneg

end Uniform

/-! ### The CGO pair -/

section Pair

theorem cgoExp_mul_neg (z₀ : ℂ) (σ : ℝ) (w : ℂ) : cgoExp z₀ σ w * cgoExp z₀ (-σ) w = 1 := by
  unfold cgoExp
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem cgoExp_mul_conj_neg (z₀ : ℂ) (σ : ℝ) (w : ℂ) :
    cgoExp z₀ σ w * conj (cgoExp z₀ (-σ) w) = bukhgeimPhase z₀ σ w := by
  unfold cgoExp bukhgeimPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [sq] <;> ring

theorem bukhgeimPhase_mul_conj (z₀ : ℂ) (σ : ℝ) (w : ℂ) :
    bukhgeimPhase z₀ σ w * conj (bukhgeimPhase z₀ σ w) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_bukhgeimPhase]; simp

/-- **The product of the two CGOs.** With `E = e^{σ(w-z₀)²}`, `E' = e^{-σ(w-z₀)²}` and
`e = e^{2iσψ}`, `(E + Ē W₁) · conj(E' + Ē' W') = e + W₁ + conj W' + ē W₁ conj W'`. -/
theorem cgo_pair_mul (z₀ : ℂ) (σ : ℝ) (w W₁ W' : ℂ) :
    (cgoExp z₀ σ w + conj (cgoExp z₀ σ w) * W₁) *
        conj (cgoExp z₀ (-σ) w + conj (cgoExp z₀ (-σ) w) * W') =
      bukhgeimPhase z₀ σ w + W₁ + conj W' + conj (bukhgeimPhase z₀ σ w) * W₁ * conj W' := by
  have h1 := cgoExp_mul_neg z₀ σ w
  have h2 := cgoExp_mul_conj_neg z₀ σ w
  have h3 : conj (cgoExp z₀ σ w) * conj (cgoExp z₀ (-σ) w) = 1 := by
    rw [← map_mul, h1, map_one]
  have h4 : conj (cgoExp z₀ σ w) * cgoExp z₀ (-σ) w = conj (bukhgeimPhase z₀ σ w) := by
    rw [← h2, map_mul, Complex.conj_conj]
  rw [map_add, map_mul, Complex.conj_conj]
  linear_combination (conj W') * h1 + W₁ * h3 + W₁ * conj W' * h4 + h2

/-- The same product in the form of the averaged interface: `e (1 + ē R)`,
`R = W₁ + conj W' + ē W₁ conj W'`. -/
theorem cgo_pair_mul' (z₀ : ℂ) (σ : ℝ) (w W₁ W' : ℂ) :
    (cgoExp z₀ σ w + conj (cgoExp z₀ σ w) * W₁) *
        conj (cgoExp z₀ (-σ) w + conj (cgoExp z₀ (-σ) w) * W') =
      bukhgeimPhase z₀ σ w * (1 + conj (bukhgeimPhase z₀ σ w) *
        (W₁ + conj W' + conj (bukhgeimPhase z₀ σ w) * W₁ * conj W')) := by
  rw [cgo_pair_mul]
  have h := bukhgeimPhase_mul_conj z₀ σ w
  linear_combination (-(W₁ + conj W') - conj (bukhgeimPhase z₀ σ w) * W₁ * conj W') * h

/-- **Conjugate weak solutions**: if `(Δ + V) u = 0` weakly then `(Δ + V̄) ū = 0` weakly. -/
theorem isWeakSol_conj {ρ : ℝ} {V u : ℂ → ℂ} (hu : BukhgeimUniqueness2D.IsWeakSol ρ V u) :
    BukhgeimUniqueness2D.IsWeakSol ρ (fun z => conj (V z)) (fun z => conj (u z)) := by
  refine ⟨by unfold MemLp; rw [eLpNorm_conj]; exact hu.1, fun φ hφ hc hs => ?_⟩
  set l : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hψ : ContDiff ℝ 2 (l ∘ φ) := l.contDiff.comp hφ
  have hsupp : tsupport (l ∘ φ) = tsupport φ := by
    unfold tsupport; congr 1; ext z; simp [l, Function.mem_support]
  have h0 := hu.2 (l ∘ φ) hψ (by unfold HasCompactSupport; rw [hsupp]; exact hc)
    (hsupp ▸ hs)
  have hΔ : ∀ z, Δ (l ∘ φ) z = conj (Δ φ z) := fun z =>
    (hφ.contDiffAt).laplacian_CLM_comp_left
  have e : ∫ z, conj (u z) * (Δ φ z + conj (V z) * φ z) ∂μD ρ =
      conj (∫ z, u z * (Δ (l ∘ φ) z + V z * (l ∘ φ) z) ∂μD ρ) := by
    rw [← integral_conj]
    congr 1; ext z
    rw [hΔ]
    simp [l, map_mul, map_add]
  rw [e, h0, map_zero]

end Pair

/-! ### The cut-off and the CGO weak solutions on `D_ρ` -/

section Cut
variable (ρ : ℝ) (hρ : 0 < ρ)

/-- The cut-off `χ`, `1` on `closedBall 0 ρ`, `0` outside `closedBall 0 (ρ + 1)`. -/
def cutχ (z : ℂ) : ℂ := ((BukhgeimCauchyData2D.cutoff ρ hρ z : ℝ) : ℂ)

theorem contDiff_cutχ : ContDiff ℝ (⊤ : ℕ∞) (cutχ ρ hρ) :=
  Complex.ofRealCLM.contDiff.comp (BukhgeimCauchyData2D.cutoff ρ hρ).contDiff

theorem cutχ_eq_one {z : ℂ} (hz : ‖z‖ ≤ ρ) : cutχ ρ hρ z = 1 := by
  rw [cutχ, (BukhgeimCauchyData2D.cutoff ρ hρ).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz)]
  simp

theorem cutχ_eq_zero {z : ℂ} (hz : ρ + 1 < ‖z‖) : cutχ ρ hρ z = 0 := by
  rw [cutχ, (BukhgeimCauchyData2D.cutoff ρ hρ).zero_of_le_dist (by
    change ρ + 1 ≤ dist z 0; rw [dist_zero_right]; exact hz.le)]
  simp

theorem norm_cutχ_le (z : ℂ) : ‖cutχ ρ hρ z‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  rw [cutχ, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one,
    abs_of_nonneg (BukhgeimCauchyData2D.cutoff ρ hρ).nonneg]
  exact (BukhgeimCauchyData2D.cutoff ρ hρ).le_one

theorem exists_bound_dz_cutχ : ∃ C : ℝ, ∀ z, ‖dz (cutχ ρ hρ) z‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_eq_zero (r := ρ + 1)
    (contDiff_dz ((contDiff_cutχ ρ hρ).of_le (by norm_num))).continuous
    (fun z hz => dz_eq_zero_of_lt (fun w hw => cutχ_eq_zero ρ hρ hw) hz)
  exact ⟨C, hC⟩

variable {ρ hρ}

/-- **The bounded-contrast CGO is a weak solution on `D_ρ`.** Built on `D_{ρ+2}` with the
cut-off `χ = 1` on `closedBall 0 ρ`, for every `|σ| ≥ neumannThreshold`, centre `z₀` and
constant `c`. -/
theorem isWeakSol_cgo {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
    {C'χ : ℝ} (hC'χ : ∀ z, ‖dz (cutχ ρ hρ) z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) {σ : ℝ}
    (hσ : neumannThreshold (ρ + 2) b 1 C'χ Q ≤ |σ|) (z₀ c : ℂ) :
    BukhgeimUniqueness2D.IsWeakSol ρ q (fun w => cgoExp z₀ σ w + conj (cgoExp z₀ σ w) *
      neumannSol z₀ hq hQ (contDiff_cutχ ρ hρ) (norm_cutχ_le ρ hρ) c σ (ρ + 2) w) := by
  set W := neumannSol z₀ hq hQ (contDiff_cutχ ρ hρ) (norm_cutχ_le ρ hρ) c σ (ρ + 2)
  have hcont : Continuous (cgoExp z₀ σ) := (differentiable_cgoExp z₀ σ).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    hcont.continuousOn
  have hCae : ∀ᵐ z ∂μD ρ, ‖cgoExp z₀ σ z‖ ≤ C :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz =>
      hC z (Metric.ball_subset_closedBall hz)
  have hW : MemLp (W : ℂ → ℂ) 2 (μD ρ) := (Lp.memLp W).mono_measure
    (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  refine ⟨?_, fun φ hφ hc hs => ?_⟩
  · refine (MemLp.of_bound hcont.aestronglyMeasurable C hCae).add ?_
    refine (hW.const_mul (C : ℂ)).of_le
      ((Complex.continuous_conj.comp hcont).aestronglyMeasurable.mul
      hW.aestronglyMeasurable) ?_
    filter_upwards [hCae] with z hz
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self C)) (norm_nonneg _)
  · have hχ1 : ∀ z ∈ tsupport φ, cutχ ρ hρ z = 1 := fun z hz =>
      cutχ_eq_one ρ hρ (by have := hs hz; simp only [disc, Metric.mem_ball, dist_zero_right] at this
                           exact this.le)
    have h := (neumannSol_cgo (by linarith : (0 : ℝ) < ρ + 2) (by linarith : ρ + 1 < ρ + 2) hq hQ
      (contDiff_cutχ ρ hρ) (fun z hz => cutχ_eq_zero ρ hρ hz) (norm_cutχ_le ρ hρ) hC'χ hb hσ
      z₀ c).2.2 φ hφ hc (hs.trans (Metric.ball_subset_ball (by linarith))) hχ1
    rw [BukhgeimCauchyData2D.integral_μD_eq_of_vanish (by linarith : ρ ≤ ρ + 2) fun z hz => ?_] at h
    · exact h
    · have hz' : z ∉ tsupport φ := fun h => hz (hs h)
      simp [image_eq_zero_of_notMem_tsupport hz',
        BukhgeimCauchyData2D.laplacian_eq_zero_of_notMem_tsupport hz']

end Cut

/-! ### Splitting the remainder pairing -/

section Split
variable {ρ : ℝ} {f e : ℂ → ℂ} (hf : Measurable f) {F : ℝ≥0} (hF : ∀ z, ‖f z‖ ≤ F)
  (he : Measurable e) (he1 : ∀ z, ‖e z‖ = 1)

theorem integrable_conj' {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (h : Integrable g μ) : Integrable (fun z => conj (g z)) μ :=
  h.mono (Complex.continuous_conj.comp_aestronglyMeasurable h.1)
    (Eventually.of_forall fun z => by rw [Complex.norm_conj])

include hf hF

theorem integrable_mul_lp (U : Lp ℂ 2 (μD ρ)) : Integrable (fun z => f z * U z) (μD ρ) :=
  (integrable_lp_mul U hf.aestronglyMeasurable hF).congr
    (Eventually.of_forall fun _ => mul_comm _ _)

theorem integrable_mul_conj_lp (U : Lp ℂ 2 (μD ρ)) :
    Integrable (fun z => f z * conj (U z)) (μD ρ) := by
  have h := integrable_mul_lp (Complex.continuous_conj.measurable.comp hf)
    (F := F) (fun z => by simpa using hF z) U
  refine (integrable_conj' h).congr (Eventually.of_forall fun z => ?_)
  simp

include he he1 in
theorem integrable_mixed (U V : Lp ℂ 2 (μD ρ)) :
    Integrable (fun z => f z * (conj (e z) * U z * conj (V z))) (μD ρ) := by
  have hfU : MemLp (fun z => U z * (f z * conj (e z))) 2 (μD ρ) :=
    BukhgeimCauchyData2D.memLp_mul_of_bound (Lp.memLp U)
      (hf.mul (Complex.continuous_conj.measurable.comp he)).aestronglyMeasurable
      (C := F) fun z => by rw [norm_mul, Complex.norm_conj, he1, mul_one]; exact hF z
  have hV : MemLp (fun z => conj (V z)) 2 (μD ρ) := by
    unfold MemLp; rw [eLpNorm_conj]; exact Lp.memLp V
  refine (hfU.integrable_mul hV).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply]; ring

include he he1 in
/-- The remainder pairing is integrable. -/
theorem integrable_pairing (W₁ W₂ : Lp ℂ 2 (μD ρ)) :
    Integrable (fun z => f z * (W₁ z + conj (W₂ z) + conj (e z) * W₁ z * conj (W₂ z)))
      (μD ρ) := by
  refine (((integrable_mul_lp hf hF W₁).add (integrable_mul_conj_lp hf hF W₂)).add
    (integrable_mixed hf hF he he1 W₁ W₂)).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]; ring

include he he1 in
/-- **The remainder pairing splits** into the two initial-correction cross terms and an error
bounded by the `L²` sizes of `W - B` and of `W₁`, `W₂`. -/
theorem norm_pairing_sub_le (W₁ B₁ W₂ B₂ : Lp ℂ 2 (μD ρ)) :
    ‖∫ z, f z * (W₁ z + conj (W₂ z) + conj (e z) * W₁ z * conj (W₂ z)) ∂μD ρ -
        (∫ z, f z * B₁ z ∂μD ρ + conj (∫ z, conj (f z) * B₂ z ∂μD ρ))‖ ≤
      (eLpNorm f 2 (μD ρ)).toReal * ‖W₁ - B₁‖ + (eLpNorm f 2 (μD ρ)).toReal * ‖W₂ - B₂‖ +
        F * ‖W₁‖ * ‖W₂‖ := by
  have hfc : Measurable fun z => conj (f z) := Complex.continuous_conj.measurable.comp hf
  have hFc : ∀ z, ‖conj (f z)‖ ≤ F := fun z => by rw [Complex.norm_conj]; exact hF z
  have i1 := integrable_mul_lp hf hF W₁
  have i2 := integrable_mul_conj_lp hf hF W₂
  have i3 := integrable_mixed hf hF he he1 W₁ W₂
  have j1 := integrable_mul_lp hf hF B₁
  have j2 := integrable_mul_lp hfc hFc B₂
  have k2 := integrable_mul_lp hfc hFc W₂
  -- the three pieces
  have hsplit : ∫ z, f z * (W₁ z + conj (W₂ z) + conj (e z) * W₁ z * conj (W₂ z)) ∂μD ρ =
      ∫ z, f z * W₁ z ∂μD ρ + conj (∫ z, conj (f z) * W₂ z ∂μD ρ) +
        ∫ z, f z * (conj (e z) * W₁ z * conj (W₂ z)) ∂μD ρ := by
    rw [← integral_conj, ← integral_add i1 (integrable_conj' k2),
      ← integral_add (f := fun a => f a * W₁ a + conj (conj (f a) * W₂ a))
        (i1.add (integrable_conj' k2)) i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [map_mul, Complex.conj_conj]; ring
  have hsub1 : ∫ z, f z * W₁ z ∂μD ρ - ∫ z, f z * B₁ z ∂μD ρ =
      ∫ z, f z * (W₁ - B₁ : Lp ℂ 2 (μD ρ)) z ∂μD ρ := by
    rw [← integral_sub i1 j1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub W₁ B₁] with z hz
    rw [hz, Pi.sub_apply, mul_sub]
  have hsub2 : ∫ z, conj (f z) * W₂ z ∂μD ρ - ∫ z, conj (f z) * B₂ z ∂μD ρ =
      ∫ z, conj (f z) * (W₂ - B₂ : Lp ℂ 2 (μD ρ)) z ∂μD ρ := by
    rw [← integral_sub k2 j2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub W₂ B₂] with z hz
    rw [hz, Pi.sub_apply, mul_sub]
  have e3 : ∫ z, f z * (conj (e z) * W₁ z * conj (W₂ z)) ∂μD ρ =
      ∫ z, W₁ z * (f z * conj (e z)) * conj (W₂ z) ∂μD ρ :=
    integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hKc : eLpNorm (fun z => conj (f z)) 2 (μD ρ) = eLpNorm f 2 (μD ρ) := eLpNorm_conj _ _ _
  have b1 := norm_integral_mul_lp_le hf hF (W₁ - B₁)
  have b2 := norm_integral_mul_lp_le hfc hFc (W₂ - B₂)
  rw [hKc] at b2
  have b3 := norm_integral_mul_mul_conj_le (f := fun z => f z * conj (e z))
    (hf.mul (Complex.continuous_conj.measurable.comp he))
    (F := F) (fun z => by rw [norm_mul, Complex.norm_conj, he1, mul_one]; exact hF z) W₁ W₂
  rw [hsplit, e3]
  calc ‖∫ z, f z * W₁ z ∂μD ρ + conj (∫ z, conj (f z) * W₂ z ∂μD ρ) +
        ∫ z, W₁ z * (f z * conj (e z)) * conj (W₂ z) ∂μD ρ -
        (∫ z, f z * B₁ z ∂μD ρ + conj (∫ z, conj (f z) * B₂ z ∂μD ρ))‖
      = ‖(∫ z, f z * W₁ z ∂μD ρ - ∫ z, f z * B₁ z ∂μD ρ) +
          conj (∫ z, conj (f z) * W₂ z ∂μD ρ - ∫ z, conj (f z) * B₂ z ∂μD ρ) +
          ∫ z, W₁ z * (f z * conj (e z)) * conj (W₂ z) ∂μD ρ‖ := by
        rw [map_sub]; ring_nf
    _ ≤ _ := by
        rw [hsub1, hsub2]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add b1 ?_)) b3)
        rw [Complex.norm_conj]; exact b2

end Split

/-! ### Small analytic helpers for the assembly -/

section Helpers

theorem aestronglyMeasurable_of_eLpNorm_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → ℂ} {p : ℝ≥0∞} (h : eLpNorm Y p μ ≠ ∞) : AEStronglyMeasurable Y μ := by
  by_contra hY
  exact h (eLpNorm_of_not_aestronglyMeasurable hY)

theorem setIntegral_sq_le_eLpNorm {Y : ℝ × ℝ → ℂ} (h : eLpNorm Y 2 volume ≠ ∞)
    (S : Set (ℝ × ℝ)) : ∫ z in S, ‖Y z‖ ^ 2 ≤ (eLpNorm Y 2 volume).toReal ^ 2 := by
  have hY : MemLp Y 2 volume := lt_top_iff_ne_top.2 h
  have hI : Integrable (fun z => ‖Y z‖ ^ (2 : ℝ)) volume :=
    hY.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have e := hY.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have hI0 : 0 ≤ ∫ z, ‖Y z‖ ^ (2 : ℝ) := integral_nonneg fun z => by positivity
  rw [e, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hI0]
  norm_num
  simp_rw [← Real.rpow_natCast] at *
  norm_num at hI ⊢
  exact setIntegral_le_integral hI (Eventually.of_forall fun z => by positivity)

theorem integral_le_of_forall_le_of_integrable {S : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : ∀ z, 0 ≤ u z) (hv : IntegrableOn v S) (huv : ∀ z, u z ≤ v z) :
    ∫ z in S, u z ≤ ∫ z in S, v z := by
  by_cases h : IntegrableOn u S
  · exact setIntegral_mono h hv huv
  · rw [integral_undef h]
    exact integral_nonneg fun z => (hu z).trans (huv z)

theorem chirp_eq_phase (a : ℝ) (z z₀ : ℝ × ℝ) :
    chirp a (z.1 - z₀.1) (z.2 - z₀.2) = bukhgeimPhase (toC z₀) (π * a / 2) (toC z) := by
  rw [bukhgeimPhase_eq_chirp, toC_re, toC_im, toC_re, toC_im,
    show 2 * (π * a / 2) / π = a by field_simp]

theorem integrable_comp_toC {H : ℂ → ℂ} (hH : Integrable H) :
    Integrable fun z : ℝ × ℝ => H (toC z) := by
  simp_rw [toC_eq]
  exact ((Complex.volume_preserving_equiv_real_prod.symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hH

theorem ae_eq_of_comp_toC {f : ℂ → ℂ} (h : (fun z : ℝ × ℝ => f (toC z)) =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  have hp := Complex.volume_preserving_equiv_real_prod
  have h2 := hp.quasiMeasurePreserving.ae_eq_comp h
  refine h2.mono fun w hw => ?_
  simp only [Function.comp_apply, Pi.zero_apply] at hw ⊢
  rw [← hw, toC_eq, MeasurableEquiv.symm_apply_apply]

/-- `a · (π a / 2)^{-s} → 0` for `s > 1`. -/
theorem tendsto_mul_rpow_neg {s : ℝ} (hs : 1 < s) :
    Tendsto (fun a : ℝ => a * (π * a / 2) ^ (-s)) atTop (𝓝 0) := by
  have hσ : Tendsto (fun a : ℝ => π * a / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop pi_pos).atTop_div_const two_pos
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp hσ
  have h2 := h.const_mul (2 / π)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hp : 0 < π * a / 2 := by positivity
  simp only [Function.comp_apply]
  rw [show -(s - 1) = 1 + -s by ring, Real.rpow_add hp, Real.rpow_one]
  field_simp

/-- **The `L²`-on-balls step.** If a function is within `δ` of `X₁ + conj X₂` at every centre
and `a X₁, a X₂ ∈ L²`, its `L²` norm squared on a ball is at most
`(√2 (‖a X₁‖ + ‖a X₂‖) / a + √(2 |B_R|) δ)²`. -/
theorem setIntegral_sq_le_of_split {R : ℝ} {Rem X₁ X₂ : ℝ × ℝ → ℂ} {a δ : ℝ} (hapos : 0 < a)
    (hδ0 : 0 ≤ δ) (h1 : eLpNorm (fun z₀ => (a : ℂ) * X₁ z₀) 2 volume < ⊤)
    (h2 : eLpNorm (fun z₀ => (a : ℂ) * X₂ z₀) 2 volume < ⊤)
    (hdiff : ∀ z₀, ‖Rem z₀ - (X₁ z₀ + conj (X₂ z₀))‖ ≤ δ) :
    ∫ z₀ in Metric.closedBall (0 : ℝ × ℝ) R, ‖Rem z₀‖ ^ 2 ≤
      (√2 * ((eLpNorm (fun z₀ => (a : ℂ) * X₁ z₀) 2 volume).toReal +
          (eLpNorm (fun z₀ => (a : ℂ) * X₂ z₀) 2 volume).toReal) / a +
        √(2 * volume.real (Metric.closedBall (0 : ℝ × ℝ) R)) * δ) ^ 2 := by
  set V := volume.real (Metric.closedBall (0 : ℝ × ℝ) R) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  set e₁ := (eLpNorm (fun z₀ => (a : ℂ) * X₁ z₀) 2 volume).toReal
  set e₂ := (eLpNorm (fun z₀ => (a : ℂ) * X₂ z₀) 2 volume).toReal
  set Y : ℝ × ℝ → ℂ := fun z₀ => (a : ℂ) * X₁ z₀ + conj ((a : ℂ) * X₂ z₀) with hYdef
  have hYle : eLpNorm Y 2 volume ≤ eLpNorm (fun z₀ => (a : ℂ) * X₁ z₀) 2 volume +
      eLpNorm (fun z₀ => (a : ℂ) * X₂ z₀) 2 volume := by
    refine (eLpNorm_add_le (f := fun z₀ => (a : ℂ) * X₁ z₀)
      (g := fun z₀ => conj ((a : ℂ) * X₂ z₀)) one_le_two).trans (le_of_eq ?_)
    rw [eLpNorm_conj (fun z₀ => (a : ℂ) * X₂ z₀)]
  have hYfin : eLpNorm Y 2 volume ≠ ⊤ :=
    (hYle.trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)).ne
  have hYr : (eLpNorm Y 2 volume).toReal ≤ e₁ + e₂ := by
    rw [← ENNReal.toReal_add h1.ne h2.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.ne, h2.ne⟩) hYle
  have hYm : MemLp Y 2 volume := lt_top_iff_ne_top.2 hYfin
  have hI : Integrable (fun z₀ => ‖Y z₀‖ ^ 2) volume := by
    have h := hYm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hpt : ∀ z₀, ‖Rem z₀‖ ^ 2 ≤ 2 / a ^ 2 * ‖Y z₀‖ ^ 2 + 2 * δ ^ 2 := by
    intro z₀
    have hYz : Y z₀ = (a : ℂ) * (X₁ z₀ + conj (X₂ z₀)) := by
      simp only [hYdef, map_mul, Complex.conj_ofReal]; ring
    have hnY : ‖X₁ z₀ + conj (X₂ z₀)‖ = ‖Y z₀‖ / a := by
      rw [hYz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hapos]
      field_simp
    have hR : ‖Rem z₀‖ ≤ ‖Y z₀‖ / a + δ := by
      calc ‖Rem z₀‖ = ‖(Rem z₀ - (X₁ z₀ + conj (X₂ z₀))) + (X₁ z₀ + conj (X₂ z₀))‖ := by
            rw [sub_add_cancel]
        _ ≤ δ + ‖Y z₀‖ / a := by
            rw [← hnY]; exact (norm_add_le _ _).trans (add_le_add (hdiff z₀) le_rfl)
        _ = _ := add_comm _ _
    have hx : 2 / a ^ 2 * ‖Y z₀‖ ^ 2 = 2 * (‖Y z₀‖ / a) ^ 2 := by field_simp
    rw [hx]
    have hy : 0 ≤ ‖Y z₀‖ / a := by positivity
    nlinarith [sq_nonneg (‖Y z₀‖ / a - δ), norm_nonneg (Rem z₀)]
  have hintS : IntegrableOn (fun z₀ => 2 / a ^ 2 * ‖Y z₀‖ ^ 2 + 2 * δ ^ 2)
      (Metric.closedBall (0 : ℝ × ℝ) R) volume :=
    ((hI.const_mul _).integrableOn).add (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_le_of_forall_le_of_integrable (fun z₀ => by positivity) hintS hpt).trans ?_
  rw [integral_add (hI.const_mul _).integrableOn
    (integrableOn_const measure_closedBall_lt_top.ne), integral_const_mul, setIntegral_const,
    smul_eq_mul]
  have hYS := (setIntegral_sq_le_eLpNorm hYfin (Metric.closedBall (0 : ℝ × ℝ) R)).trans
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hYr 2)
  have he0 : 0 ≤ e₁ + e₂ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hu : (√2 * (e₁ + e₂) / a) ^ 2 = 2 / a ^ 2 * (e₁ + e₂) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hv : (√(2 * V) * δ) ^ 2 = V * (2 * δ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have huv : 0 ≤ √2 * (e₁ + e₂) / a * (√(2 * V) * δ) := by positivity
  have hmono : 2 / a ^ 2 * ∫ z₀ in Metric.closedBall (0 : ℝ × ℝ) R, ‖Y z₀‖ ^ 2 ≤
      2 / a ^ 2 * (e₁ + e₂) ^ 2 := mul_le_mul_of_nonneg_left hYS (by positivity)
  rw [← hVdef]
  nlinarith [hu, hv, huv, hmono]

end Helpers

/-! ### Uniqueness for bounded contrasts -/

section Main

theorem stepL2_nonneg {ρ Cχ C'χ Q : ℝ} (hρ : 0 ≤ ρ) (hCχ : 0 ≤ Cχ) (hC'χ : 0 ≤ C'χ)
    (hQ : 0 ≤ Q) : 0 ≤ stepL2 ρ Cχ C'χ Q := by
  have := cauchySup_nonneg ρ
  exact sobConst_nonneg hρ (by positivity) (mul_nonneg (by positivity)
    (cutDerivConst_nonneg 0 one_le_two hCχ hC'χ zero_le_one))

/-- **Uniqueness for bounded potentials in 2D, orthogonality form** (DT link 5, rung R6b): if
`q₁, q₂` are bounded and measurable, agree outside `D_ρ`, and `∫_{D_ρ} (q₁ - q₂) u₁ u₂ = 0` for
every pair of `L²` weak solutions of `(Δ + qⱼ) uⱼ = 0` on `D_ρ`, then `q₁ = q₂` almost
everywhere. (The proof of rung R5 with the weak Alessandrini identity factored out.) -/
theorem ae_eq_of_orthogonal_of_bounded {ρ : ℝ} (hρ : 0 < ρ) {q₁ q₂ : ℂ → ℂ}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) {Q : ℝ≥0} (hQ₁ : ∀ z, ‖q₁ z‖ ≤ Q)
    (hQ₂ : ∀ z, ‖q₂ z‖ ≤ Q) (hs : ∀ z ∉ disc ρ, q₁ z = q₂ z)
    (horth : ∀ u₁ u₂ : ℂ → ℂ, BukhgeimUniqueness2D.IsWeakSol ρ q₁ u₁ →
      BukhgeimUniqueness2D.IsWeakSol ρ q₂ u₂ → ∫ z, (q₁ z - q₂ z) * u₁ z * u₂ z ∂μD ρ = 0) :
    q₁ =ᵐ[volume] q₂ := by
  obtain ⟨C'χ, hC'χ⟩ := exists_bound_dz_cutχ ρ hρ
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hχ := contDiff_cutχ ρ hρ
  have hχb := norm_cutχ_le ρ hρ
  have hχm : Measurable (cutχ ρ hρ) := hχ.continuous.measurable
  have hρ2 : (0 : ℝ) ≤ ρ + 2 := by linarith
  set q₂c : ℂ → ℂ := fun z => conj (q₂ z) with hq₂cdef
  have hq₂c : Measurable q₂c := Complex.continuous_conj.measurable.comp hq₂
  have hQ₂c : ∀ z, ‖q₂c z‖ ≤ Q := fun z => by rw [Complex.norm_conj]; exact hQ₂ z
  set T := neumannThreshold (ρ + 2) 3 1 C'χ Q with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hσlim : Tendsto (fun a : ℝ => π * a / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop pi_pos).atTop_div_const two_pos
  have hev : ∀ᶠ a in atTop, T ≤ π * a / 2 := hσlim.eventually_ge_atTop T
  set f : ℂ → ℂ := fun w => q₁ w - q₂ w with hfdef
  have hf : Measurable f := hq₁.sub hq₂
  have hF : ∀ z, ‖f z‖ ≤ ((2 * Q : ℝ≥0) : ℝ) := fun z => by
    rw [NNReal.coe_mul, NNReal.coe_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hQ₁ z) (hQ₂ z))
  have hfs : ∀ w ∉ disc ρ, f w = 0 := fun w hw => sub_eq_zero.2 (hs w hw)
  have hfc : Measurable fun z => conj (f z) := Complex.continuous_conj.measurable.comp hf
  have hFc : ∀ z, ‖conj (f z)‖ ≤ ((2 * Q : ℝ≥0) : ℝ) := fun z => by
    rw [Complex.norm_conj]; exact hF z
  set g : ℝ × ℝ → ℂ := fun z => f (toC z) with hgdef
  have hg : Integrable g := by
    have h := memLp_indicator_toC hf hF ρ 1
    rw [memLp_one_iff_integrable] at h
    refine h.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : toC z ∈ disc ρ
    · simp [g, indicator_of_mem hz]
    · simp [g, indicator_of_notMem hz, hfs _ hz]
  -- the remainders, the initial corrections and the phase
  set W₁ : ℝ → ℝ × ℝ → Lp ℂ 2 (μD (ρ + 2)) := fun a z₀ => neumannSol (toC z₀) hq₁ hQ₁ hχ hχb
    (sFun (ρ + 2) q₁ (toC z₀)) (π * a / 2) (ρ + 2) with hW₁def
  set W₂ : ℝ → ℝ × ℝ → Lp ℂ 2 (μD (ρ + 2)) := fun a z₀ => neumannSol (toC z₀) hq₂c hQ₂c hχ hχb
    (sFun (ρ + 2) q₂c (toC z₀)) (-(π * a / 2)) (ρ + 2) with hW₂def
  set E : ℝ → ℝ × ℝ → ℂ → ℂ := fun a z₀ => bukhgeimPhase (toC z₀) (π * a / 2) with hEdef
  set Rf : ℝ → ℝ × ℝ → ℂ → ℂ := fun a z₀ w => W₁ a z₀ w + conj (W₂ a z₀ w) +
    conj (E a z₀ w) * W₁ a z₀ w * conj (W₂ a z₀ w) with hRfdef
  have hvanish : ∀ a z₀, ∀ w ∉ disc (ρ + 2), f w * Rf a z₀ w = 0 := fun a z₀ w hw => by
    rw [hfs w fun h => hw (Metric.ball_subset_ball (by linarith) h), zero_mul]
  have key : ∀ a z₀ z, g z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) *
      (conj (E a z₀ (toC z)) * Rf a z₀ (toC z)) = f (toC z) * Rf a z₀ (toC z) := by
    intro a z₀ z
    rw [chirp_eq_phase]
    have h := bukhgeimPhase_mul_conj (toC z₀) (π * a / 2) (toC z)
    simp only [g, E] at h ⊢
    linear_combination (f (toC z) * Rf a z₀ (toC z)) * h
  have hRem : ∀ a z₀, ∫ z, g z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) *
      (conj (E a z₀ (toC z)) * Rf a z₀ (toC z)) = ∫ w, f w * Rf a z₀ w ∂μD (ρ + 2) := by
    intro a z₀
    simp_rw [key]
    rw [integral_comp_toC (fun w => f w * Rf a z₀ w),
      integral_disc_eq_integral (hvanish a z₀)]
  have hintC : ∀ a z₀, Integrable (fun w => f w * Rf a z₀ w) := by
    intro a z₀
    have h := integrable_pairing hf hF (measurable_bukhgeimPhase (toC z₀) (π * a / 2))
      (norm_bukhgeimPhase (toC z₀) (π * a / 2)) (W₁ a z₀) (W₂ a z₀)
    refine (integrableOn_iff_integrable_of_support_subset (s := disc (ρ + 2)) ?_).1 h
    intro w hw
    by_contra h'
    exact hw (hvanish a z₀ w h')
  refine (ae_eq_of_comp_toC (f := f) ?_).mono fun w hw => sub_eq_zero.1 hw
  refine BukhgeimCentreAverage2D.ae_eq_zero_of_remainder_sq_isLittleO (q := g) hg
    (ρ := fun a z₀ z => conj (E a z₀ (toC z)) * Rf a z₀ (toC z)) ?_ ?_ ?_
  · -- integrability
    refine Eventually.of_forall fun a z₀ => ?_
    refine (integrable_comp_toC (hintC a z₀)).congr (Eventually.of_forall fun z => ?_)
    exact (key a z₀ z).symm
  · -- orthogonality, from the weak Alessandrini identity
    filter_upwards [hev] with a ha z₀
    have hσ1 : T ≤ |π * a / 2| := ha.trans (le_abs_self _)
    have hσ2 : T ≤ |-(π * a / 2)| := by rw [abs_neg]; exact hσ1
    set σ := π * a / 2
    set u₁ : ℂ → ℂ := fun w => cgoExp (toC z₀) σ w + conj (cgoExp (toC z₀) σ w) * W₁ a z₀ w
    set u₂ : ℂ → ℂ := fun w => conj (cgoExp (toC z₀) (-σ) w +
      conj (cgoExp (toC z₀) (-σ) w) * W₂ a z₀ w)
    have hu₁ : BukhgeimUniqueness2D.IsWeakSol ρ q₁ u₁ :=
      isWeakSol_cgo hq₁ hQ₁ hC'χ (by norm_num) hσ1 (toC z₀) _
    have hu₂ : BukhgeimUniqueness2D.IsWeakSol ρ q₂ u₂ := by
      have h := isWeakSol_conj (isWeakSol_cgo hq₂c hQ₂c hC'χ (by norm_num : (2 : ℝ) < 3) hσ2
        (toC z₀) (sFun (ρ + 2) q₂c (toC z₀)) (hρ := hρ))
      have e : (fun z => conj (q₂c z)) = q₂ := funext fun z => Complex.conj_conj _
      rw [e] at h
      exact h
    have h0 := horth u₁ u₂ hu₁ hu₂
    have hpt : ∀ z, g z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) *
        (1 + conj (E a z₀ (toC z)) * Rf a z₀ (toC z)) = f (toC z) * (u₁ (toC z) * u₂ (toC z)) := by
      intro z
      simp only [u₁, u₂, g]
      rw [cgo_pair_mul', chirp_eq_phase]
      simp only [Rf, E, σ]
      ring
    simp_rw [hpt]
    rw [integral_comp_toC (fun w => f w * (u₁ w * u₂ w)),
      ← integral_disc_eq_integral (ρ := ρ) fun w hw => by rw [hfs w hw, zero_mul], ← h0]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [f]; ring
  · -- the averaged estimate
    intro R
    set V := volume.real (Metric.closedBall (0 : ℝ × ℝ) R) with hVdef
    have hV0 : 0 ≤ V := measureReal_nonneg
    -- uniform constants
    obtain ⟨Cs₁, hCs₁⟩ := exists_bound_sFun (ρ := ρ + 2) hQ₁
    obtain ⟨Cs₂, hCs₂⟩ := exists_bound_sFun (ρ := ρ + 2) hQ₂c
    set cC : ℂ := (((max Cs₁ Cs₂ : ℝ≥0) : ℝ) : ℂ) with hcCdef
    have hcC : ‖cC‖ = ((max Cs₁ Cs₂ : ℝ≥0) : ℝ) := by
      rw [hcCdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hc₁ : ∀ z₀ : ℝ × ℝ, ‖sFun (ρ + 2) q₁ (toC z₀)‖ ≤ ‖cC‖ := fun z₀ => by
      rw [hcC]; exact (hCs₁ _).trans (by exact_mod_cast le_max_left _ _)
    have hc₂ : ∀ z₀ : ℝ × ℝ, ‖sFun (ρ + 2) q₂c (toC z₀)‖ ≤ ‖cC‖ := fun z₀ => by
      rw [hcC]; exact (hCs₂ _).trans (by exact_mod_cast le_max_right _ _)
    have hL2 := stepL2_nonneg hρ2 zero_le_one hC'χ0 Q.2
    set A := 2 * initSup (ρ + 2) 3 1 C'χ Q cC * stepL2 (ρ + 2) 1 C'χ Q with hAdef
    set L := initL2 (ρ + 2) 1 C'χ Q cC + 2 * initSup (ρ + 2) 3 1 C'χ Q cC *
      stepL2 (ρ + 2) 1 C'χ Q with hLdef
    have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg zero_le_two
      (initSup_nonneg cC hρ2 (by norm_num) zero_le_one hC'χ0 Q.2)) hL2
    set Kf := (eLpNorm f 2 (μD (ρ + 2))).toReal with hKfdef
    have hKf0 : 0 ≤ Kf := ENNReal.toReal_nonneg
    -- remainder bounds, uniform in the centre
    have hWB : ∀ a, T ≤ π * a / 2 → ∀ (z₀ : ℝ × ℝ) {q : ℂ → ℂ} (hq : Measurable q)
        (hQ : ∀ z, ‖q z‖ ≤ Q) (s : ℝ), |s| = π * a / 2 → ‖sFun (ρ + 2) q (toC z₀)‖ ≤ ‖cC‖ →
        ‖neumannSol (toC z₀) hq hQ hχ hχb (sFun (ρ + 2) q (toC z₀)) s (ρ + 2) -
            neumannInit (toC z₀) s hq hQ hχm hχb (ρ + 2) (sFun (ρ + 2) q (toC z₀))‖ ≤
          A * ((π * a / 2) ^ (-(1 / 2 : ℝ)) * (π * a / 2) ^ (-(6 / 11 : ℝ))) ∧
        ‖neumannSol (toC z₀) hq hQ hχ hχb (sFun (ρ + 2) q (toC z₀)) s (ρ + 2)‖ ≤
          L * (π * a / 2) ^ (-(6 / 11 : ℝ)) := by
      intro a ha z₀ q hq hQ s hs hc
      have hσ : T ≤ |s| := hs ▸ ha
      have hp : 0 ≤ (π * a / 2) ^ (-(1 / 2 : ℝ)) * (π * a / 2) ^ (-(6 / 11 : ℝ)) := by
        have : 0 ≤ π * a / 2 := by linarith
        positivity
      have hp6 : 0 ≤ (π * a / 2) ^ (-(6 / 11 : ℝ)) := by
        have : 0 ≤ π * a / 2 := by linarith
        positivity
      have hmono := initSup_mono (Q := Q) (C'χ := C'χ) (Cχ := 1) hc hρ2 (by norm_num : (2 : ℝ) < 3)
        zero_le_one hC'χ0
      constructor
      · have h := norm_neumannSol_sub_init_le (by linarith : (0 : ℝ) < ρ + 2)
          (by linarith : ρ + 1 < ρ + 2) hq hQ hχ (fun z hz => cutχ_eq_zero ρ hρ hz) hχb hC'χ
          (by norm_num : (2 : ℝ) < 3) hσ (toC z₀) (sFun (ρ + 2) q (toC z₀))
        rw [hs] at h
        refine h.trans ?_
        simp only [NNReal.coe_one] at hmono ⊢
        rw [hAdef]
        gcongr
      · have h := (neumannSol_spec (by linarith : (0 : ℝ) < ρ + 2)
          (by linarith : ρ + 1 < ρ + 2) hq hQ hχ (fun z hz => cutχ_eq_zero ρ hρ hz) hχb hC'χ
          (by norm_num : (2 : ℝ) < 3) hσ (toC z₀) (sFun (ρ + 2) q (toC z₀))).2.2
        rw [hs] at h
        refine h.trans ?_
        have hmono2 := initL2_mono (Q := Q) (C'χ := C'χ) (Cχ := 1) hc hρ2 zero_le_one hC'χ0
        simp only [NNReal.coe_one] at hmono hmono2 ⊢
        rw [hLdef]
        gcongr
    -- the error size and its decay
    set δ : ℝ → ℝ := fun a => 2 * Kf * (A * ((π * a / 2) ^ (-(1 / 2 : ℝ)) *
        (π * a / 2) ^ (-(6 / 11 : ℝ)))) + (2 * Q : ℝ) * (L * (π * a / 2) ^ (-(6 / 11 : ℝ))) *
        (L * (π * a / 2) ^ (-(6 / 11 : ℝ))) with hδdef
    have hδlim : Tendsto (fun a => a * δ a) atTop (𝓝 0) := by
      have h1 := (tendsto_mul_rpow_neg (by norm_num : (1 : ℝ) < 23 / 22)).const_mul (2 * Kf * A)
      have h2 := (tendsto_mul_rpow_neg (by norm_num : (1 : ℝ) < 12 / 11)).const_mul
        ((2 * Q : ℝ) * L * L)
      have h3 := h1.add h2
      rw [mul_zero, mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      have hp : 0 < π * a / 2 := by positivity
      simp only [hδdef]
      rw [show -(23 / 22 : ℝ) = -(1 / 2) + -(6 / 11) by norm_num, Real.rpow_add hp,
        show -(12 / 11 : ℝ) = -(6 / 11) + -(6 / 11) by norm_num, Real.rpow_add hp]
      ring
    -- the two cross terms
    set X₁ : ℝ → ℝ × ℝ → ℂ := fun a z₀ => ∫ w, f w * neumannInit (toC z₀) (π * a / 2) hq₁ hQ₁
      hχm hχb (ρ + 2) (sFun (ρ + 2) q₁ (toC z₀)) w ∂μD (ρ + 2) with hX₁def
    set X₂ : ℝ → ℝ × ℝ → ℂ := fun a z₀ => ∫ w, conj (f w) * neumannInit (toC z₀) (-(π * a / 2))
      hq₂c hQ₂c hχm hχb (ρ + 2) (sFun (ρ + 2) q₂c (toC z₀)) w ∂μD (ρ + 2) with hX₂def
    have hX₁ : Tendsto (fun a : ℝ => eLpNorm (fun z₀ => (a : ℂ) * X₁ a z₀) 2 volume) atTop
        (𝓝 0) := tendsto_eLpNorm_integral_mul_neumannInit hq₁ hQ₁ hχm hχb hf hF
    have hX₂ : Tendsto (fun a : ℝ => eLpNorm (fun z₀ => (a : ℂ) * X₂ a z₀) 2 volume) atTop
        (𝓝 0) := tendsto_eLpNorm_integral_mul_neumannInit_neg hq₂c hQ₂c hχm hχb hfc hFc
    set e₁ : ℝ → ℝ := fun a => (eLpNorm (fun z₀ => (a : ℂ) * X₁ a z₀) 2 volume).toReal
    set e₂ : ℝ → ℝ := fun a => (eLpNorm (fun z₀ => (a : ℂ) * X₂ a z₀) 2 volume).toReal
    have he₁ : Tendsto e₁ atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hX₁
    have he₂ : Tendsto e₂ atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hX₂
    refine ⟨fun a => √2 * (e₁ a + e₂ a) / a + √(2 * V) * δ a, ?_, ?_⟩
    · have h := ((he₁.add he₂).const_mul √2).add (hδlim.const_mul √(2 * V))
      rw [add_zero, mul_zero, mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      field_simp
    · filter_upwards [hev, eventually_gt_atTop 0, hX₁.eventually (gt_mem_nhds ENNReal.zero_lt_top),
        hX₂.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with a ha hapos h1 h2
      have hσpos : 0 < π * a / 2 := by positivity
      have hL0 : 0 ≤ L := add_nonneg (by
        rw [initL2]; have := cauchySup_nonneg (ρ + 2); have := discVol_nonneg (ρ + 2)
        exact sobConst_nonneg hρ2 (by positivity)
          (cutDerivConst_nonneg cC one_le_two zero_le_one hC'χ0 (by positivity)))
        (mul_nonneg (mul_nonneg zero_le_two
          (initSup_nonneg cC hρ2 (by norm_num) zero_le_one hC'χ0 Q.2)) hL2)
      have hδ0 : 0 ≤ δ a := by simp only [hδdef]; positivity
      refine setIntegral_sq_le_of_split hapos hδ0 h1 h2 (fun z₀ => ?_)
      rw [hRem]
      have hsplit := norm_pairing_sub_le hf hF (measurable_bukhgeimPhase (toC z₀) (π * a / 2))
        (norm_bukhgeimPhase (toC z₀) (π * a / 2)) (W₁ a z₀)
        (neumannInit (toC z₀) (π * a / 2) hq₁ hQ₁ hχm hχb (ρ + 2) (sFun (ρ + 2) q₁ (toC z₀)))
        (W₂ a z₀) (neumannInit (toC z₀) (-(π * a / 2)) hq₂c hQ₂c hχm hχb (ρ + 2)
          (sFun (ρ + 2) q₂c (toC z₀)))
      obtain ⟨b1, b1'⟩ := hWB a ha z₀ hq₁ hQ₁ (π * a / 2) (abs_of_pos hσpos) (hc₁ z₀)
      obtain ⟨b2, b2'⟩ := hWB a ha z₀ hq₂c hQ₂c (-(π * a / 2))
        (by rw [abs_neg, abs_of_pos hσpos]) (hc₂ z₀)
      refine hsplit.trans ?_
      simp only [hδdef]
      have hW1 : 0 ≤ ‖W₁ a z₀‖ := norm_nonneg _
      have hW2 : 0 ≤ ‖W₂ a z₀‖ := norm_nonneg _
      have e2Q : ((2 * Q : ℝ≥0) : ℝ) = 2 * (Q : ℝ) := by push_cast; ring
      rw [e2Q]
      have m1 : Kf * ‖W₁ a z₀ - _‖ ≤ Kf * (A * ((π * a / 2) ^ (-(1 / 2 : ℝ)) *
          (π * a / 2) ^ (-(6 / 11 : ℝ)))) := mul_le_mul_of_nonneg_left b1 hKf0
      have m2 : Kf * ‖W₂ a z₀ - _‖ ≤ Kf * (A * ((π * a / 2) ^ (-(1 / 2 : ℝ)) *
          (π * a / 2) ^ (-(6 / 11 : ℝ)))) := mul_le_mul_of_nonneg_left b2 hKf0
      have m3 : 2 * (Q : ℝ) * ‖W₁ a z₀‖ * ‖W₂ a z₀‖ ≤
          2 * (Q : ℝ) * (L * (π * a / 2) ^ (-(6 / 11 : ℝ))) *
            (L * (π * a / 2) ^ (-(6 / 11 : ℝ))) := by
        gcongr
      linarith

/-- **Uniqueness for bounded potentials in 2D** (DT link 5, rung R5): if `q₁, q₂` are bounded
and measurable, agree outside `D_ρ`, and the exterior data of `q₁` are contained in those of
`q₂` (every `L²` weak solution for `q₁` agrees outside a compact subset of `D_ρ` with one for
`q₂`), then `q₁ = q₂` almost everywhere. -/
theorem ae_eq_of_exteriorDataSubset_of_bounded {ρ : ℝ} (hρ : 0 < ρ) {q₁ q₂ : ℂ → ℂ}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) {Q : ℝ≥0} (hQ₁ : ∀ z, ‖q₁ z‖ ≤ Q)
    (hQ₂ : ∀ z, ‖q₂ z‖ ≤ Q) (hs : ∀ z ∉ disc ρ, q₁ z = q₂ z)
    (hdata : BukhgeimCauchyData2D.ExteriorDataSubset ρ q₁ q₂) : q₁ =ᵐ[volume] q₂ := by
  refine ae_eq_of_orthogonal_of_bounded hρ hq₁ hq₂ hQ₁ hQ₂ hs fun u₁ u₂ hu₁ hu₂ => ?_
  obtain ⟨v, hv, K, hK, hKs, hvu⟩ := hdata u₁ hu₁
  exact BukhgeimCauchyData2D.integral_sub_mul_mul_eq_zero
    ⟨hq₁, ⟨Q, hQ₁⟩⟩ ⟨hq₂, ⟨Q, hQ₂⟩⟩ hu₁ hu₂ hv hK hKs hvu

/-- **2D diffraction-tomography uniqueness from exterior data, bounded contrasts** (rung R5).
If `η₁, η₂` are bounded, measurable and vanish outside `D_ρ`, `k ≠ 0`, and the exterior data of
the Helmholtz potential `k² (1 + η₁)` are contained in those of `k² (1 + η₂)`, then `η₁ = η₂`
almost everywhere. -/
theorem ae_eq_of_exteriorData_helmholtz_of_bounded {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ} (hk : k ≠ 0)
    {η₁ η₂ : ℂ → ℂ} (hη₁ : Measurable η₁) (hη₂ : Measurable η₂) {M : ℝ≥0}
    (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hs₁ : ∀ z ∉ disc ρ, η₁ z = 0)
    (hs₂ : ∀ z ∉ disc ρ, η₂ z = 0)
    (hdata : BukhgeimCauchyData2D.ExteriorDataSubset ρ (BukhgeimCauchyData2D.helmholtzPot k η₁)
      (BukhgeimCauchyData2D.helmholtzPot k η₂)) : η₁ =ᵐ[volume] η₂ := by
  have hbd : ∀ {η : ℂ → ℂ}, (∀ z, ‖η z‖ ≤ M) → ∀ z,
      ‖BukhgeimCauchyData2D.helmholtzPot k η z‖ ≤ (‖(k : ℂ) ^ 2‖₊ * (1 + M) : ℝ≥0) := by
    intro η hη z
    simp only [BukhgeimCauchyData2D.helmholtzPot, norm_mul, NNReal.coe_mul, coe_nnNorm,
      NNReal.coe_add, NNReal.coe_one]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simpa using hη z))
      (norm_nonneg _)
  have h := ae_eq_of_exteriorDataSubset_of_bounded hρ
    (measurable_const.mul (measurable_const.add hη₁))
    (measurable_const.mul (measurable_const.add hη₂)) (hbd hM₁) (hbd hM₂)
    (fun z hz => by simp [hs₁ z hz, hs₂ z hz]) hdata
  refine h.mono fun z hz => ?_
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk)
  exact add_left_cancel (mul_left_cancel₀ hk2 hz)

end Main

end MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

end
