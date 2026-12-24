/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

/-!
# An explicit visibility margin for hat-function (continuous piecewise-multilinear) classes

`VoxelVisibilityMargin` gives the margin `(2/π)ᵈ` for piecewise-constant contrasts on a cubic mesh.
This file does the same for the continuous finite-element class built from tensor-product hat
functions: contrasts `η(x) = ∑ₖ aₖ ∏ᵢ hat h (xᵢ - h nₖᵢ)` with `hat h t = max 0 (1 - |t|/h)`,
nodes `h (n k)` at any finite set of distinct points of the mesh `hℤᵈ`, and nodal values `aₖ`
(`hatFun_latticePt`). In one dimension these are the P1 elements; for `d ≥ 2` they are the
continuous piecewise-multilinear (Q1) elements on the cubic mesh.

If the observed band contains the Nyquist cube `[-1/(2h), 1/(2h)]ᵈ`, every such contrast satisfies

  `(2/π)^{2d} ‖η‖ ≤ ‖P_{(jointMask Y)ᶜ} η‖`,

independently of the number of nodes, the support radius, the wavenumber and the mesh size.

Proof: a hat contrast is the voxel contrast with values `aₖ / hᵈ` smoothed by the centred cell,
`η = v ⋆ 1_cell` (`hatFun_eq_convolution`). Hence `𝓕 η = (∏ᵢ sinc)² · T` with a lattice sum `T`,
and on the Nyquist cube each sinc factor is at least `2h/π`, which gives
`∫_Q |𝓕 η|² ≥ (2/π)^{4d} hᵈ ∑ |aₖ|²`. On the other side `η(x)` is an average of `v` over a cell
times `hᵈ`; Jensen's inequality and `∫ (|v|² ⋆ 1_cell) = ∫ |v|² · hᵈ` give the upper Riesz bound
`‖η‖² ≤ hᵈ ∑ |aₖ|²` (`integral_norm_hatFun_sq_le`).

* `hatFun_eq_convolution`, `fourier_hatFun`: the convolution structure and the Fourier transform.
* `norm_hatFun_sq_le`, `integral_norm_hatFun_sq_le`: the energy bound.
* `le_setIntegral_nyquistCube_norm_fourier_hatFun_sq`: the spectral bound.
* `hatFun_latticePt`, `hatClass_le_supportedL2`: nodal interpolation and support.
* `visibleOn_hatClass`: **the explicit margin** `(2/π)^{2d}`.
* `norm_visibleLeftInverse_hatClass_le`, `closedForm_hatClass`, `master_theorem_hatClass`: the
  margin in the Born branch and in `master_theorem_of_visibleOn`, threshold
  `sharpDataRadius (√|ι| (π/2)⁶)`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace MathlibExt.Analysis.Scattering.HatVisibilityMargin

open MeasureTheory FourierTransform Metric Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace Convolution
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

variable {d : ℕ}

theorem volume_setOf_forall {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} = ∏ i, volume (A i) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_setOf_forall hA).nullMeasurableSet]
  have : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} = Set.pi univ A := by
    ext y; simp
  rw [this, volume_pi_pi]

theorem volume_Ico_inter_Ioc (a b h : ℝ) :
    volume (Ico a (a + h) ∩ Ioc b (b + h)) = ENNReal.ofReal (h - |a - b|) := by
  have hlen : min (a + h) (b + h) - max a b = h - |a - b| := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left (by linarith), max_eq_right hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left hab, abs_of_nonneg (by linarith)]; ring
  apply le_antisymm
  · calc volume (Ico a (a + h) ∩ Ioc b (b + h))
        ≤ volume (Icc (max a b) (min (a + h) (b + h))) := by
          apply measure_mono
          rintro t ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨max_le h1 h3.le, le_min h2.le h4⟩
      _ = _ := by rw [Real.volume_Icc, hlen]
  · calc ENNReal.ofReal (h - |a - b|) = volume (Ioo (max a b) (min (a + h) (b + h))) := by
          rw [Real.volume_Ioo, hlen]
      _ ≤ _ := by
          apply measure_mono
          rintro t ⟨h1, h2⟩
          exact ⟨⟨(le_max_left _ _).trans h1.le, lt_of_lt_of_le h2 (min_le_left _ _)⟩,
            lt_of_le_of_lt (le_max_right _ _) h1, (lt_of_lt_of_le h2 (min_le_right _ _)).le⟩

/-- The one-dimensional hat function of half-width `h`. -/
def hat (h t : ℝ) : ℝ := max 0 (1 - |t| / h)

theorem mul_hat {h : ℝ} (hh : 0 < h) (t : ℝ) : h * hat h t = max 0 (h - |t|) := by
  rw [hat, mul_max_of_nonneg _ _ hh.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']

/-- The centred cell indicator. -/
def cubeFun (h : ℝ) : EuclideanSpace ℝ (Fin d) → ℂ := (voxel h 0).indicator fun _ => 1

theorem mem_voxel_zero_sub {h : ℝ} (x t : EuclideanSpace ℝ (Fin d)) :
    x - t ∈ voxel h 0 ↔ ∀ i, t i ∈ Ioc (x i - h / 2) (x i - h / 2 + h) := by
  simp only [voxel, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc, Pi.zero_apply, Int.cast_zero,
    mul_zero, zero_sub, zero_add, PiLp.sub_apply]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The overlap of a cell with a shifted centred cell. -/
def overlap (h : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i, t i ∈ Ico (h * m i - h / 2) (h * m i - h / 2 + h) ∩ Ioc (x i - h / 2) (x i - h / 2 + h)}

theorem measurableSet_overlap (h : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (overlap h m x) :=
  measurableSet_setOf_forall fun _ => measurableSet_Ico.inter measurableSet_Ioc

theorem volume_overlap {h : ℝ} (hh : 0 < h) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    volume.real (overlap h m x) = h ^ d * ∏ i, hat h (x i - h * m i) := by
  rw [Measure.real, overlap, volume_setOf_forall fun _ => measurableSet_Ico.inter measurableSet_Ioc]
  simp_rw [volume_Ico_inter_Ioc]
  rw [ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_ofReal']
  rw [show h ^ d = ∏ _i : Fin d, h by simp, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_hat hh, max_comm, abs_sub_comm]
    congr 2
    ring_nf
  
theorem indicator_mul_cubeFun (h : ℝ) (m : Fin d → ℤ) (x t : EuclideanSpace ℝ (Fin d)) :
    (voxel h m).indicator (fun _ => (1 : ℂ)) t * cubeFun h (x - t) =
      (overlap h m x).indicator (fun _ => (1 : ℂ)) t := by
  have hv : t ∈ voxel h m ↔ ∀ i, t i ∈ Ico (h * m i - h / 2) (h * m i - h / 2 + h) := by
    simp only [voxel, Set.mem_ofPred_eq, Set.mem_Ico]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have ho : t ∈ overlap h m x ↔ t ∈ voxel h m ∧ x - t ∈ voxel h 0 := by
    rw [hv, mem_voxel_zero_sub, overlap, Set.mem_ofPred_eq, ← forall_and]
    rfl
  unfold cubeFun
  by_cases h1 : t ∈ voxel h m <;> by_cases h2 : x - t ∈ voxel h 0 <;> simp [h1, h2, ho]


variable {κ : Type*} [Fintype κ]

/-- A hat-function (continuous piecewise-multilinear) contrast
`∑ₖ aₖ ∏ᵢ hat h (xᵢ - h nₖᵢ)` on the mesh of side `h`. -/
def hatFun (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, a k * ∏ i, ((hat h (x i - h * n k i) : ℝ) : ℂ)

/-- Coefficients scaled by `h⁻ᵈ`. -/
def scaleCoeff (h : ℝ) (d : ℕ) (a : κ → ℂ) : κ → ℂ := fun k => (((h ^ d)⁻¹ : ℝ) : ℂ) * a k

theorem integrable_overlap_indicator {h : ℝ} (hh : 0 ≤ h) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    Integrable ((overlap h m x).indicator fun _ => c) volume := by
  rw [integrable_indicator_iff (measurableSet_overlap h m x)]
  refine integrableOn_const (ne_top_of_le_ne_top (b := volume (voxel h m)) ?_ (measure_mono ?_))
  · rw [volume_voxel hh]; exact ENNReal.ofReal_ne_top
  · intro t ht i
    obtain ⟨⟨h1, h2⟩, -⟩ := ht i
    exact ⟨h1, by linarith⟩

/-- **A hat contrast is a voxel contrast smoothed by the centred cell.** -/
theorem hatFun_eq_convolution {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    hatFun h n a = voxelFun h n (scaleCoeff h d a) ⋆[ContinuousLinearMap.mul ℂ ℂ] cubeFun h := by
  funext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', voxelFun, Finset.sum_mul, mul_assoc,
    indicator_mul_cubeFun]
  rw [integral_finsetSum _ fun k _ => (integrable_overlap_indicator hh.le _ x 1).const_mul _]
  unfold hatFun
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_indicator (measurableSet_overlap h _ x), setIntegral_const,
    volume_overlap hh, scaleCoeff, Complex.real_smul, mul_one]
  push_cast
  have : (h : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  field_simp

theorem integrable_cubeFun {h : ℝ} (hh : 0 ≤ h) : Integrable (cubeFun (d := d) h) volume :=
  integrable_voxel_indicator hh 0 1

theorem integrable_hatFun {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Integrable (hatFun h n a) volume := by
  rw [hatFun_eq_convolution hh]
  exact (integrable_voxelFun hh.le n _).integrable_convolution _ (integrable_cubeFun hh.le)

theorem fourier_cubeFun {h : ℝ} (hh : 0 ≤ h) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (cubeFun h) ξ = ∏ i, boxFT h (ξ i) := by
  rw [cubeFun, fourier_voxel hh, inner_latticePt]
  simp

theorem latticeSum_scaleCoeff (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    latticeSum h n (scaleCoeff h d a) ξ = (((h ^ d)⁻¹ : ℝ) : ℂ) * latticeSum h n a ξ := by
  simp only [latticeSum, scaleCoeff, Finset.mul_sum, mul_assoc]

/-- **Fourier transform of a hat contrast** = (product of sincs)² × scaled lattice sum. -/
theorem fourier_hatFun {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (hatFun h n a) ξ =
      (∏ i, boxFT h (ξ i)) ^ 2 * latticeSum h n (scaleCoeff h d a) ξ := by
  rw [hatFun_eq_convolution hh, Real.fourier_mul_convolution_eq (integrable_voxelFun hh.le n _)
    (integrable_cubeFun hh.le), fourier_voxelFun hh.le, fourier_cubeFun hh.le]
  ring


/-- The cell of side `h` seen from `x`: `{t | x - t ∈ voxel h 0}`. -/
def shiftCell (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i, t i ∈ Ioc (x i - h / 2) (x i - h / 2 + h)}

theorem measurableSet_shiftCell (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (shiftCell h x) :=
  measurableSet_setOf_forall fun _ => measurableSet_Ioc

theorem volume_shiftCell {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin d)) :
    volume (shiftCell h x) = ENNReal.ofReal (h ^ d) := by
  rw [shiftCell, volume_setOf_forall fun _ => measurableSet_Ioc]
  simp only [Real.volume_Ioc, show ∀ i : Fin d, x i - h / 2 + h - (x i - h / 2) = h from
    fun i => by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh]

theorem cubeFun_sub (h : ℝ) (x t : EuclideanSpace ℝ (Fin d)) :
    cubeFun h (x - t) = (shiftCell h x).indicator (fun _ => (1 : ℂ)) t := by
  have : x - t ∈ voxel h 0 ↔ t ∈ shiftCell h x := mem_voxel_zero_sub x t
  unfold cubeFun
  by_cases ht : t ∈ shiftCell h x <;> simp [ht, this]

/-- A hat contrast at `x` is the integral of the scaled voxel contrast over the cell seen from
`x`. -/
theorem hatFun_eq_setIntegral {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hatFun h n a x = ∫ t in shiftCell h x, voxelFun h n (scaleCoeff h d a) t := by
  rw [hatFun_eq_convolution hh, convolution_def, ← integral_indicator (measurableSet_shiftCell h x)]
  congr 1
  funext t
  rw [ContinuousLinearMap.mul_apply', cubeFun_sub]
  by_cases ht : t ∈ shiftCell h x <;> simp [ht]

theorem integrable_norm_voxelFun_sq {h : ℝ} (hh : 0 ≤ h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Integrable (fun t => ‖voxelFun h n a t‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (memLp_voxelFun hh n a).aestronglyMeasurable).mp
    (memLp_voxelFun hh n a)

/-- **Pointwise Jensen bound** `|η(x)|² ≤ hᵈ ∫_{cell(x)} |v|²`. -/
theorem norm_hatFun_sq_le {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hatFun h n a x‖ ^ 2 ≤
      h ^ d * ∫ t in shiftCell h x, ‖voxelFun h n (scaleCoeff h d a) t‖ ^ 2 := by
  set v := voxelFun h n (scaleCoeff h d a)
  have hvol : volume (shiftCell h x) = ENNReal.ofReal (h ^ d) := volume_shiftCell hh.le x
  have hpos : 0 < h ^ d := pow_pos hh d
  have hreal : volume.real (shiftCell h x) = h ^ d := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hpos.le]
  have hconv : ConvexOn ℝ univ ((fun z : ℂ => ‖z‖) ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have J := hconv.map_set_average_le (μ := volume) (t := shiftCell h x) (f := v)
    ((continuous_norm.pow 2).continuousOn) isClosed_univ
    (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) (ae_of_all _ fun _ => mem_univ _)
    (integrable_voxelFun hh.le n _).integrableOn
    (integrable_norm_voxelFun_sq hh.le n _).integrableOn
  simp only [Pi.pow_apply, setAverage_eq, hreal] at J
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), smul_eq_mul, mul_pow] at J
  rw [hatFun_eq_setIntegral hh]
  have h2 : (h ^ d) ^ 2 * (((h ^ d)⁻¹) ^ 2 * ‖∫ t in shiftCell h x, v t‖ ^ 2) ≤
      (h ^ d) ^ 2 * ((h ^ d)⁻¹ * ∫ t in shiftCell h x, ‖v t‖ ^ 2) :=
    mul_le_mul_of_nonneg_left J (by positivity)
  have e1 : (h ^ d) ^ 2 * (((h ^ d)⁻¹) ^ 2 * ‖∫ t in shiftCell h x, v t‖ ^ 2) =
      ‖∫ t in shiftCell h x, v t‖ ^ 2 := by field_simp
  have e2 : (h ^ d) ^ 2 * ((h ^ d)⁻¹ * ∫ t in shiftCell h x, ‖v t‖ ^ 2) =
      h ^ d * ∫ t in shiftCell h x, ‖v t‖ ^ 2 := by field_simp
  rw [e1, e2] at h2
  exact h2


theorem norm_scaleCoeff_sq_sum {h : ℝ} (hh : 0 < h) (a : κ → ℂ) :
    ∑ k, ‖scaleCoeff h d a k‖ ^ 2 = ((h ^ d)⁻¹) ^ 2 * ∑ k, ‖a k‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaleCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hh d)), mul_pow]

/-- The real centred cell indicator. -/
def cellR (h : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := (voxel h 0).indicator fun _ => 1

/-- The dominating function `|v|² ⋆ 1_cell` of a hat contrast. -/
def hatDom (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (fun t => ‖voxelFun h n (scaleCoeff h d a) t‖ ^ 2) ⋆[ContinuousLinearMap.mul ℝ ℝ] cellR h

theorem integrable_cellR {h : ℝ} (hh : 0 ≤ h) : Integrable (cellR (d := d) h) volume := by
  rw [cellR, integrable_indicator_iff (measurableSet_voxel h 0)]
  exact integrableOn_const (by rw [volume_voxel hh]; exact ENNReal.ofReal_ne_top)

theorem integral_cellR {h : ℝ} (hh : 0 ≤ h) : ∫ t, cellR (d := d) h t = h ^ d := by
  rw [cellR, integral_indicator (measurableSet_voxel h 0), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, volume_voxel hh, ENNReal.toReal_ofReal (by positivity)]

theorem integrable_hatDom {h : ℝ} (hh : 0 ≤ h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Integrable (hatDom h n a) volume :=
  (integrable_norm_voxelFun_sq hh n _).integrable_convolution _ (integrable_cellR hh)

theorem setIntegral_shiftCell_eq_hatDom (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t in shiftCell h x, ‖voxelFun h n (scaleCoeff h d a) t‖ ^ 2 = hatDom h n a x := by
  rw [hatDom, convolution_def, ← integral_indicator (measurableSet_shiftCell h x)]
  congr 1
  funext t
  rw [ContinuousLinearMap.mul_apply']
  have : x - t ∈ voxel h 0 ↔ t ∈ shiftCell h x := mem_voxel_zero_sub x t
  by_cases ht : t ∈ shiftCell h x <;> simp [cellR, ht, this]

theorem norm_hatFun_sq_le_hatDom {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖hatFun h n a x‖ ^ 2 ≤ h ^ d * hatDom h n a x := by
  rw [← setIntegral_shiftCell_eq_hatDom]
  exact norm_hatFun_sq_le hh n a x

theorem integral_hatDom {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) : ∫ x, hatDom h n a x = ∑ k, ‖a k‖ ^ 2 := by
  rw [hatDom, integral_convolution _ (integrable_norm_voxelFun_sq hh.le n _)
    (integrable_cellR hh.le), ContinuousLinearMap.mul_apply', integral_cellR hh.le,
    integral_norm_voxelFun_sq hh hn, norm_scaleCoeff_sq_sum hh]
  have : h ^ d ≠ 0 := (pow_pos hh d).ne'
  field_simp

theorem integrable_norm_hatFun_sq {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Integrable (fun x => ‖hatFun h n a x‖ ^ 2) volume := by
  refine ((integrable_hatDom hh.le n a).const_mul (h ^ d)).mono'
    ((integrable_hatFun hh n a).aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_hatFun_sq_le_hatDom hh n a x

theorem memLp_hatFun {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    MemLp (hatFun h n a) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (integrable_hatFun hh n a).aestronglyMeasurable).mpr
    (integrable_norm_hatFun_sq hh n a)

/-- **Energy of a hat contrast:** `∫ |η|² ≤ hᵈ ∑ₖ |aₖ|²` (upper Riesz bound). -/
theorem integral_norm_hatFun_sq_le {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ}
    (hn : Function.Injective n) (a : κ → ℂ) :
    ∫ x, ‖hatFun h n a x‖ ^ 2 ≤ h ^ d * ∑ k, ‖a k‖ ^ 2 := by
  calc ∫ x, ‖hatFun h n a x‖ ^ 2 ≤ ∫ x, h ^ d * hatDom h n a x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_hatDom hh.le n a).const_mul _)
          (ae_of_all _ fun x => norm_hatFun_sq_le_hatDom hh n a x)
    _ = h ^ d * ∑ k, ‖a k‖ ^ 2 := by
        rw [integral_const_mul, integral_hatDom hh hn]

theorem norm_prod_boxFT_sq_ge {h : ℝ} (hh : 0 < h) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ nyquistCube h) : (2 / π * h) ^ (2 * d) ≤ ‖(∏ i, boxFT h (ξ i)) ^ 2‖ := by
  rw [norm_pow, pow_mul']
  exact pow_le_pow_left₀ (by positivity) (norm_prod_boxFT_ge hh hξ) 2

/-- **Spectral energy of a hat contrast on the Nyquist cube.** -/
theorem le_setIntegral_nyquistCube_norm_fourier_hatFun_sq {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (a : κ → ℂ) :
    (2 / π) ^ (4 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2) ≤
      ∫ ξ in nyquistCube h, ‖𝓕 (hatFun h n a) ξ‖ ^ 2 := by
  set b := scaleCoeff h d a
  have hfin := volume_nyquistCube_lt_top (d := d) h
  have hT := setIntegral_nyquistCube_norm_latticeSum_sq hh hn b
  have hTint : IntegrableOn (fun ξ => ‖latticeSum h n b ξ‖ ^ 2) (nyquistCube h) volume := by
    refine Measure.integrableOn_of_bounded (M := (∑ k, ‖b k‖) ^ 2) hfin.ne
      ((continuous_latticeSum h n b).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    unfold latticeSum
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    simp
  have hFint : IntegrableOn (fun ξ => ‖𝓕 (hatFun h n a) ξ‖ ^ 2) (nyquistCube h) volume := by
    have hc : Continuous (𝓕 (hatFun h n a)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) (integrable_hatFun hh n a)
    refine Measure.integrableOn_of_bounded (M := (∫ x, ‖hatFun h n a x‖) ^ 2) hfin.ne
      (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact Real.norm_fourier_le_integral_norm _ _
  calc (2 / π) ^ (4 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2)
      = (2 / π * h) ^ (4 * d) * ∫ ξ in nyquistCube h, ‖latticeSum h n b ξ‖ ^ 2 := by
        rw [hT, norm_scaleCoeff_sq_sum hh, mul_pow, one_div, inv_pow]
        have : h ^ d ≠ 0 := (pow_pos hh d).ne'
        rw [show 4 * d = d + d + d + d by ring]
        simp only [pow_add]
        field_simp
    _ = ∫ ξ in nyquistCube h, (2 / π * h) ^ (4 * d) * ‖latticeSum h n b ξ‖ ^ 2 :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ ξ in nyquistCube h, ‖𝓕 (hatFun h n a) ξ‖ ^ 2 := by
        refine setIntegral_mono_on (hTint.const_mul _) hFint (measurableSet_nyquistCube h)
          fun ξ hξ => ?_
        have h1 := norm_prod_boxFT_sq_ge hh hξ
        have h0 : 0 ≤ (2 / π * h) ^ (2 * d) := by positivity
        have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2)
          (sq_nonneg ‖latticeSum h n b ξ‖)
        rw [fourier_hatFun hh, norm_mul]
        calc (2 / π * h) ^ (4 * d) * ‖latticeSum h n b ξ‖ ^ 2
            = ((2 / π * h) ^ (2 * d)) ^ 2 * ‖latticeSum h n b ξ‖ ^ 2 := by ring
          _ ≤ ‖(∏ i, boxFT h (ξ i)) ^ 2‖ ^ 2 * ‖latticeSum h n b ξ‖ ^ 2 := h2
          _ = (‖(∏ i, boxFT h (ξ i)) ^ 2‖ * ‖latticeSum h n b ξ‖) ^ 2 := by ring


/-- A hat contrast as an element of `L²`. -/
def hatL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) : L2R d :=
  (memLp_hatFun hh n a).toLp (hatFun h n a)

theorem coeFn_hatL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    (hatL2 hh n a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] hatFun h n a :=
  (memLp_hatFun hh n a).coeFn_toLp

theorem norm_hatL2_sq_le {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) : ‖hatL2 hh n a‖ ^ 2 ≤ h ^ d * ∑ k, ‖a k‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine le_of_eq_of_le (integral_congr_ae ((coeFn_hatL2 hh n a).mono fun x hx => ?_))
    (integral_norm_hatFun_sq_le hh hn a)
  simp only [hx]

theorem le_norm_spectralProj_hatL2_sq {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ}
    (hn : Function.Injective n) (a : κ → ℂ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hQΩ : nyquistCube h ⊆ Ω) :
    (2 / π) ^ (4 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2) ≤ ‖spectralProj Ω hΩ (hatL2 hh n a)‖ ^ 2 := by
  have hF : 𝓕 (hatFun h n a) =ᵐ[volume] ((𝓕 (hatL2 hh n a) : L2R d) :
      EuclideanSpace ℝ (Fin d) → ℂ) :=
    fourier_ae_eq_L2_Rd (integrable_hatFun hh n a) (memLp_hatFun hh n a)
  have h1 : ∫ ξ in nyquistCube h, ‖𝓕 (hatFun h n a) ξ‖ ^ 2 =
      ‖spatialProj (nyquistCube h) (measurableSet_nyquistCube h) (𝓕 (hatL2 hh n a))‖ ^ 2 := by
    rw [norm_spatialProj_sq]
    exact integral_congr_ae (ae_restrict_of_ae (hF.mono fun ξ hξ => by simp only [hξ]))
  calc (2 / π) ^ (4 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2)
      ≤ ∫ ξ in nyquistCube h, ‖𝓕 (hatFun h n a) ξ‖ ^ 2 :=
        le_setIntegral_nyquistCube_norm_fourier_hatFun_sq hh hn a
    _ = ‖spatialProj (nyquistCube h) (measurableSet_nyquistCube h) (𝓕 (hatL2 hh n a))‖ ^ 2 :=
        h1
    _ ≤ ‖spectralProj Ω hΩ (hatL2 hh n a)‖ ^ 2 := by
        gcongr
        exact norm_spatialProj_fourier_le_norm_spectralProj _ hΩ hQΩ _

/-- **Linear map from nodal values to hat contrasts.** -/
def hatMap {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) : (κ → ℂ) →ₗ[ℂ] L2R d where
  toFun := hatL2 hh n
  map_add' a b := by
    apply Lp.ext
    filter_upwards [coeFn_hatL2 hh n (a + b), coeFn_hatL2 hh n a, coeFn_hatL2 hh n b,
      Lp.coeFn_add (hatL2 hh n a) (hatL2 hh n b)] with x h1 h2 h3 h4
    rw [h4, h1, Pi.add_apply, h2, h3]
    simp only [hatFun, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [coeFn_hatL2 hh n (c • a), coeFn_hatL2 hh n a,
      Lp.coeFn_smul c (hatL2 hh n a)] with x h1 h2 h3
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2]
    simp only [hatFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **The hat-function model class** `span {∏ᵢ hat h (xᵢ - h nₖᵢ)}`: continuous
piecewise-multilinear contrasts with nodes `h (n k)` on the mesh of side `h`. -/
def hatClass {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) : Submodule ℂ (L2R d) :=
  LinearMap.range (hatMap hh n)

instance finiteDimensional_hatClass {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) :
    FiniteDimensional ℂ (hatClass hh n) :=
  LinearMap.finiteDimensional_range _

/-- The open support cube `∏ᵢ (h mᵢ - h, h mᵢ + h)` of the hat function at node `h m`. -/
def hatSupport (h : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioo (h * m i - h) (h * m i + h)}

theorem hat_eq_zero {h t : ℝ} (hh : 0 < h) (ht : h ≤ |t|) : hat h t = 0 := by
  rw [hat, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ hh, one_mul]
  exact ht

theorem hat_zero (h : ℝ) : hat h 0 = 1 := by simp [hat]

theorem prod_hat_eq_zero {h : ℝ} (hh : 0 < h) {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ hatSupport h m) : ∏ i, ((hat h (x i - h * m i) : ℝ) : ℂ) = 0 := by
  simp only [hatSupport, Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hat_eq_zero hh, Complex.ofReal_zero]
  by_contra hlt
  push Not at hlt
  rw [abs_lt] at hlt
  exact hi ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

theorem hatClass_le_supportedL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X)
    (hsub : ∀ k, hatSupport h (n k) ⊆ X) : hatClass hh n ≤ SupportedL2 X hX := by
  rintro η ⟨a, rfl⟩
  rw [mem_supportedL2_iff]
  apply Lp.ext
  change (spatialProj X hX (hatL2 hh n a) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
    (hatL2 hh n a : EuclideanSpace ℝ (Fin d) → ℂ)
  filter_upwards [spatialProj_coeFn X hX (hatL2 hh n a), coeFn_hatL2 hh n a] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2]
    symm
    exact Finset.sum_eq_zero fun k _ => by
      rw [prod_hat_eq_zero hh (fun hk => hx (hsub k hk)), mul_zero]

/-- **Nodal interpolation:** the hat contrast takes the value `aₖ` at the node `h (n k)`. -/
theorem hatFun_latticePt {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) (k : κ) : hatFun h n a (latticePt h (n k)) = a k := by
  unfold hatFun
  rw [Finset.sum_eq_single k]
  · simp [latticePt, hat_zero]
  · intro l _ hlk
    obtain ⟨i, hi⟩ : ∃ i, n l i ≠ n k i := by
      by_contra hcon
      push Not at hcon
      exact hlk (hn (funext fun i => (hcon i)))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [hat_eq_zero hh, Complex.ofReal_zero]
    have hge : (1 : ℝ) ≤ |((n k i - n l i : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi.symm)
    simp only [latticePt]
    rw [show h * (n k i : ℝ) - h * n l i = h * ((n k i - n l i : ℤ) : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos hh]
    nlinarith
  · simp

/-- **EXPLICIT VISIBILITY MARGIN FOR HAT-FUNCTION CLASSES.** If the observed band contains the
Nyquist cube of a mesh of side `h > 0`, every continuous piecewise-multilinear contrast with nodes
on any finite set of distinct mesh points is visible with margin `(2/π)^{2d}`. -/
theorem visibleOn_hatClass {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (Y : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hY : ∀ j, MeasurableSet (Y j)) (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) :
    VisibleOn Y hY (hatClass hh n) ((2 / π) ^ (2 * d)) := by
  rintro ⟨η, a, rfl⟩
  change (2 / π) ^ (2 * d) * ‖hatL2 hh n a‖ ≤
    ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (hatL2 hh n a)‖
  have h1 := le_norm_spectralProj_hatL2_sq hh hn a (measurableSet_jointMask Y hY).compl hQ
  have h0 := norm_hatL2_sq_le hh hn a
  have h2 : ((2 / π) ^ (2 * d) * ‖hatL2 hh n a‖) ^ 2 ≤
      ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (hatL2 hh n a)‖ ^ 2 := by
    calc ((2 / π) ^ (2 * d) * ‖hatL2 hh n a‖) ^ 2
        = (2 / π) ^ (4 * d) * ‖hatL2 hh n a‖ ^ 2 := by ring
      _ ≤ (2 / π) ^ (4 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ _ := h1
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2

theorem visibleOn_hatClass_of_closedBall {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (Y : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hY : ∀ j, MeasurableSet (Y j)) {j₀ : ι} {r : ℝ} (hr : Real.sqrt d / (2 * h) ≤ r)
    (hball : closedBall 0 r ⊆ (Y j₀)ᶜ) :
    VisibleOn Y hY (hatClass hh n) ((2 / π) ^ (2 * d)) := by
  refine visibleOn_hatClass hh hn Y hY fun ξ hξ hmem => ?_
  have h1 := nyquistCube_subset_closedBall hh hξ
  exact hball (closedBall_subset_closedBall hr h1) (Set.mem_iInter.mp hmem j₀)


section ThreeD

variable {ι : Type*} [Fintype ι]

theorem inv_two_div_pi_pow_six : ((2 / π) ^ (2 * 3))⁻¹ = (π / 2) ^ 6 := by
  rw [inv_two_div_pi_pow]

/-- **Explicit norm of the hat-class left inverse:** `‖K_V‖ ≤ √|ι| (π/2)⁶`. -/
theorem norm_visibleLeftInverse_hatClass_le {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) :
    ‖visibleLeftInverse Y hY (hatClass hh n) (by positivity)
        (visibleOn_hatClass hh hn Y hY hQ)‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 6 := by
  have h := norm_visibleLeftInverse_le Y hY (hatClass hh n) (by positivity)
    (visibleOn_hatClass hh hn Y hY hQ)
  rwa [inv_two_div_pi_pow_six] at h

/-- **Closed-form recovery on a hat class, explicit threshold.** -/
theorem closedForm_hatClass (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hsupp : ∀ k, hatSupport h (n k) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) (η : hatClass hh n)
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * π)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 6) / 2) :
    HasSum
      ((visibleHelmholtz3DSystem k θ hX Y hY hR hXsub
          (hatClass_le_supportedL2 hh n hX hsupp)).invBornTerm
        (visibleLeftInverse Y hY (hatClass hh n) (by positivity)
          (visibleOn_hatClass hh hn Y hY hQ))
        ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
          (modelInclusion (hatClass_le_supportedL2 hh n hX hsupp) η)))
      η := by
  have hη' : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * π)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / π) ^ (2 * 3))⁻¹) / 2 := by
    rwa [inv_two_div_pi_pow_six]
  exact multiAngle_helmholtz3D_closedForm_of_visibleOn k θ hX Y hY hR hXsub
    (hatClass_le_supportedL2 hh n hX hsupp) (by positivity)
    (visibleOn_hatClass hh hn Y hY hQ) hη'

/-- **MASTER THEOREM ON A HAT CLASS, EXPLICIT MARGIN.** For continuous piecewise-multilinear
contrasts with nodes on any finite set of distinct points of a cubic mesh of side `h`, supported
in `X`, and an aperture whose observed band contains the Nyquist cube of the mesh, the four-pillar
conclusion of the master theorem holds with visibility margin `(2/π)⁶` for every contrast below
the explicit threshold `k_max² √(R/2π) ‖η‖ < (ρ/4) sharpDataRadius (√|ι| (π/2)⁶)`. -/
theorem master_theorem_hatClass (ν : ℝ) (hν : 0 < ν) (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    (hX3sub : X3 ⊆ closedBall (0 : R3) R3_rad) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hsupp : ∀ k, hatSupport h (n k) ⊆ X3)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η_weak : hatClass hh n}
    (hη_weak : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * π)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 6))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c δb : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hαs : 0 < α_s) (hc : 0 < c) (hδb : 0 < δb) :
    VisibleMasterConclusion ν M B α_s k θ hX3 Y hY hR3 hX3sub
      (hatClass_le_supportedL2 hh n hX3 hsupp) (by positivity)
      (visibleOn_hatClass hh hn Y hY hQ) ρ η_weak hRL3 hd hXd hRd hXdsub hRLd k₀ δb := by
  have hη' : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * π)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / π) ^ (2 * 3))⁻¹) := by
    rwa [inv_two_div_pi_pow_six]
  exact master_theorem_of_visibleOn ν hν k θ hθ hX3 Y hY hR3 hX3sub
    (hatClass_le_supportedL2 hh n hX3 hsupp) (by positivity)
    (visibleOn_hatClass hh hn Y hY hQ) hρ0 hρ1 hη' hRL3 hd hXd hRd hXdsub hRLd hk₀ hM hB hαs
    hc hδb

/-- **Ewald aperture form.** One view observing its Ewald ball and a mesh of at least `√3/4`
wavelengths give margin `(2/π)⁶ = 64/π⁶` on every hat class of the mesh. -/
theorem visibleOn_hatClass_of_ewald (k : ι → ℝ) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {j₀ : ι}
    (hball : closedBall (0 : R3) (|k j₀| / π) ⊆ (Y j₀)ᶜ)
    (hmesh : Real.sqrt 3 / (2 * h) ≤ |k j₀| / π) :
    VisibleOn Y hY (hatClass hh n) ((2 / π) ^ (2 * 3)) :=
  visibleOn_hatClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball

end ThreeD

end MathlibExt.Analysis.Scattering.HatVisibilityMargin
