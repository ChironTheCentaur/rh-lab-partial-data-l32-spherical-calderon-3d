/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem

/-!
# An explicit visibility margin for voxel model classes

`FiniteDimVisibleModelClass.exists_visibleOn_of_finiteDimensional` shows that every
finite-dimensional model class of compactly supported contrasts is visible through a band with
interior, `c ‖η‖ ≤ ‖P_{(jointMask Y)ᶜ} η‖`, with some `c > 0` obtained by compactness. This file
computes the margin for the basic finite-element class: piecewise-constant contrasts on a cubic
mesh of side `h` (voxels).

If the observed band contains the **Nyquist cube** `[-1/(2h), 1/(2h)]ᵈ` of the mesh, then every
voxel contrast `η = ∑ₖ aₖ 1_{voxel h (n k)}`, for any finite set of distinct mesh cells, satisfies

  `(2/π)ᵈ ‖η‖ ≤ ‖P_{(jointMask Y)ᶜ} η‖`.

The margin depends on the dimension only: not on the number of cells, the support radius, the
wavenumber or the mesh size. The wavenumber enters only through the condition that the observed
band contains the Nyquist cube (for an Ewald aperture with `closedBall 0 (|k|/π)` observed, this is
`√d/(2h) ≤ |k|/π`, a mesh no finer than `(√d/4)` wavelengths).

Proof: `𝓕 η = (∏ᵢ sinc) · T` with `T(ξ) = ∑ₖ aₖ e(-⟪h nₖ, ξ⟫)` a lattice exponential sum; on the
Nyquist cube each sinc factor `∫_{-h/2}^{h/2} e(-x t) dx = sin(πht)/(πt)` is at least `2h/π`
(Jordan's inequality), and the exponentials are orthogonal there, `∫_Q |T|² = h⁻ᵈ ∑ |aₖ|²`, while
`‖η‖² = hᵈ ∑ |aₖ|²`.

* `two_div_pi_mul_le_norm_boxFT`, `integral_fourierChar_int_mul`: the one-dimensional facts.
* `fourier_voxel`, `fourier_voxelFun`: Fourier transform of a voxel and of a voxel contrast.
* `setIntegral_nyquistCube_norm_latticeSum_sq`: Parseval for lattice sums on the Nyquist cube.
* `norm_voxelL2_sq`, `le_norm_spectralProj_voxelL2_sq`: the two energies.
* `visibleOn_voxelClass`: **the explicit margin** `(2/π)ᵈ`.
* `visibleOn_voxelClass_of_closedBall`: the same from an observed ball of radius `√d/(2h)`.
* `norm_visibleLeftInverse_voxelClass_le`, `closedForm_voxelClass`, `master_theorem_voxelClass`:
  the margin fed into the Born branch and into `master_theorem_of_visibleOn`, with the explicit
  threshold `sharpDataRadius (√|ι| (π/2)³)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

open MeasureTheory FourierTransform Metric Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem

/-! ### Section 1: One-dimensional facts -/

section OneDim

/-- `∫_{-h/2}^{h/2} e(-x t) dx`, the 1D Fourier transform of a centred interval of length `h`. -/
def boxFT (h t : ℝ) : ℂ := ∫ x in (-(h / 2))..(h / 2), (𝐞 (-(x * t)) : ℂ)

theorem fourierChar_neg_mul (x t : ℝ) :
    (𝐞 (-(x * t)) : ℂ) = Complex.exp ((-(2 * π * t) * Complex.I) * x) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem boxFT_zero (h : ℝ) : boxFT h 0 = h := by
  simp [boxFT]

theorem boxFT_of_ne (h : ℝ) {t : ℝ} (ht : t ≠ 0) :
    boxFT h t = ((Real.sin (π * h * t) / (π * t) : ℝ) : ℂ) := by
  have hc : (-(2 * π * t) * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, ht]
  unfold boxFT
  simp_rw [fourierChar_neg_mul]
  rw [integral_exp_mul_complex hc]
  have e1 : (-(2 * π * t) * Complex.I : ℂ) * ((h / 2 : ℝ) : ℂ) =
      ((-(π * h * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (-(2 * π * t) * Complex.I : ℂ) * ((-(h / 2) : ℝ) : ℂ) =
      ((π * h * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hpt : (π : ℂ) * t ≠ 0 := by simp [Real.pi_ne_zero, ht]
  field_simp
  push_cast
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem norm_boxFT_of_ne (h : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖boxFT h t‖ = |Real.sin (π * h * t)| / (π * |t|) := by
  rw [boxFT_of_ne h ht, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos Real.pi_pos]

/-- **Sinc lower bound on the Nyquist interval.** For `|t| ≤ 1/(2h)`,
`‖∫_{-h/2}^{h/2} e(-x t) dx‖ ≥ 2h/π`. -/
theorem two_div_pi_mul_le_norm_boxFT {h t : ℝ} (hh : 0 < h) (ht : |t| ≤ 1 / (2 * h)) :
    2 / π * h ≤ ‖boxFT h t‖ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [boxFT_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    have : 2 / π ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
    nlinarith
  · rw [norm_boxFT_of_ne h ht0]
    set s := |t| with hs
    have hs0 : 0 < s := abs_pos.mpr ht0
    have hy0 : 0 ≤ π * h * s := by positivity
    have hy1 : π * h * s ≤ π / 2 := by
      have h1 : h * s ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left ht hh.le
        rwa [show h * (1 / (2 * h)) = 1 / 2 by field_simp] at this
      nlinarith [Real.pi_pos]
    have hsin : 2 / π * (π * h * s) ≤ Real.sin (π * h * s) := Real.mul_le_sin hy0 hy1
    have habs : |Real.sin (π * h * t)| = Real.sin (π * h * s) := by
      have hnn : 0 ≤ Real.sin (π * h * s) := le_trans (by positivity) hsin
      rcases abs_cases t with ⟨he, _⟩ | ⟨he, _⟩
      · rw [hs, he] at hnn ⊢
        exact abs_of_nonneg hnn
      · rw [hs, he] at hnn ⊢
        rw [show π * h * -t = -(π * h * t) by ring, Real.sin_neg] at hnn ⊢
        exact abs_of_nonpos (by linarith)
    rw [habs, le_div_iff₀ (by positivity)]
    have : 2 / π * h * (π * s) = 2 / π * (π * h * s) := by ring
    linarith

/-- **Orthogonality of lattice exponentials on the Nyquist interval.** -/
theorem integral_fourierChar_int_mul {h : ℝ} (hh : 0 < h) (k : ℤ) :
    ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), (𝐞 (h * k * t) : ℂ) =
      if k = 0 then ((1 / h : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one,
      intervalIntegral.integral_const]
    rw [Complex.real_smul, mul_one]
    push_cast
    field_simp
    ring
  · have hc : ((2 * π * h * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      have : (2 * π * h * k : ℝ) ≠ 0 := by
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        have := Real.pi_pos
        positivity
      simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, or_false]
      exact_mod_cast this
    have hrw : ∀ t : ℝ, (𝐞 (h * k * t) : ℂ) =
        Complex.exp ((((2 * π * h * k : ℝ) : ℂ) * Complex.I) * t) := by
      intro t
      rw [Real.fourierChar_apply]
      congr 1
      push_cast
      ring
    simp_rw [hrw]
    rw [integral_exp_mul_complex hc]
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have e1 : ((2 * π * h * k : ℝ) : ℂ) * Complex.I * ((1 / (2 * h) : ℝ) : ℂ) =
        ((k * π : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp
    have e2 : ((2 * π * h * k : ℝ) : ℂ) * Complex.I * ((-(1 / (2 * h)) : ℝ) : ℂ) =
        ((-(k * π) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.sin_int_mul_pi]
    simp

/-- Translation of the 1D box transform. -/
theorem integral_Ico_fourierChar (c h t : ℝ) (hh : 0 ≤ h) :
    ∫ x in Ico (c - h / 2) (c + h / 2), (𝐞 (-(x * t)) : ℂ) = (𝐞 (-(c * t)) : ℂ) * boxFT h t := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∀ x : ℝ, (𝐞 (-(x * t)) : ℂ) = (𝐞 (-(c * t)) : ℂ) * (𝐞 (-((x - c) * t)) : ℂ) := by
    intro x
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [intervalIntegral.integral_congr (fun x _ => h1 x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => (𝐞 (-(y * t)) : ℂ)) c]
  unfold boxFT
  congr 2 <;> ring

theorem coe_fourierChar_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) :
    (𝐞 (∑ i ∈ s, a i) : ℂ) = ∏ i ∈ s, (𝐞 (a i) : ℂ) := by
  simp only [Real.fourierChar_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

end OneDim

/-! ### Section 2: Voxels, the Nyquist cube, and their Fourier transforms -/

section Voxel

variable {d : ℕ}

/-- **Fubini on `EuclideanSpace`.** -/
theorem integral_euclidean_prod (g : Fin d → ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ∏ i, g i (x i) = ∏ i, ∫ t, g i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact integral_fintype_prod_volume_eq_prod g

theorem indicator_setOf_forall_prod (A : Fin d → Set ℝ) (g : Fin d → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i}.indicator (fun y => ∏ i, g i (y i)) x =
      ∏ i, (A i).indicator (g i) (x i) := by
  by_cases hx : ∀ i, x i ∈ A i
  · rw [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} from hx)]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) _).symm
  · rw [Set.indicator_of_notMem (show x ∉ {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} from hx)]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

theorem measurableSet_setOf_forall {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} := by
  have : {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ A i} =
      ⋂ i, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹' A i := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable (hA i)

theorem volume_setOf_forall_Ico (a b : Fin d → ℝ) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ico (a i) (b i)} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_setOf_forall fun i => measurableSet_Ico).nullMeasurableSet]
  have : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ico (a i) (b i)} =
      Set.pi univ fun i => Ico (a i) (b i) := by
    ext y; simp
  rw [this, Real.volume_pi_Ico]

/-- Lattice point `h n`. -/
def latticePt (h : ℝ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => h * n i

/-- The voxel of side `h` centred at `h n`. -/
def voxel (h : ℝ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ico (h * n i - h / 2) (h * n i + h / 2)}

/-- The Nyquist cube `[-1/(2h), 1/(2h)]ᵈ` of the mesh `h`. -/
def nyquistCube (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, ξ i ∈ Icc (-(1 / (2 * h))) (1 / (2 * h))}

theorem measurableSet_voxel (h : ℝ) (n : Fin d → ℤ) : MeasurableSet (voxel h n) :=
  measurableSet_setOf_forall fun _ => measurableSet_Ico

theorem measurableSet_nyquistCube (h : ℝ) : MeasurableSet (nyquistCube (d := d) h) :=
  measurableSet_setOf_forall fun _ => measurableSet_Icc

theorem volume_voxel {h : ℝ} (hh : 0 ≤ h) (n : Fin d → ℤ) :
    volume (voxel h n) = ENNReal.ofReal (h ^ d) := by
  rw [voxel, volume_setOf_forall_Ico]
  simp only [show ∀ i : Fin d, h * n i + h / 2 - (h * n i - h / 2) = h from fun i => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh]

theorem inner_latticePt (h : ℝ) (n : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪latticePt h n, ξ⟫ = ∑ i, h * n i * ξ i := by
  simp [latticePt, PiLp.inner_apply, mul_comm]

/-- **Fourier transform of a voxel.** -/
theorem fourier_voxel {h : ℝ} (hh : 0 ≤ h) (n : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((voxel h n).indicator fun _ => (1 : ℂ)) ξ =
      (𝐞 (-⟪latticePt h n, ξ⟫) : ℂ) * ∏ i, boxFT h (ξ i) := by
  rw [Real.fourier_eq]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (𝐞 (-⟪x, ξ⟫)) • (voxel h n).indicator (fun _ => (1 : ℂ)) x =
        ∏ i, (Ico (h * n i - h / 2) (h * n i + h / 2)).indicator
          (fun s => (𝐞 (-(s * ξ i)) : ℂ)) (x i) := by
    intro x
    rw [← indicator_setOf_forall_prod]
    change _ = (voxel h n).indicator _ x
    by_cases hx : x ∈ voxel h n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, mul_one,
        ← coe_fourierChar_sum, Finset.sum_neg_distrib]
      simp [PiLp.inner_apply, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  simp_rw [hpt]
  rw [integral_euclidean_prod]
  simp_rw [integral_indicator measurableSet_Ico]
  simp_rw [fun i => integral_Ico_fourierChar (h * n i) h (ξ i) hh]
  rw [Finset.prod_mul_distrib, inner_latticePt, ← Finset.sum_neg_distrib, coe_fourierChar_sum]

theorem volume_nyquistCube_lt_top (h : ℝ) : volume (nyquistCube (d := d) h) < ⊤ := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_nyquistCube h).nullMeasurableSet]
  have : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' nyquistCube h =
      Icc (fun _ => -(1 / (2 * h))) (fun _ => 1 / (2 * h)) := by
    ext y; simp [nyquistCube, Set.mem_Icc, Pi.le_def, forall_and]
  rw [this, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

/-- **Gram entries on the Nyquist cube.** -/
theorem setIntegral_nyquistCube_prod {h : ℝ} (hh : 0 < h) (m : Fin d → ℤ) :
    ∫ ξ in nyquistCube h, ∏ i, (𝐞 (h * m i * ξ i) : ℂ) =
      if m = 0 then (((1 / h) ^ d : ℝ) : ℂ) else 0 := by
  rw [← integral_indicator (measurableSet_nyquistCube h)]
  have hind : (nyquistCube h).indicator (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ∏ i, (𝐞 (h * m i * ξ i) : ℂ)) = fun ξ =>
        ∏ i, (Icc (-(1 / (2 * h))) (1 / (2 * h))).indicator (fun t => (𝐞 (h * m i * t) : ℂ))
          (ξ i) :=
    funext fun ξ => indicator_setOf_forall_prod (fun _ => Icc (-(1 / (2 * h))) (1 / (2 * h)))
      (fun i t => (𝐞 (h * m i * t) : ℂ)) ξ
  rw [hind, integral_euclidean_prod]
  simp_rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -(1 / (2 * h)) ≤ 1 / (2 * h) by
      have : 0 < 1 / (2 * h) := by positivity
      linarith),
    integral_fourierChar_int_mul hh]
  split_ifs with hm
  · subst hm
    simp
  · have : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (funext hcon)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun h => absurd h hi))

theorem conj_fourierChar (x : ℝ) : (starRingEnd ℂ) (𝐞 x : ℂ) = (𝐞 (-x) : ℂ) := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- The lattice exponential sum `T(ξ) = ∑ₖ aₖ e(-⟪h nₖ, ξ⟫)`. -/
def latticeSum {κ : Type*} [Fintype κ] (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, a k * (𝐞 (-⟪latticePt h (n k), ξ⟫) : ℂ)

theorem continuous_latticeSum {κ : Type*} [Fintype κ] (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Continuous (latticeSum h n a) := by
  unfold latticeSum
  fun_prop

/-- **Parseval for lattice sums on the Nyquist cube.** -/
theorem setIntegral_nyquistCube_norm_latticeSum_sq {κ : Type*} [Fintype κ] {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (a : κ → ℂ) :
    ∫ ξ in nyquistCube h, ‖latticeSum h n a ξ‖ ^ 2 = (1 / h) ^ d * ∑ k, ‖a k‖ ^ 2 := by
  have hfin := volume_nyquistCube_lt_top (d := d) h
  have hint : ∀ k l : κ, IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) =>
      a k * (starRingEnd ℂ) (a l) *
        ∏ i, (𝐞 (h * ((n l i - n k i : ℤ) : ℝ) * ξ i) : ℂ)) (nyquistCube h) volume := by
    intro k l
    refine Measure.integrableOn_of_bounded (M := ‖a k * (starRingEnd ℂ) (a l)‖) hfin.ne ?_
      (ae_of_all _ fun ξ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Complex.norm_prod]
      simp
  have hpt : ∀ ξ, ((‖latticeSum h n a ξ‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, a k * (starRingEnd ℂ) (a l) *
      ∏ i, (𝐞 (h * ((n l i - n k i : ℤ) : ℝ) * ξ i) : ℂ) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', latticeSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, conj_fourierChar, neg_neg, ← coe_fourierChar_sum]
    have : (𝐞 (-⟪latticePt h (n k), ξ⟫) : ℂ) * (𝐞 ⟪latticePt h (n l), ξ⟫ : ℂ) =
        (𝐞 (∑ i, h * ((n l i - n k i : ℤ) : ℝ) * ξ i) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_latticePt, inner_latticePt,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 3
      funext i
      push_cast
      ring
    rw [← this]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  simp_rw [integral_finsetSum _ fun l _ => hint _ l, integral_const_mul,
    setIntegral_nyquistCube_prod hh]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [sub_self, Complex.mul_conj']
    have h0 : (fun _ : Fin d => (0 : ℤ)) = 0 := rfl
    simp only [h0, ↓reduceIte]
    ring
  · intro l _ hlk
    have : (fun i => n l i - n k i) ≠ 0 := by
      intro h0
      apply hlk
      apply hn
      funext i
      have := congrFun h0 i
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact this
    simp [this]
  · simp

end Voxel

/-! ### Section 3: Voxel contrasts -/

section VoxelFun

variable {d : ℕ}

variable {κ : Type*} [Fintype κ]

/-- A voxel contrast `∑ₖ aₖ 1_{voxel h (n k)}`. -/
def voxelFun (h : ℝ) (n : κ → Fin d → ℤ) (a : κ → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, a k * (voxel h (n k)).indicator (fun _ => (1 : ℂ)) x

theorem disjoint_voxel {h : ℝ} (hh : 0 < h) {m m' : Fin d → ℤ} (hne : m ≠ m') :
    Disjoint (voxel h m) (voxel h m') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ m' i := by
    by_contra hcon
    push Not at hcon
    exact hne (funext hcon)
  have h1 := hx i
  have h2 := hx' i
  simp only [Set.mem_Ico] at h1 h2
  have hlt : |(m i : ℝ) - m' i| < 1 := by
    rw [abs_lt]
    constructor
    · have : h * ((m i : ℝ) - m' i) > -h := by nlinarith
      nlinarith
    · have : h * ((m i : ℝ) - m' i) < h := by nlinarith
      nlinarith
  have hz : ((m i - m' i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hi
  have hge : (1 : ℝ) ≤ |((m i - m' i : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  push_cast at hge
  linarith

theorem voxelFun_of_mem {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) {x : EuclideanSpace ℝ (Fin d)} {k : κ} (hx : x ∈ voxel h (n k)) :
    voxelFun h n a x = a k := by
  unfold voxelFun
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem hx, mul_one]
  · intro l _ hlk
    have hx' : x ∉ voxel h (n l) := fun hxl =>
      Set.disjoint_left.mp (disjoint_voxel hh (hn.ne hlk)) hxl hx
    rw [Set.indicator_of_notMem hx', mul_zero]
  · simp

theorem norm_voxelFun_sq {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖voxelFun h n a x‖ ^ 2 = ∑ k, (voxel h (n k)).indicator (fun _ => ‖a k‖ ^ 2) x := by
  by_cases hx : ∃ k, x ∈ voxel h (n k)
  · obtain ⟨k, hk⟩ := hx
    rw [voxelFun_of_mem hh hn a hk, Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem hk]
    · intro l _ hlk
      have hx' : x ∉ voxel h (n l) := fun hxl =>
        Set.disjoint_left.mp (disjoint_voxel hh (hn.ne hlk)) hxl hk
      rw [Set.indicator_of_notMem hx']
    · simp
  · push Not at hx
    have h0 : voxelFun h n a x = 0 := by
      unfold voxelFun
      exact Finset.sum_eq_zero fun k _ => by rw [Set.indicator_of_notMem (hx k), mul_zero]
    rw [h0, norm_zero, Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (hx k) _]
    norm_num

theorem integrable_voxel_indicator {h : ℝ} (hh : 0 ≤ h) (m : Fin d → ℤ) (c : ℂ) :
    Integrable ((voxel h m).indicator fun _ => c) volume := by
  rw [integrable_indicator_iff (measurableSet_voxel h m)]
  exact integrableOn_const (by rw [volume_voxel hh]; exact ENNReal.ofReal_ne_top)

theorem integrable_voxelFun {h : ℝ} (hh : 0 ≤ h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    Integrable (voxelFun h n a) volume := by
  unfold voxelFun
  refine integrable_finsetSum _ fun k _ => ?_
  have : (fun x => a k * (voxel h (n k)).indicator (fun _ => (1 : ℂ)) x) =
      (voxel h (n k)).indicator fun _ => a k := by
    funext x
    by_cases hx : x ∈ voxel h (n k) <;> simp [hx]
  rw [this]
  exact integrable_voxel_indicator hh _ _

theorem memLp_voxelFun {h : ℝ} (hh : 0 ≤ h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    MemLp (voxelFun h n a) 2 volume := by
  unfold voxelFun
  refine memLp_finsetSum _ fun k _ => ?_
  have : (fun x => a k * (voxel h (n k)).indicator (fun _ => (1 : ℂ)) x) =
      (voxel h (n k)).indicator fun _ => a k := by
    funext x
    by_cases hx : x ∈ voxel h (n k) <;> simp [hx]
  rw [this]
  exact memLp_indicator_const 2 (measurableSet_voxel h _).nullMeasurableSet _
    (Or.inr (by rw [volume_voxel hh]; exact ENNReal.ofReal_ne_top))

theorem integral_norm_voxelFun_sq {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ}
    (hn : Function.Injective n) (a : κ → ℂ) :
    ∫ x, ‖voxelFun h n a x‖ ^ 2 = h ^ d * ∑ k, ‖a k‖ ^ 2 := by
  simp_rw [norm_voxelFun_sq hh hn a]
  rw [integral_finsetSum _ fun k _ => ?_]
  · simp_rw [integral_indicator (measurableSet_voxel h _), setIntegral_const, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.real, volume_voxel hh.le, ENNReal.toReal_ofReal (by positivity)]
  · rw [integrable_indicator_iff (measurableSet_voxel h _)]
    exact integrableOn_const (by rw [volume_voxel hh.le]; exact ENNReal.ofReal_ne_top)

/-- **Fourier transform of a voxel contrast** = (product of sincs) × lattice sum. -/
theorem fourier_voxelFun {h : ℝ} (hh : 0 ≤ h) (n : κ → Fin d → ℤ) (a : κ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (voxelFun h n a) ξ = (∏ i, boxFT h (ξ i)) * latticeSum h n a ξ := by
  have hlin : 𝓕 (voxelFun h n a) ξ =
      ∑ k, a k * 𝓕 ((voxel h (n k)).indicator fun _ => (1 : ℂ)) ξ := by
    simp only [Real.fourier_eq, voxelFun, Finset.smul_sum]
    rw [integral_finsetSum _ fun k _ => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      ring
    · have : Integrable ((voxel h (n k)).indicator
          (fun x => a k * (𝐞 (-⟪x, ξ⟫) : ℂ))) volume := by
        rw [integrable_indicator_iff (measurableSet_voxel h _)]
        refine Measure.integrableOn_of_bounded (M := ‖a k‖)
          (by rw [volume_voxel hh]; exact ENNReal.ofReal_ne_top) ?_ (ae_of_all _ fun x => ?_)
        · exact Continuous.aestronglyMeasurable (by fun_prop)
        · simp
      refine this.congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ voxel h (n k) <;> simp [hx, Circle.smul_def, mul_comm]
  rw [hlin, latticeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_voxel hh]
  ring

theorem norm_prod_boxFT_ge {h : ℝ} (hh : 0 < h) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ nyquistCube h) : (2 / π * h) ^ d ≤ ‖∏ i, boxFT h (ξ i)‖ := by
  rw [norm_prod]
  rw [show (2 / π * h) ^ d = ∏ _i : Fin d, (2 / π * h) by simp]
  gcongr with i _
  exact two_div_pi_mul_le_norm_boxFT hh (abs_le.mpr (hξ i))

/-- **Spectral energy of a voxel contrast on the Nyquist cube.** -/
theorem le_setIntegral_nyquistCube_norm_fourier_voxelFun_sq {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (a : κ → ℂ) :
    (2 / π) ^ (2 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2) ≤
      ∫ ξ in nyquistCube h, ‖𝓕 (voxelFun h n a) ξ‖ ^ 2 := by
  have hfin := volume_nyquistCube_lt_top (d := d) h
  have hT := setIntegral_nyquistCube_norm_latticeSum_sq hh hn a
  have hTint : IntegrableOn (fun ξ => ‖latticeSum h n a ξ‖ ^ 2) (nyquistCube h) volume := by
    refine Measure.integrableOn_of_bounded (M := (∑ k, ‖a k‖) ^ 2) hfin.ne
      ((continuous_latticeSum h n a).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    unfold latticeSum
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    simp
  have hFint : IntegrableOn (fun ξ => ‖𝓕 (voxelFun h n a) ξ‖ ^ 2) (nyquistCube h) volume := by
    have hc : Continuous (𝓕 (voxelFun h n a)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) (integrable_voxelFun hh.le n a)
    refine Measure.integrableOn_of_bounded (M := (∫ x, ‖voxelFun h n a x‖) ^ 2) hfin.ne
      (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact Real.norm_fourier_le_integral_norm _ _
  calc (2 / π) ^ (2 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2)
      = (2 / π * h) ^ (2 * d) * ∫ ξ in nyquistCube h, ‖latticeSum h n a ξ‖ ^ 2 := by
        rw [hT, mul_pow, pow_mul, pow_mul, one_div, inv_pow]
        field_simp
        ring
    _ = ∫ ξ in nyquistCube h, (2 / π * h) ^ (2 * d) * ‖latticeSum h n a ξ‖ ^ 2 :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ ξ in nyquistCube h, ‖𝓕 (voxelFun h n a) ξ‖ ^ 2 := by
        refine setIntegral_mono_on (hTint.const_mul _) hFint (measurableSet_nyquistCube h)
          fun ξ hξ => ?_
        have h1 := norm_prod_boxFT_ge hh hξ
        have h0 : 0 ≤ (2 / π * h) ^ d := by positivity
        have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2)
          (sq_nonneg ‖latticeSum h n a ξ‖)
        rw [fourier_voxelFun hh.le, norm_mul]
        calc (2 / π * h) ^ (2 * d) * ‖latticeSum h n a ξ‖ ^ 2
            = ((2 / π * h) ^ d) ^ 2 * ‖latticeSum h n a ξ‖ ^ 2 := by ring
          _ ≤ ‖∏ i, boxFT h (ξ i)‖ ^ 2 * ‖latticeSum h n a ξ‖ ^ 2 := h2
          _ = (‖∏ i, boxFT h (ξ i)‖ * ‖latticeSum h n a ξ‖) ^ 2 := by ring

end VoxelFun

/-! ### Section 4: The explicit margin on `L²` -/

section Margin

variable {d : ℕ} {κ : Type*} [Fintype κ]

theorem norm_sq_eq_integral (g : L2R d) :
    ‖g‖ ^ 2 = ∫ x, ‖(g : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g, L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  have key : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      RCLike.re (∫ x, ((‖f x‖ : ℂ)) ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    intro f
    have : (fun x => ((‖f x‖ : ℂ)) ^ 2) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      push_cast
      rfl
    rw [this, integral_complex_ofReal]
    rfl
  exact key _

theorem norm_spatialProj_sq (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : MeasurableSet Q)
    (g : L2R d) :
    ‖spatialProj Q hQ g‖ ^ 2 = ∫ x in Q, ‖(g : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  rw [norm_sq_eq_integral, ← integral_indicator hQ]
  refine integral_congr_ae ((spatialProj_coeFn Q hQ g).mono fun x hx => ?_)
  simp only [hx]
  by_cases hxQ : x ∈ Q <;> simp [hxQ]

/-- A smaller band sees less: `‖P_Q 𝓕 g‖ ≤ ‖P_Ω g‖` for `Q ⊆ Ω`. -/
theorem norm_spatialProj_fourier_le_norm_spectralProj {Q Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) (hΩ : MeasurableSet Ω) (hQΩ : Q ⊆ Ω) (g : L2R d) :
    ‖spatialProj Q hQ (𝓕 g)‖ ≤ ‖spectralProj Ω hΩ g‖ := by
  have hcomp : spatialProj Q hQ (𝓕 g) = spatialProj Q hQ (spatialProj Ω hΩ (𝓕 g)) := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn Q hQ (𝓕 g),
      spatialProj_coeFn Q hQ (spatialProj Ω hΩ (𝓕 g)), spatialProj_coeFn Ω hΩ (𝓕 g)]
      with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, Set.indicator_of_mem (hQΩ hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  calc ‖spatialProj Q hQ (𝓕 g)‖
      = ‖spatialProj Q hQ (spatialProj Ω hΩ (𝓕 g))‖ := by rw [← hcomp]
    _ ≤ ‖spatialProj Q hQ‖ * ‖spatialProj Ω hΩ (𝓕 g)‖ := (spatialProj Q hQ).le_opNorm _
    _ ≤ 1 * ‖spatialProj Ω hΩ (𝓕 g)‖ :=
        mul_le_mul_of_nonneg_right (norm_spatialProj_le_one Q hQ) (norm_nonneg _)
    _ = ‖𝓕 (spectralProj Ω hΩ g)‖ := by rw [one_mul, fourier_spectralProj]
    _ = ‖spectralProj Ω hΩ g‖ := Lp.norm_fourier_eq _

/-- A voxel contrast as an element of `L²`. -/
def voxelL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) : L2R d :=
  (memLp_voxelFun hh.le n a).toLp (voxelFun h n a)

theorem coeFn_voxelL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) (a : κ → ℂ) :
    (voxelL2 hh n a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] voxelFun h n a :=
  (memLp_voxelFun hh.le n a).coeFn_toLp

/-- **Energy of a voxel contrast:** `‖η‖² = hᵈ ∑ₖ |aₖ|²`. -/
theorem norm_voxelL2_sq {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ} (hn : Function.Injective n)
    (a : κ → ℂ) : ‖voxelL2 hh n a‖ ^ 2 = h ^ d * ∑ k, ‖a k‖ ^ 2 := by
  rw [norm_sq_eq_integral, ← integral_norm_voxelFun_sq hh hn a]
  exact integral_congr_ae ((coeFn_voxelL2 hh n a).mono fun x hx => by simp only [hx])

/-- **Observed energy of a voxel contrast:** at least `(2/π)^{2d} hᵈ ∑ₖ |aₖ|²` as soon as the band
contains the Nyquist cube. -/
theorem le_norm_spectralProj_voxelL2_sq {h : ℝ} (hh : 0 < h) {n : κ → Fin d → ℤ}
    (hn : Function.Injective n) (a : κ → ℂ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hQΩ : nyquistCube h ⊆ Ω) :
    (2 / π) ^ (2 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2) ≤ ‖spectralProj Ω hΩ (voxelL2 hh n a)‖ ^ 2 := by
  have hF : 𝓕 (voxelFun h n a) =ᵐ[volume] ((𝓕 (voxelL2 hh n a) : L2R d) :
      EuclideanSpace ℝ (Fin d) → ℂ) :=
    fourier_ae_eq_L2_Rd (integrable_voxelFun hh.le n a) (memLp_voxelFun hh.le n a)
  have h1 : ∫ ξ in nyquistCube h, ‖𝓕 (voxelFun h n a) ξ‖ ^ 2 =
      ‖spatialProj (nyquistCube h) (measurableSet_nyquistCube h) (𝓕 (voxelL2 hh n a))‖ ^ 2 := by
    rw [norm_spatialProj_sq]
    exact integral_congr_ae (ae_restrict_of_ae (hF.mono fun ξ hξ => by simp only [hξ]))
  calc (2 / π) ^ (2 * d) * (h ^ d * ∑ k, ‖a k‖ ^ 2)
      ≤ ∫ ξ in nyquistCube h, ‖𝓕 (voxelFun h n a) ξ‖ ^ 2 :=
        le_setIntegral_nyquistCube_norm_fourier_voxelFun_sq hh hn a
    _ = ‖spatialProj (nyquistCube h) (measurableSet_nyquistCube h) (𝓕 (voxelL2 hh n a))‖ ^ 2 :=
        h1
    _ ≤ ‖spectralProj Ω hΩ (voxelL2 hh n a)‖ ^ 2 := by
        gcongr
        exact norm_spatialProj_fourier_le_norm_spectralProj _ hΩ hQΩ _

/-- **Linear map from coefficients to voxel contrasts.** -/
def voxelMap {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) : (κ → ℂ) →ₗ[ℂ] L2R d where
  toFun := voxelL2 hh n
  map_add' a b := by
    apply Lp.ext
    filter_upwards [coeFn_voxelL2 hh n (a + b), coeFn_voxelL2 hh n a, coeFn_voxelL2 hh n b,
      Lp.coeFn_add (voxelL2 hh n a) (voxelL2 hh n b)] with x h1 h2 h3 h4
    rw [h4, h1, Pi.add_apply, h2, h3]
    simp only [voxelFun, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [coeFn_voxelL2 hh n (c • a), coeFn_voxelL2 hh n a,
      Lp.coeFn_smul c (voxelL2 hh n a)] with x h1 h2 h3
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2]
    simp only [voxelFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **The voxel model class** `span {1_{voxel h (n k)}}`: piecewise-constant contrasts on the
cells `n k` of the mesh of side `h`. -/
def voxelClass {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) : Submodule ℂ (L2R d) :=
  LinearMap.range (voxelMap hh n)

instance finiteDimensional_voxelClass {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ) :
    FiniteDimensional ℂ (voxelClass hh n) :=
  LinearMap.finiteDimensional_range _

theorem voxelClass_le_supportedL2 {h : ℝ} (hh : 0 < h) (n : κ → Fin d → ℤ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) (hsub : ∀ k, voxel h (n k) ⊆ X) :
    voxelClass hh n ≤ SupportedL2 X hX := by
  rintro η ⟨a, rfl⟩
  rw [mem_supportedL2_iff]
  apply Lp.ext
  change (spatialProj X hX (voxelL2 hh n a) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
    (voxelL2 hh n a : EuclideanSpace ℝ (Fin d) → ℂ)
  filter_upwards [spatialProj_coeFn X hX (voxelL2 hh n a), coeFn_voxelL2 hh n a] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2]
    symm
    exact Finset.sum_eq_zero fun k _ => by
      rw [Set.indicator_of_notMem (fun hk => hx (hsub k hk)), mul_zero]

/-- **EXPLICIT VISIBILITY MARGIN FOR VOXEL CLASSES.** If the observed band `(jointMask Y)ᶜ`
contains the Nyquist cube `[-1/(2h), 1/(2h)]ᵈ` of a mesh of side `h > 0`, then every
piecewise-constant contrast on any finite set of distinct cells of the mesh is visible with
margin `(2/π)ᵈ`. -/
theorem visibleOn_voxelClass {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (Y : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hY : ∀ j, MeasurableSet (Y j)) (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) :
    VisibleOn Y hY (voxelClass hh n) ((2 / π) ^ d) := by
  rintro ⟨η, a, rfl⟩
  change (2 / π) ^ d * ‖voxelL2 hh n a‖ ≤
    ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (voxelL2 hh n a)‖
  have h1 := le_norm_spectralProj_voxelL2_sq hh hn a (measurableSet_jointMask Y hY).compl hQ
  rw [← norm_voxelL2_sq hh hn a] at h1
  have h2 : ((2 / π) ^ d * ‖voxelL2 hh n a‖) ^ 2 ≤
      ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (voxelL2 hh n a)‖ ^ 2 := by
    calc ((2 / π) ^ d * ‖voxelL2 hh n a‖) ^ 2
        = (2 / π) ^ (2 * d) * ‖voxelL2 hh n a‖ ^ 2 := by ring
      _ ≤ _ := h1
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2

/-- The Nyquist cube lies in the closed ball of radius `√d / (2h)`. -/
theorem nyquistCube_subset_closedBall {h : ℝ} (hh : 0 < h) :
    nyquistCube (d := d) h ⊆ closedBall 0 (Real.sqrt d / (2 * h)) := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖ξ i‖ ^ 2 ≤ (Real.sqrt d / (2 * h)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin d, (1 / (2 * h)) ^ 2 := by
          gcongr with i
          rw [Real.norm_eq_abs]
          exact abs_le.mpr (hξ i)
      _ = d / (2 * h) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  calc Real.sqrt (∑ i, ‖ξ i‖ ^ 2) ≤ Real.sqrt ((Real.sqrt d / (2 * h)) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d / (2 * h) := Real.sqrt_sq (by positivity)

/-- **The margin from an observed ball.** If one view observes `closedBall 0 r` with
`√d/(2h) ≤ r`, every voxel class of mesh `h` is visible with margin `(2/π)ᵈ`. -/
theorem visibleOn_voxelClass_of_closedBall {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    {n : κ → Fin d → ℤ} (hn : Function.Injective n) (Y : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hY : ∀ j, MeasurableSet (Y j)) {j₀ : ι} {r : ℝ} (hr : Real.sqrt d / (2 * h) ≤ r)
    (hball : closedBall 0 r ⊆ (Y j₀)ᶜ) :
    VisibleOn Y hY (voxelClass hh n) ((2 / π) ^ d) := by
  refine visibleOn_voxelClass hh hn Y hY fun ξ hξ hmem => ?_
  have h1 := nyquistCube_subset_closedBall hh hξ
  exact hball (closedBall_subset_closedBall hr h1) (Set.mem_iInter.mp hmem j₀)

end Margin

/-! ### Section 5: The margin in the Born branch and the master theorem (three dimensions) -/

section ThreeD

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

theorem inv_two_div_pi_pow (d : ℕ) : ((2 / π) ^ d)⁻¹ = (π / 2) ^ d := by
  rw [← inv_pow, inv_div]

/-- **Explicit norm of the voxel left inverse:** `‖K_V‖ ≤ √|ι| (π/2)³`. -/
theorem norm_visibleLeftInverse_voxelClass_le {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) :
    ‖visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
        (visibleOn_voxelClass hh hn Y hY hQ)‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 3 := by
  have h := norm_visibleLeftInverse_le Y hY (voxelClass hh n) (by positivity)
    (visibleOn_voxelClass hh hn Y hY hQ)
  rwa [inv_two_div_pi_pow] at h

/-- **Closed-form recovery on a voxel class, explicit threshold.** Every voxel contrast `η`
with `k_max² √(R/2π) ‖η‖ < sharpDataRadius (√|ι| (π/2)³) / 2` is recovered exactly by the
preconditioned inverse Born series from the nonlinear multi-view data. -/
theorem closedForm_voxelClass (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ k, voxel h (n k) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) (η : voxelClass hh n)
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * π)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 3) / 2) :
    HasSum
      ((visibleHelmholtz3DSystem k θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox)).invBornTerm
        (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
          (visibleOn_voxelClass hh hn Y hY hQ))
        ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
          (modelInclusion (voxelClass_le_supportedL2 hh n hX hvox) η)))
      η := by
  have hη' : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * π)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / π) ^ 3)⁻¹) / 2 := by
    rwa [inv_two_div_pi_pow]
  exact multiAngle_helmholtz3D_closedForm_of_visibleOn k θ hX Y hY hR hXsub
    (voxelClass_le_supportedL2 hh n hX hvox) (by positivity)
    (visibleOn_voxelClass hh hn Y hY hQ) hη'

/-- **MASTER THEOREM ON A VOXEL CLASS, EXPLICIT MARGIN.** For piecewise-constant contrasts on any
finite set of distinct cells of a cubic mesh of side `h`, inside the support `X`, and an aperture
whose observed band contains the Nyquist cube of the mesh, the four-pillar conclusion of the
master theorem holds with visibility margin `(2/π)³` for every contrast below the explicit
threshold `k_max² √(R/2π) ‖η‖ < (ρ/4) sharpDataRadius (√|ι| (π/2)³)`. -/
theorem master_theorem_voxelClass (ν : ℝ) (hν : 0 < ν) (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    (hX3sub : X3 ⊆ closedBall (0 : R3) R3_rad) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ k, voxel h (n k) ⊆ X3)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η_weak : voxelClass hh n}
    (hη_weak : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * π)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (π / 2) ^ 3))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c δb : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hαs : 0 < α_s) (hc : 0 < c) (hδb : 0 < δb) :
    VisibleMasterConclusion ν M B α_s k θ hX3 Y hY hR3 hX3sub
      (voxelClass_le_supportedL2 hh n hX3 hvox) (by positivity)
      (visibleOn_voxelClass hh hn Y hY hQ) ρ η_weak hRL3 hd hXd hRd hXdsub hRLd k₀ δb := by
  have hη' : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * π)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / π) ^ 3)⁻¹) := by
    rwa [inv_two_div_pi_pow]
  exact master_theorem_of_visibleOn ν hν k θ hθ hX3 Y hY hR3 hX3sub
    (voxelClass_le_supportedL2 hh n hX3 hvox) (by positivity)
    (visibleOn_voxelClass hh hn Y hY hQ) hρ0 hρ1 hη' hRL3 hd hXd hRd hXdsub hRLd hk₀ hM hB hαs
    hc hδb

/-- **Ewald aperture form.** If one view observes its whole Ewald ball `closedBall 0 (|k j₀|/π)`
and the mesh is no finer than `√3 π / (2 |k j₀|)` (a mesh of at least `√3/4` wavelengths), every
voxel class of the mesh is visible with margin `(2/π)³ = 8/π³`. -/
theorem visibleOn_voxelClass_of_ewald (k : ι → ℝ) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {j₀ : ι}
    (hball : closedBall (0 : R3) (|k j₀| / π) ⊆ (Y j₀)ᶜ)
    (hmesh : Real.sqrt 3 / (2 * h) ≤ |k j₀| / π) :
    VisibleOn Y hY (voxelClass hh n) ((2 / π) ^ 3) :=
  visibleOn_voxelClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball

end ThreeD

end MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
