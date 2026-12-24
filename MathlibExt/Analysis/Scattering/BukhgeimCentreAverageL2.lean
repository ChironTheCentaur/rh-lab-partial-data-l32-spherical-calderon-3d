/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Bukhgeim centre average is an `L²` isometry (DT link 5, rung L2b-2)

For `f ∈ L¹ ∩ L²(ℝ²)` and `a > 0`, the scaled centre average
`a E_a f (z) = a ∫ f(z₀) e^{2π i a (x - x₀)(y - y₀)} dz₀` satisfies
`‖a E_a f‖_{L²} = ‖f‖_{L²}`. This is the isometry half of Blåsten–Imanuvilov–Yamamoto's
Lemma 3.3 (their operator is the convolution with `(2τ/π) e^{±iτ(z² + z̄²)}`).

* `centreAvg_eq_fourier`: `E_a f (x, y) = chirp(x, y) · 𝓕 (f · chirp) (a y + i a x)`, the
  Fourier transform on `ℂ` of `f · chirp` transported to `ℂ` (`chirpedOnC`).
* `integral_norm_sq_centreAvg`: the isometry, from Plancherel on `L¹ ∩ L²`
  (`FourierPlancherelL1L2.integral_norm_sq_fourier_eq`) and the scaling `w ↦ a w` on `ℂ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2

open MeasureTheory Real Filter Topology Complex
open scoped FourierTransform
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-- `f · chirp_a`, transported from `ℝ²` to `ℂ`. -/
def chirpedOnC (a : ℝ) (f : ℝ × ℝ → ℂ) (w : ℂ) : ℂ := f (w.re, w.im) * chirp a w.re w.im

/-- The swap-and-identify map `(x, y) ↦ y + i x` from `ℝ²` to `ℂ` is measure preserving. -/
def swapToC : ℝ × ℝ ≃ᵐ ℂ := MeasurableEquiv.prodComm.trans Complex.measurableEquivRealProd.symm

theorem swapToC_apply (z : ℝ × ℝ) : swapToC z = (z.2 : ℂ) + (z.1 : ℂ) * I := by
  apply Complex.ext <;> simp [swapToC, Complex.measurableEquivRealProd] <;> rfl

theorem measurePreserving_swapToC : MeasurePreserving swapToC volume volume := by
  refine MeasurePreserving.trans (μb := volume) ?_ Complex.volume_preserving_equiv_real_prod.symm
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem norm_chirpedOnC (a : ℝ) (f : ℝ × ℝ → ℂ) (w : ℂ) :
    ‖chirpedOnC a f w‖ = ‖f (w.re, w.im)‖ := by
  rw [chirpedOnC, norm_mul, norm_chirp, mul_one]

theorem integrable_chirpedOnC {a : ℝ} {f : ℝ × ℝ → ℂ} (hf : Integrable f) :
    Integrable (chirpedOnC a f) := by
  have h1 : Integrable (fun w : ℂ => f (Complex.measurableEquivRealProd w)) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).2 hf
  have hc : Continuous fun w : ℂ => chirp a w.re w.im := by unfold chirp; fun_prop
  refine (h1.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
    (Eventually.of_forall fun w => ?_)
  simp only [chirpedOnC]
  rw [mul_comm]; rfl

theorem memLp_two_chirpedOnC {a : ℝ} {f : ℝ × ℝ → ℂ} (hf : MemLp f 2) :
    MemLp (chirpedOnC a f) 2 := by
  have h1 : MemLp (fun w : ℂ => f (Complex.measurableEquivRealProd w)) 2 :=
    hf.comp_measurePreserving Complex.volume_preserving_equiv_real_prod
  have hc : Continuous fun w : ℂ => chirp a w.re w.im := by unfold chirp; fun_prop
  have hb : MemLp (fun w : ℂ => chirp a w.re w.im) ⊤ :=
    memLp_top_of_bound hc.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)
  exact (h1.mul hb : MemLp (fun w => f (Complex.measurableEquivRealProd w) *
    chirp a w.re w.im) 2)

/-- **The centre average is a twisted Fourier transform on `ℂ`.** -/
theorem centreAvg_eq_fourier (a : ℝ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    centreAvg a f z = chirp a z.1 z.2 * 𝓕 (chirpedOnC a f) ((a : ℂ) * swapToC z) := by
  have mp := Complex.volume_preserving_equiv_real_prod
  rw [centreAvg, ← mp.integral_comp' (fun z₀ => f z₀ * chirp a (z.1 - z₀.1) (z.2 - z₀.2)),
    Real.fourier_eq', ← integral_const_mul]
  congr 1; ext w
  have hin : inner ℝ w ((a : ℂ) * swapToC z) = a * (z.1 * w.im + w.re * z.2) := by
    rw [swapToC_apply, Complex.inner]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, conj_re,
      conj_im]
    ring
  rw [hin, smul_eq_mul, chirpedOnC]
  change f (w.re, w.im) * chirp a (z.1 - w.re) (z.2 - w.im) = _
  rw [chirp_sub_sub]
  have e : ((-(2 * π * a * (z.1 * w.im + w.re * z.2)) : ℝ) : ℂ) =
      ((-2 * π * (a * (z.1 * w.im + w.re * z.2)) : ℝ) : ℂ) := by push_cast; ring
  rw [e]; ring

/-- **The scaled centre average is an `L²` isometry** on `L¹ ∩ L²(ℝ²)`. -/
theorem integral_norm_sq_centreAvg {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    ∫ z, ‖(a : ℂ) * centreAvg a f z‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  set G : ℂ → ℝ := fun w => ‖𝓕 (chirpedOnC a f) w‖ ^ 2
  have h1 : ∀ z, ‖(a : ℂ) * centreAvg a f z‖ ^ 2 = a ^ 2 * G (a • swapToC z) := by
    intro z
    rw [centreAvg_eq_fourier, norm_mul, norm_mul, norm_chirp, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_pow, Complex.real_smul]
  simp_rw [h1]
  rw [integral_const_mul, measurePreserving_swapToC.integral_comp' (fun w => G (a • w)),
    Measure.integral_comp_smul, Complex.finrank_real_complex]
  have hP := integral_norm_sq_fourier_eq (integrable_chirpedOnC (a := a) hf1)
    (memLp_two_chirpedOnC (a := a) hf2)
  simp only [G]
  rw [hP]
  simp_rw [norm_chirpedOnC]
  have hT := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun z : ℝ × ℝ => ‖f z‖ ^ 2)
  change ∫ w : ℂ, ‖f (Complex.measurableEquivRealProd w)‖ ^ 2 = _ at hT
  rw [show (fun w : ℂ => ‖f (w.re, w.im)‖ ^ 2) =
      fun w => ‖f (Complex.measurableEquivRealProd w)‖ ^ 2 from rfl, hT, smul_eq_mul]
  have ha2 : a ^ 2 ≠ 0 := by positivity
  rw [abs_inv, abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ ha2, one_mul]

end MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2
