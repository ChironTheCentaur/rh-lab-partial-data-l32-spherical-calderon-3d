/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel for the Fourier integral of `L¹ ∩ L²` functions (DT link 5, rung L2b-1)

Mathlib defines the `L²` Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ` by extending
the Schwartz-space transform by density, and the Fourier integral `𝓕 f` of an integrable `f`
separately. This file proves that they agree on `L¹ ∩ L²`:

* `fourier_toLp_ae_eq`: for `f ∈ L¹ ∩ L²`, the `L²` Fourier transform of `f` is a.e. equal to
  the Fourier integral `𝓕 f`.
* `memLp_two_fourier`, `eLpNorm_two_fourier`, `integral_norm_sq_fourier_eq`: hence `𝓕 f ∈ L²`
  and `‖𝓕 f‖₂ = ‖f‖₂` (Plancherel for the Fourier integral).
* `integral_mul_conj_fourier_eq`: the polarized form `∫ 𝓕 f · conj (𝓕 g) = ∫ f · conj g`.

The proof compares both transforms as tempered distributions: the `L²` transform agrees with the
distributional one (`Lp.fourier_toTemperedDistribution_eq`), the Fourier integral is
self-adjoint against Schwartz functions (`VectorFourier.integral_fourierIntegral_smul_eq_flip`),
and smooth compactly supported test functions separate locally integrable functions.

In the 2D inverse problem this is the `L²(dz₀)` tool behind Blåsten–Imanuvilov–Yamamoto's
Lemma 3.3: the Bukhgeim moment is a twisted Fourier transform in the centre `z₀`
(`BukhgeimCentreAverage2D.bukhgeimMoment_eq_twisted`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

open MeasureTheory Filter Complex
open scoped FourierTransform ENNReal SchwartzMap ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier integral is self-adjoint against Schwartz functions:
`∫ ψ • 𝓕 f = ∫ 𝓕 ψ • f` for `f ∈ L¹`. -/
theorem integral_smul_fourier_eq {f : V → ℂ} (hf : Integrable f) (ψ : 𝓢(V, ℂ)) :
    ∫ ξ, ψ ξ • 𝓕 f ξ = ∫ x, 𝓕 (ψ : V → ℂ) x • f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    (μ := (volume : Measure V)) (ν := (volume : Measure V)) (F := ℂ)
    Real.continuous_fourierChar continuous_inner hf ψ.integrable
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext x y; simp
  rw [hflip] at h
  simp only [smul_eq_mul] at h ⊢
  calc ∫ ξ, ψ ξ * 𝓕 f ξ = ∫ ξ, 𝓕 f ξ * ψ ξ := by congr 1; ext ξ; ring
    _ = ∫ x, f x * 𝓕 (ψ : V → ℂ) x := h
    _ = ∫ x, 𝓕 (ψ : V → ℂ) x * f x := by congr 1; ext x; ring

/-- **The `L²` Fourier transform agrees with the Fourier integral on `L¹ ∩ L²`.** -/
theorem fourier_toLp_ae_eq {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  set F₂ : Lp ℂ 2 (volume : Measure V) := 𝓕 (hf2.toLp f)
  have hloc₂ : LocallyIntegrable (F₂ : V → ℂ) volume :=
    (Lp.memLp F₂).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hloc : LocallyIntegrable (fun x => (F₂ : V → ℂ) x - 𝓕 f x) volume :=
    hloc₂.sub hcont.locallyIntegrable
  have key : ∀ ψ : 𝓢(V, ℂ), ∫ x, ψ x • (F₂ : V → ℂ) x = ∫ x, ψ x • 𝓕 f x := by
    intro ψ
    have h1 : ∫ x, ψ x • (F₂ : V → ℂ) x =
        (F₂ : 𝓢'(V, ℂ)) ψ := (Lp.toTemperedDistribution_apply F₂ ψ).symm
    have h2 : (F₂ : 𝓢'(V, ℂ)) = 𝓕 ((hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) :=
      (Lp.fourier_toTemperedDistribution_eq _).symm
    rw [h1, h2, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      integral_smul_fourier_eq hf1 ψ]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgs => by
    have hgc : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    have hgd : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    set ψ : 𝓢(V, ℂ) := hgc.toSchwartzMap hgd
    have hψ : ∀ x, ψ x = (g x : ℂ) := fun x => rfl
    have hi₂ : Integrable (fun x => g x • (F₂ : V → ℂ) x) :=
      hloc₂.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
    have hi : Integrable (fun x => g x • 𝓕 f x) :=
      hcont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
    have hk := key ψ
    simp only [hψ, smul_eq_mul] at hk
    simp only [smul_sub]
    rw [integral_sub hi₂ hi]
    simp only [Complex.real_smul]
    rw [hk, sub_self]
  filter_upwards [hz] with x hx
  exact sub_eq_zero.1 hx

/-- The Fourier integral of an `L¹ ∩ L²` function is in `L²`. -/
theorem memLp_two_fourier {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp _).ae_eq (fourier_toLp_ae_eq hf1 hf2)

/-- **Plancherel for the Fourier integral**, `eLpNorm` form. -/
theorem eLpNorm_two_fourier {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have h := Lp.norm_fourier_eq (hf2.toLp f)
  rw [Lp.norm_def, Lp.norm_toLp, eLpNorm_congr_ae (fourier_toLp_ae_eq hf1 hf2)] at h
  exact (ENNReal.toReal_eq_toReal_iff' (memLp_two_fourier hf1 hf2).eLpNorm_ne_top
    hf2.eLpNorm_ne_top).1 h

/-- **Polarized Plancherel** for the Fourier integral on `L¹ ∩ L²`. -/
theorem integral_conj_mul_fourier_eq {f g : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, starRingEnd ℂ (𝓕 f x) * 𝓕 g x = ∫ x, starRingEnd ℂ (f x) * g x := by
  have h := Lp.inner_fourier_eq (hf2.toLp f) (hg2.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  have e1 : ∫ x, starRingEnd ℂ (𝓕 f x) * 𝓕 g x =
      ∫ x, inner ℂ ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) x)
        ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure V)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [fourier_toLp_ae_eq hf1 hf2, fourier_toLp_ae_eq hg1 hg2] with x hx hy
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  have e2 : ∫ x, starRingEnd ℂ (f x) * g x =
      ∫ x, inner ℂ ((hf2.toLp f : Lp ℂ 2 (volume : Measure V)) x)
        ((hg2.toLp g : Lp ℂ 2 (volume : Measure V)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  rw [e1, e2, h]

/-- **Plancherel for the Fourier integral**, integral form: `∫ ‖𝓕 f‖² = ∫ ‖f‖²`. -/
theorem integral_norm_sq_fourier_eq {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := integral_conj_mul_fourier_eq hf1 hf2 hf1 hf2
  simp_rw [Complex.conj_mul'] at h
  exact_mod_cast h

end MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
