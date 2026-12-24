/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

/-!
# Equal Exterior Data Determine a `C¹` Contrast in Two Dimensions (DT closure link 5, rung 4)

Rung 3b proved Bukhgeim's theorem in the orthogonality form `bukhgeim_uniqueness`: for
`V₁, V₂ ∈ C¹_c(D_ρ)`, if `∫_{D_ρ} (V₁ - V₂) u₁ u₂ = 0` for all `L²(D_ρ)` distributional solutions
of `(Δ + Vⱼ) uⱼ = 0`, then `V₁ = V₂`. This file supplies the Alessandrini step that turns equal
boundary data into that orthogonality, and states the 2D diffraction-tomography uniqueness theorem.

## Regularity: why a weak Alessandrini identity

Main's `box_alessandrini_boundary_identity_ND` needs `C²` solutions, but Bukhgeim's CGOs
`e^{τ(z-z₀)²}(1 + r_τ)` are only `L²` distributional solutions (`r_τ ∈ L²`). Instead of elliptic
regularity for the CGOs (costly) or a restatement through the CGO class (no boundary data at all),
we prove the identity for `L²` solutions directly. An `L²` function has no boundary trace, so the
boundary data are expressed by the exterior form used in scattering theory: `v` (a solution for the
second potential) agrees with `u₁` outside a compact `K ⊆ D_ρ`. This is what equal far fields give
through Rellich's lemma, and for classical solutions with `q₁ = q₂` near `∂D_ρ` it is equivalent
to equal Cauchy data on a curve around `K` (unique continuation plus gluing).

## Main results

* `tendsto_integral_mul_mollify`, `tendsto_integral_mul_mollifyD`: `∫ a (φ_ε ⋆ b) → ∫ a b` for
  `a, b ∈ L²` (Schur bound `‖φ_ε ⋆ b‖ ≤ ‖b‖`, smooth approximation, dominated convergence).
* `integral_sub_mul_laplacian_eq`: `w = v - u₁` solves `(Δ + q₂) w = G` weakly, where
  `G := (q₁ - q₂) u₁ - q₂ w`.
* `alessG_eq_zero_off` (du Bois-Reymond): `G = 0` a.e. off `K`.
* `integral_mul_mollify_alessG_eq`: `∫ u₂ (φ_ε ⋆ G) = -∫ u₂ q₂ (φ_ε ⋆ w)` (Fubini both ways on
  `u₂(x) w(y) Δφ_ε(x - y)`, testing `u₂` against `φ_ε(· - y)` and `w` against `φ_ε(x - ·)`).
* **`integral_sub_mul_mul_eq_zero`** (weak Alessandrini identity): `∫_{D_ρ} (q₁ - q₂) u₁ u₂ = 0`
  for bounded measurable `q₁, q₂`, `L²` weak solutions `u₁, u₂`, and `v` with `v = u₁` off `K`.
* **`eq_of_exteriorDataSubset`**: `V₁, V₂ ∈ C¹_c(D_ρ)` with the exterior data of `V₁` contained in
  those of `V₂` ⇒ `V₁ = V₂` (`exteriorDataSubset_self` shows the hypothesis is satisfiable).
* **`eq_of_exteriorData_helmholtz`** (DT link 5, T5a for `C¹_c` contrasts): for `k ≠ 0` and
  `η₁, η₂ ∈ C¹_c(D_ρ)`, equal exterior data for `(Δ + k²(1 + ηⱼ)) u = 0` on `D_ρ` ⇒ `η₁ = η₂`.
  The CGOs are built for the cut-off potential `χ k² (1 + η) ∈ C¹_c(D_{ρ+2})`, `χ = 1` on `D_ρ`.

Not here: the far-field form (T5b, needs the 2D Lippmann-Schwinger/Runge layer of rung 5), and
`L^∞` contrasts (Bukhgeim's remainder rate needs `C¹`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Laplacian Convolution
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

/-! ### Laplacian of translates and reflections -/

section Laplacian

theorem laplacian_comp_sub (f : ℂ → ℂ) (a z : ℂ) :
    Δ (fun w => f (w - a)) z = Δ f (z - a) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_comp_sub]

theorem laplacian_comp_neg {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Δ (fun w => f (-w)) z = Δ f (-z) := by
  have e : (fun w => f (-w)) = f ∘ (-(ContinuousLinearMap.id ℝ ℂ)) := by
    funext w; simp
  have key : ∀ v : ℂ, iteratedFDeriv ℝ 2 (f ∘ (-(ContinuousLinearMap.id ℝ ℂ))) z ![v, v] =
      iteratedFDeriv ℝ 2 f (-z) ![v, v] := fun v => by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hm : (fun i => (-(ContinuousLinearMap.id ℝ ℂ)) (![v, v] i)) =
        fun i => ((-1 : ℝ)) • ![v, v] i := by
      funext i; simp
    rw [hm, ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [e, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [key]

theorem laplacian_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    Δ f z = 0 := by
  have h : f =ᶠ[𝓝 z] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.1 hz
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
  simp

theorem continuous_laplacian_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have hc : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by simp)
  fun_prop

theorem tsupport_laplacian_subset (f : ℂ → ℂ) : tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra h
  exact hz (laplacian_eq_zero_of_notMem_tsupport h)

end Laplacian

/-! ### Mollifiers on `ℂ` -/

section Mollifier

/-- The bump of outer radius `ε` (inner radius `ε / 2`) at `0`. -/
def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℂ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- The standard mollifier of radius `ε`: smooth, nonnegative, even, supported in the closed
`ε`-ball, total mass `1`. -/
def moll (ε : ℝ) (hε : 0 < ε) (z : ℂ) : ℂ := ((bump ε hε).normed volume z : ℂ)

variable {ε : ℝ} (hε : 0 < ε)

theorem contDiff_moll : ContDiff ℝ 2 (moll ε hε) :=
  Complex.ofRealCLM.contDiff.comp (bump ε hε).contDiff_normed

theorem continuous_moll : Continuous (moll ε hε) := (contDiff_moll hε).continuous

theorem moll_neg (z : ℂ) : moll ε hε (-z) = moll ε hε z := by
  simp only [moll, ContDiffBump.normed_neg]

theorem moll_sub_comm (x y : ℂ) : moll ε hε (x - y) = moll ε hε (y - x) := by
  rw [← moll_neg hε, neg_sub]

theorem norm_moll (z : ℂ) : ‖moll ε hε z‖ = (bump ε hε).normed volume z := by
  rw [moll, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ContDiffBump.nonneg_normed _ _)]

theorem tsupport_moll : tsupport (moll ε hε) ⊆ Metric.closedBall 0 ε := by
  have h : tsupport (moll ε hε) ⊆ tsupport ((bump ε hε).normed volume) :=
    tsupport_comp_subset (by simp) _
  rw [ContDiffBump.tsupport_normed_eq] at h
  exact h

theorem hasCompactSupport_moll : HasCompactSupport (moll ε hε) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ε) fun _ hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_moll hε h)

theorem moll_eq_zero {z : ℂ} (hz : ε < ‖z‖) : moll ε hε z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := tsupport_moll hε h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith

theorem tsupport_laplacian_moll : tsupport (Δ (moll ε hε)) ⊆ Metric.closedBall 0 ε :=
  (tsupport_laplacian_subset _).trans (tsupport_moll hε)

theorem laplacian_moll_eq_zero {z : ℂ} (hz : ε < ‖z‖) : Δ (moll ε hε) z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := tsupport_laplacian_moll hε h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith

theorem contDiff_moll_top : ContDiff ℝ (⊤ : ℕ∞) (moll ε hε) :=
  Complex.ofRealCLM.contDiff.comp ((bump ε hε).contDiff_normed (n := ⊤))

theorem continuous_laplacian_moll : Continuous (Δ (moll ε hε)) :=
  continuous_laplacian_of_contDiff (contDiff_moll_top hε)

theorem laplacian_moll_neg (z : ℂ) : Δ (moll ε hε) (-z) = Δ (moll ε hε) z := by
  have e : (fun w => moll ε hε (-w)) = moll ε hε := funext (moll_neg hε)
  rw [← laplacian_comp_neg (contDiff_moll hε), e]

theorem exists_bound_laplacian_moll : ∃ C, ∀ z, ‖Δ (moll ε hε) z‖ ≤ C :=
  (continuous_laplacian_moll hε).bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall 0 ε) fun _ hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_laplacian_moll hε h))

theorem exists_bound_moll : ∃ C, ∀ z, ‖moll ε hε z‖ ≤ C :=
  (continuous_moll hε).bounded_above_of_compact_support (hasCompactSupport_moll hε)

theorem lintegral_enorm_moll : ∫⁻ z, ‖moll ε hε z‖ₑ = 1 := by
  have h : ∀ z, ‖moll ε hε z‖ₑ = ENNReal.ofReal ((bump ε hε).normed volume z) := fun z => by
    rw [← ofReal_norm, norm_moll]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (bump ε hε).integrable_normed
    (Eventually.of_forall fun z => ContDiffBump.nonneg_normed _ z),
    ContDiffBump.integral_normed, ENNReal.ofReal_one]

/-- The mollifier kernel `(x, y) ↦ φ_ε(x - y)`. -/
def mollKer (ε : ℝ) (hε : 0 < ε) (p : ℂ × ℂ) : ℂ := moll ε hε (p.1 - p.2)

theorem isSchurKernel_mollKer : IsSchurKernel volume (mollKer ε hε) 1 where
  aesm := ((continuous_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  row := Eventually.of_forall fun x => by
    simp only [mollKer]
    rw [lintegral_sub_left_eq_self (fun z => ‖moll ε hε z‖ₑ) x, lintegral_enorm_moll]
    simp
  col := Eventually.of_forall fun y => by
    simp only [mollKer]
    rw [lintegral_sub_right_eq_self (fun z => ‖moll ε hε z‖ₑ) y, lintegral_enorm_moll]
    simp

/-- Mollification `φ_ε ⋆ f`. -/
def mollify (ε : ℝ) (hε : 0 < ε) (f : ℂ → ℂ) : ℂ → ℂ := kernelApply volume (mollKer ε hε) f

theorem memLp_mollify {f : ℂ → ℂ} (hf : MemLp f 2) :
    MemLp (mollify ε hε f) 2 ∧ eLpNorm (mollify ε hε f) 2 volume ≤ eLpNorm f 2 volume := by
  have h := memLp_kernelApply_of_isSchurKernel (isSchurKernel_mollKer hε) hf
  simpa [mollify] using h

theorem memLp_moll_sub (x : ℂ) : MemLp (fun y => moll ε hε (x - y)) 2 volume := by
  have he : (fun y => moll ε hε (x - y)) = moll ε hε ∘ (Homeomorph.subRight x) := by
    funext y; simp [moll_sub_comm hε x y]
  rw [he]
  exact ((continuous_moll hε).comp (Homeomorph.subRight x).continuous).memLp_of_hasCompactSupport
    ((hasCompactSupport_moll hε).comp_homeomorph _)

theorem integrable_moll_mul (x : ℂ) {f : ℂ → ℂ} (hf : MemLp f 2) :
    Integrable (fun y => moll ε hε (x - y) * f y) volume :=
  (memLp_moll_sub hε x).integrable_mul hf

theorem mollify_sub {f g : ℂ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : ℂ) :
    mollify ε hε (fun y => f y - g y) x = mollify ε hε f x - mollify ε hε g x := by
  simp only [mollify, kernelApply, mollKer, mul_sub]
  exact integral_sub (integrable_moll_mul hε x hf) (integrable_moll_mul hε x hg)

theorem mollify_eq_convolution (f : ℂ → ℂ) (x : ℂ) :
    mollify ε hε f x =
      ((bump ε hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [convolution_lsmul_swap]
  simp only [mollify, kernelApply, mollKer, moll, Complex.real_smul]

theorem integrable_moll_sub (x : ℂ) : Integrable (fun y => moll ε hε (x - y)) volume := by
  have he : (fun y => moll ε hε (x - y)) = moll ε hε ∘ (Homeomorph.subRight x) := by
    funext y; simp [moll_sub_comm hε x y]
  rw [he]
  exact ((continuous_moll hε).comp
    (Homeomorph.subRight x).continuous).integrable_of_hasCompactSupport
    ((hasCompactSupport_moll hε).comp_homeomorph _)

theorem integral_norm_moll_sub (x : ℂ) : ∫ y, ‖moll ε hε (x - y)‖ = 1 := by
  rw [integral_sub_left_eq_self (fun z => ‖moll ε hε z‖) volume x]
  simp_rw [norm_moll]
  exact ContDiffBump.integral_normed _

theorem norm_mollify_le {f : ℂ → ℂ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : ℂ) :
    ‖mollify ε hε f x‖ ≤ C := by
  calc ‖mollify ε hε f x‖ ≤ ∫ y, ‖moll ε hε (x - y)‖ * C := by
        refine norm_integral_le_of_norm_le ((integrable_moll_sub hε x).norm.mul_const C)
          (Eventually.of_forall fun y => ?_)
        simp only [mollKer]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
    _ = C := by rw [integral_mul_const, integral_norm_moll_sub, one_mul]


end Mollifier

/-! ### Cauchy–Schwarz and the mollifier limit -/

section Limit

theorem norm_integral_mul_le_of_memLp {μ : Measure ℂ} {a b : ℂ → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    ‖∫ z, a z * b z ∂μ‖ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have h1 : ‖∫ z, a z * b z ∂μ‖ₑ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp_rw [eNorm_mul]
    refine (lintegral_eNorm_mul_le_sqrt a b ha.aestronglyMeasurable
      hb.aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← eLpNorm_two_rpow_eq ha.aestronglyMeasurable, ← eLpNorm_two_rpow_eq
      hb.aestronglyMeasurable, rpow_two_half, rpow_two_half]
  rw [← ENNReal.toReal_mul]
  have hne : eLpNorm a 2 μ * eLpNorm b 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1

/-- The mollifier limit in bilinear form: `∫ a (φ_ε ⋆ b) → ∫ a b` for `a, b ∈ L²(ℂ)`. -/
theorem tendsto_integral_mul_mollify {a b : ℂ → ℂ} (ha : MemLp a 2) (hb : MemLp b 2)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * mollify (ε n) (hε n) b x) atTop (𝓝 (∫ x, a x * b x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set A := (eLpNorm a 2 volume).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  set θ := η / (4 * (A + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨c, hcs, hcd, hbc⟩ := hb.exist_eLpNorm_sub_le (p := 2) (by simp) (by norm_num) hθ0
  have hcc : Continuous c := hcd.continuous
  have hcm : MemLp c 2 volume := hcc.memLp_of_hasCompactSupport hcs
  have hconv : Tendsto (fun n => ∫ x, a x * mollify (ε n) (hε n) c x) atTop
      (𝓝 (∫ x, a x * c x)) := by
    obtain ⟨Cc, hCc⟩ := hcc.bounded_above_of_compact_support hcs
    set S := Metric.cthickening 1 (tsupport c) with hSdef
    have hS : IsCompact S := hcs.isCompact.cthickening
    refine tendsto_integral_filter_of_dominated_convergence
      (S.indicator fun x => ‖a x‖ * Cc) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ha.aestronglyMeasurable.mul (memLp_mollify (hε n) hcm).1.aestronglyMeasurable
    · filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_mollify_le (hε n) hCc x) (norm_nonneg _)
      · rw [indicator_of_notMem hx]
        have h0 : mollify (ε n) (hε n) c x = 0 := by
          simp only [mollify, kernelApply, mollKer]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ tsupport c
          · change moll (ε n) (hε n) (x - y) * c y = 0
            have hd : 1 < dist x y := by
              by_contra h
              exact hx (Metric.mem_cthickening_of_dist_le x y 1 _ hy (not_lt.1 h))
            rw [moll_eq_zero (hε n) (by rw [← dist_eq_norm]; linarith), zero_mul]
          · change moll (ε n) (hε n) (x - y) * c y = 0
            rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        rw [h0, mul_zero, norm_zero]
    · have hI : IntegrableOn (fun x => ‖a x‖ * Cc) S volume :=
        ((ha.locallyIntegrable one_le_two).integrableOn_isCompact hS).norm.mul_const Cc
      exact hI.integrable_indicator Metric.isClosed_cthickening.measurableSet
    · refine Eventually.of_forall fun x => tendsto_const_nhds.mul ?_
      simp_rw [mollify_eq_convolution]
      exact ContDiffBump.convolution_tendsto_right_of_continuous
        (φ := fun n => bump (ε n) (hε n)) hlim hcc x
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hconv (η / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hbc' : MemLp (fun y => b y - c y) 2 volume := hb.sub hcm
  have hM := memLp_mollify (hε n) hbc'
  have hMc := memLp_mollify (hε n) hcm
  have e1 : ∫ x, a x * mollify (ε n) (hε n) b x =
      (∫ x, a x * mollify (ε n) (hε n) (fun y => b y - c y) x) +
        ∫ x, a x * mollify (ε n) (hε n) c x := by
    have i1 : Integrable (fun x => a x * mollify (ε n) (hε n) (fun y => b y - c y) x) :=
      ha.integrable_mul hM.1
    have i2 : Integrable (fun x => a x * mollify (ε n) (hε n) c x) := ha.integrable_mul hMc.1
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_add i1 i2)
    rw [mollify_sub (hε n) hb hcm]
    ring
  have e2 : ∫ x, a x * b x = (∫ x, a x * (b x - c x)) + ∫ x, a x * c x := by
    have i1 : Integrable (fun x => a x * (b x - c x)) := ha.integrable_mul hbc'
    have i2 : Integrable (fun x => a x * c x) := ha.integrable_mul hcm
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_add i1 i2)
    ring
  have hbθ : (eLpNorm (fun y => b y - c y) 2 volume).toReal ≤ θ :=
    ENNReal.toReal_le_of_le_ofReal hθ0.le hbc
  set I1 := ∫ x, a x * mollify (ε n) (hε n) (fun y => b y - c y) x
  set I2 := ∫ x, a x * mollify (ε n) (hε n) c x
  set I3 := ∫ x, a x * (b x - c x)
  set I4 := ∫ x, a x * c x
  have h1 : ‖I1‖ ≤ A * θ := by
    refine (norm_integral_mul_le_of_memLp ha hM.1).trans ?_
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hbθ) hA0
    exact ENNReal.toReal_mono hbc'.eLpNorm_ne_top hM.2
  have h3 : ‖I3‖ ≤ A * θ :=
    (norm_integral_mul_le_of_memLp ha hbc').trans (mul_le_mul_of_nonneg_left hbθ hA0)
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 ⊢
  rw [e1, e2]
  have hAθ : A * θ ≤ η / 4 := by
    rw [hθ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖I1 + I2 - (I3 + I4)‖ = ‖I1 + (I2 - I4) - I3‖ := by ring_nf
    _ ≤ ‖I1‖ + ‖I2 - I4‖ + ‖I3‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < η := by linarith

/-- Version of `tendsto_integral_mul_mollify` on the disc: both functions in `L²(D_ρ)`, the
mollification taken over `D_ρ`. -/
theorem tendsto_integral_mul_mollifyD {ρ : ℝ} {a b : ℂ → ℂ} (ha : MemLp a 2 (μD ρ))
    (hb : MemLp b 2 (μD ρ)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * (∫ y, moll (ε n) (hε n) (x - y) * b y ∂μD ρ) ∂μD ρ) atTop
      (𝓝 (∫ x, a x * b x ∂μD ρ)) := by
  have hm : MeasurableSet (disc ρ) := Metric.isOpen_ball.measurableSet
  have ha' : MemLp ((disc ρ).indicator a) 2 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 ha
  have hb' : MemLp ((disc ρ).indicator b) 2 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 hb
  have h := tendsto_integral_mul_mollify ha' hb' hε hlim
  have e1 : ∀ n, ∫ x, a x * (∫ y, moll (ε n) (hε n) (x - y) * b y ∂μD ρ) ∂μD ρ =
      ∫ x, (disc ρ).indicator a x * mollify (ε n) (hε n) ((disc ρ).indicator b) x := fun n => by
    have hin : ∀ x, ∫ y, moll (ε n) (hε n) (x - y) * b y ∂μD ρ =
        mollify (ε n) (hε n) ((disc ρ).indicator b) x := fun x => by
      simp only [mollify, kernelApply, mollKer]
      rw [← integral_indicator hm]
      congr 1
      funext y
      rw [indicator_mul_right]
    simp_rw [hin]
    rw [← integral_indicator hm]
    congr 1
    funext x
    rw [indicator_mul_left]
  have e2 : ∫ x, a x * b x ∂μD ρ = ∫ x, (disc ρ).indicator a x * (disc ρ).indicator b x := by
    rw [← integral_indicator hm]
    congr 1
    funext x
    by_cases hx : x ∈ disc ρ
    · simp [hx]
    · simp [hx]
  simp_rw [e1, e2]
  exact h

end Limit

/-! ### The weak Alessandrini identity -/

section WeakAlessandrini

variable {ρ : ℝ}

theorem memLp_mul_of_bound {μ : Measure ℂ} {u f : ℂ → ℂ} (hu : MemLp u 2 μ)
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    MemLp (fun z => u z * f z) 2 μ := by
  refine (hu.const_mul (C : ℂ)).of_le (hu.aestronglyMeasurable.mul hf)
    (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC z).trans (le_abs_self C)) (norm_nonneg _)

theorem integrable_mul_of_bound {u f : ℂ → ℂ} (hu : MemLp u 2 (μD ρ))
    (hf : AEStronglyMeasurable f (μD ρ)) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable (fun z => u z * f z) (μD ρ) :=
  (memLp_mul_of_bound hu hf hC).integrable one_le_two

/-- A bounded measurable potential. -/
structure IsBddPot (q : ℂ → ℂ) : Prop where
  measurable : Measurable q
  bdd : ∃ C, ∀ z, ‖q z‖ ≤ C

/-- A test function for `IsWeakSol ρ`: `C²`, compact support in `D_ρ`, continuous Laplacian. -/
structure IsTest (ρ : ℝ) (ψ : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  hasCompactSupport : HasCompactSupport ψ
  tsupport_subset : tsupport ψ ⊆ disc ρ
  continuous_laplacian : Continuous (Δ ψ)

theorem IsTest.exists_bound {ψ : ℂ → ℂ} (h : IsTest ρ ψ) : ∃ C, ∀ z, ‖ψ z‖ ≤ C :=
  h.contDiff.continuous.bounded_above_of_compact_support h.hasCompactSupport

theorem IsTest.exists_bound_laplacian {ψ : ℂ → ℂ} (h : IsTest ρ ψ) :
    ∃ C, ∀ z, ‖Δ ψ z‖ ≤ C :=
  h.continuous_laplacian.bounded_above_of_compact_support
    (h.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset ψ)))

/-- The right-hand side `(q₁ - q₂) u₁ - q₂ (v - u₁)` of the equation
`(Δ + q₂)(v - u₁) = (q₁ - q₂) u₁` (weakly) satisfied by the difference of a `q₁`-solution `u₁` and
a `q₂`-solution `v`. -/
def alessG (q₁ q₂ u₁ v : ℂ → ℂ) (z : ℂ) : ℂ := (q₁ z - q₂ z) * u₁ z - q₂ z * (v z - u₁ z)

variable {q₁ q₂ u₁ u₂ v : ℂ → ℂ}

theorem memLp_alessG (hq₁ : IsBddPot q₁) (hq₂ : IsBddPot q₂) (hu₁ : MemLp u₁ 2 (μD ρ))
    (hv : MemLp v 2 (μD ρ)) : MemLp (alessG q₁ q₂ u₁ v) 2 (μD ρ) := by
  obtain ⟨C₁, hC₁⟩ := hq₁.bdd
  obtain ⟨C₂, hC₂⟩ := hq₂.bdd
  have h1 : MemLp (fun z => u₁ z * (q₁ z - q₂ z)) 2 (μD ρ) :=
    memLp_mul_of_bound hu₁ (hq₁.measurable.sub hq₂.measurable).aestronglyMeasurable
      (C := C₁ + C₂) fun z => (norm_sub_le _ _).trans (add_le_add (hC₁ z) (hC₂ z))
  have h2 : MemLp (fun z => (v z - u₁ z) * q₂ z) 2 (μD ρ) :=
    memLp_mul_of_bound (hv.sub hu₁) hq₂.measurable.aestronglyMeasurable hC₂
  refine (h1.sub h2).congr_norm ?_ (Eventually.of_forall fun z => ?_)
  · exact (h1.sub h2).aestronglyMeasurable.congr (Eventually.of_forall fun z => by
      simp only [Pi.sub_apply, alessG]; ring)
  · simp only [Pi.sub_apply, alessG]; ring_nf

/-- **Weak equation for the difference.** If `u₁` solves `(Δ + q₁)u₁ = 0` and `v` solves
`(Δ + q₂)v = 0` weakly in `D_ρ`, then `∫ (v - u₁) Δψ = ∫ G ψ` for every test function, with
`G = (q₁ - q₂) u₁ - q₂ (v - u₁)`. -/
theorem integral_sub_mul_laplacian_eq (hq₁ : IsBddPot q₁) (hq₂ : IsBddPot q₂)
    (hu₁ : IsWeakSol ρ q₁ u₁) (hv : IsWeakSol ρ q₂ v) {ψ : ℂ → ℂ} (hψ : IsTest ρ ψ) :
    ∫ z, (v z - u₁ z) * Δ ψ z ∂μD ρ = ∫ z, alessG q₁ q₂ u₁ v z * ψ z ∂μD ρ := by
  obtain ⟨C₁, hC₁⟩ := hq₁.bdd
  obtain ⟨C₂, hC₂⟩ := hq₂.bdd
  obtain ⟨Cψ, hCψ⟩ := hψ.exists_bound
  obtain ⟨CΔ, hCΔ⟩ := hψ.exists_bound_laplacian
  have hψm : AEStronglyMeasurable ψ (μD ρ) := hψ.contDiff.continuous.aestronglyMeasurable
  have hΔm : AEStronglyMeasurable (Δ ψ) (μD ρ) := hψ.continuous_laplacian.aestronglyMeasurable
  have b1 : ∀ z, ‖Δ ψ z + q₁ z * ψ z‖ ≤ CΔ + C₁ * Cψ := fun z => by
    refine (norm_add_le _ _).trans (add_le_add (hCΔ z) ?_)
    rw [norm_mul]
    exact mul_le_mul (hC₁ z) (hCψ z) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ z))
  have b2 : ∀ z, ‖Δ ψ z + q₂ z * ψ z‖ ≤ CΔ + C₂ * Cψ := fun z => by
    refine (norm_add_le _ _).trans (add_le_add (hCΔ z) ?_)
    rw [norm_mul]
    exact mul_le_mul (hC₂ z) (hCψ z) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ z))
  have i1 : Integrable (fun z => v z * (Δ ψ z + q₂ z * ψ z)) (μD ρ) :=
    integrable_mul_of_bound hv.1 (hΔm.add (hq₂.measurable.aestronglyMeasurable.mul hψm)) b2
  have i2 : Integrable (fun z => u₁ z * (Δ ψ z + q₁ z * ψ z)) (μD ρ) :=
    integrable_mul_of_bound hu₁.1 (hΔm.add (hq₁.measurable.aestronglyMeasurable.mul hψm)) b1
  have i3 : Integrable (fun z => alessG q₁ q₂ u₁ v z * ψ z) (μD ρ) :=
    integrable_mul_of_bound (memLp_alessG hq₁ hq₂ hu₁.1 hv.1) hψm hCψ
  have h1 := hu₁.2 ψ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset
  have h2 := hv.2 ψ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset
  have e : ∫ z, (v z - u₁ z) * Δ ψ z ∂μD ρ =
      ∫ z, ((v z * (Δ ψ z + q₂ z * ψ z) - u₁ z * (Δ ψ z + q₁ z * ψ z)) +
        alessG q₁ q₂ u₁ v z * ψ z) ∂μD ρ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [alessG]
    ring
  have i12 : Integrable (fun z => v z * (Δ ψ z + q₂ z * ψ z) - u₁ z * (Δ ψ z + q₁ z * ψ z))
      (μD ρ) := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, h1, h2, sub_zero, zero_add]

variable {K : Set ℂ}

/-- **Step 1** (du Bois-Reymond): if `v = u₁` off the compact `K`, then `G = 0` a.e. off `K`
in `D_ρ`. -/
theorem alessG_eq_zero_off (hq₁ : IsBddPot q₁) (hq₂ : IsBddPot q₂)
    (hu₁ : IsWeakSol ρ q₁ u₁) (hv : IsWeakSol ρ q₂ v) (hK : IsCompact K)
    (hvu : ∀ᵐ z ∂μD ρ, z ∉ K → v z = u₁ z) :
    ∀ᵐ z ∂μD ρ, z ∉ K → alessG q₁ q₂ u₁ v z = 0 := by
  set G := alessG q₁ q₂ u₁ v with hGdef
  set U := disc ρ \ K with hUdef
  have hU : IsOpen U := Metric.isOpen_ball.sdiff hK.isClosed
  have hG : IntegrableOn G (disc ρ) volume :=
    (memLp_alessG hq₁ hq₂ hu₁.1 hv.1).integrable one_le_two
  have hloc : LocallyIntegrableOn G U volume := (hG.mono_set sdiff_subset).locallyIntegrableOn
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hs => by
    set ψ : ℂ → ℂ := fun z => (φ z : ℂ) with hψdef
    have hψd : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp hφ
    have hψs : tsupport ψ ⊆ U :=
      (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero φ).trans hs
    have hψ : IsTest ρ ψ :=
      ⟨hψd.of_le (by simp),
        HasCompactSupport.comp_left (g := Complex.ofReal) hc Complex.ofReal_zero,
        hψs.trans sdiff_subset, continuous_laplacian_of_contDiff hψd⟩
    have hW := integral_sub_mul_laplacian_eq hq₁ hq₂ hu₁ hv hψ
    have h0 : ∫ z, (v z - u₁ z) * Δ ψ z ∂μD ρ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hvu] with z hz
      by_cases hzK : z ∈ K
      · have hzs : z ∉ tsupport ψ := fun h => (hψs h).2 hzK
        simp [laplacian_eq_zero_of_notMem_tsupport hzs]
      · simp [hz hzK]
    rw [h0] at hW
    have e : ∫ x, φ x • G x = ∫ x in disc ρ, G x * ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [hψdef, Complex.real_smul, mul_comm]
      · have : x ∉ tsupport ψ := fun h => hx ((hψs h).1)
        simp [image_eq_zero_of_notMem_tsupport this]
    rw [e, ← hW]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with z h1 h2 hzK
  exact h1 ⟨h2, hzK⟩

theorem isTest_moll_sub {ε : ℝ} (hε : 0 < ε) (a : ℂ) (h : Metric.closedBall a ε ⊆ disc ρ) :
    IsTest ρ (fun z => moll ε hε (z - a)) := by
  have he : (fun z => moll ε hε (z - a)) = moll ε hε ∘ (Homeomorph.subRight a) := by
    funext z; simp
  refine ⟨(contDiff_moll hε).comp (contDiff_id.sub contDiff_const), ?_, ?_, ?_⟩
  · rw [he]; exact (hasCompactSupport_moll hε).comp_homeomorph _
  · refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans h
    by_contra hc
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hc
    exact hz (moll_eq_zero hε hc)
  · have e : Δ (fun z => moll ε hε (z - a)) = fun z => Δ (moll ε hε) (z - a) :=
      funext fun z => laplacian_comp_sub _ a z
    rw [e]
    exact (continuous_laplacian_moll hε).comp (continuous_id.sub continuous_const)

/-- **Step 2** (one mollification scale): `∫ u₂ (φ_ε ⋆ G) = -∫ u₂ q₂ (φ_ε ⋆ (v - u₁))`, computing
`∫∫ u₂(x) (v - u₁)(y) Δφ_ε(x - y)` by Fubini in both orders, testing the weak equation of `u₂`
against `φ_ε(· - y)` and that of `v - u₁` against `φ_ε(x - ·)`. -/
theorem integral_mul_mollify_alessG_eq (hq₁ : IsBddPot q₁) (hq₂ : IsBddPot q₂)
    (hu₁ : IsWeakSol ρ q₁ u₁) (hu₂ : IsWeakSol ρ q₂ u₂) (hv : IsWeakSol ρ q₂ v)
    (hK : IsCompact K) (hvu : ∀ᵐ z ∂μD ρ, z ∉ K → v z = u₁ z)
    {ε : ℝ} (hε : 0 < ε) (hεK : Metric.cthickening (2 * ε) K ⊆ disc ρ) :
    ∫ x, u₂ x * (∫ y, moll ε hε (x - y) * alessG q₁ q₂ u₁ v y ∂μD ρ) ∂μD ρ =
      -∫ x, (u₂ x * q₂ x) * (∫ y, moll ε hε (x - y) * (v y - u₁ y) ∂μD ρ) ∂μD ρ := by
  set G := alessG q₁ q₂ u₁ v with hGdef
  set w : ℂ → ℂ := fun z => v z - u₁ z with hwdef
  set L := Δ (moll ε hε) with hLdef
  obtain ⟨CL, hCL⟩ := exists_bound_laplacian_moll hε
  obtain ⟨Cm, hCm⟩ := exists_bound_moll hε
  obtain ⟨C₂, hC₂⟩ := hq₂.bdd
  have hw : MemLp w 2 (μD ρ) := hv.1.sub hu₁.1
  have hwi : Integrable w (μD ρ) := hw.integrable one_le_two
  have hu₂i : Integrable u₂ (μD ρ) := hu₂.1.integrable one_le_two
  have hG0 := alessG_eq_zero_off hq₁ hq₂ hu₁ hv hK hvu
  have hεs : ∀ a ∈ Metric.cthickening ε K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    ((Metric.closedBall_subset_cthickening ha ε).trans
      (Metric.cthickening_cthickening_subset hε.le hε.le K)).trans
      ((Metric.cthickening_mono (by linarith) K).trans hεK)
  have hKs : ∀ a ∈ K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    hεs a (Metric.self_subset_cthickening K ha)
  -- first Fubini: the kernel `Δφ_ε(x - y)`
  have hF : Integrable (Function.uncurry fun x y => L (x - y) * (u₂ x * w y))
      ((μD ρ).prod (μD ρ)) :=
    (hu₂i.mul_prod hwi).bdd_mul
      ((continuous_laplacian_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCL _)
  -- inner integral in `y`: the weak equation of `w`
  have hx : ∀ x, ∫ y, L (x - y) * (u₂ x * w y) ∂μD ρ =
      u₂ x * ∫ y, moll ε hε (x - y) * G y ∂μD ρ := fun x => by
    have e : ∫ y, L (x - y) * (u₂ x * w y) ∂μD ρ = u₂ x * ∫ y, L (x - y) * w y ∂μD ρ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e]
    congr 1
    by_cases hxK : x ∈ Metric.cthickening ε K
    · have hψ := isTest_moll_sub hε x (hεs x hxK)
      have hW := integral_sub_mul_laplacian_eq hq₁ hq₂ hu₁ hv hψ
      have e1 : ∀ y, Δ (fun z => moll ε hε (z - x)) y = L (x - y) := fun y => by
        rw [laplacian_comp_sub, ← laplacian_moll_neg hε, neg_sub]
      simp_rw [e1] at hW
      rw [show (∫ y, L (x - y) * w y ∂μD ρ) = ∫ y, w y * L (x - y) ∂μD ρ from
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _), hW]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [moll_sub_comm hε x y]; ring)
    · have hfar : ∀ y ∈ K, ε < ‖x - y‖ := fun y hy => by
        by_contra h
        exact hxK (Metric.mem_cthickening_of_dist_le x y ε K hy (by rw [dist_eq_norm]; linarith))
      rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae]
      · filter_upwards [hG0] with y hy
        by_cases hyK : y ∈ K
        · simp [moll_eq_zero hε (hfar y hyK)]
        · simp [hGdef, hy hyK]
      · filter_upwards [hvu] with y hy
        by_cases hyK : y ∈ K
        · simp [hLdef, laplacian_moll_eq_zero hε (hfar y hyK)]
        · simp [hwdef, hy hyK]
  -- inner integral in `x`: the weak equation of `u₂`
  have hy : ∀ᵐ y ∂μD ρ, ∫ x, L (x - y) * (u₂ x * w y) ∂μD ρ =
      -∫ x, moll ε hε (x - y) * ((u₂ x * q₂ x) * w y) ∂μD ρ := by
    filter_upwards [hvu] with y hyv
    by_cases hyK : y ∈ K
    · have hψ := isTest_moll_sub hε y (hKs y hyK)
      have h0 := hu₂.2 _ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset
      simp_rw [laplacian_comp_sub] at h0
      have i1 : Integrable (fun x => u₂ x * L (x - y)) (μD ρ) :=
        integrable_mul_of_bound hu₂.1
          ((continuous_laplacian_moll hε).comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable
          (fun x => hCL _)
      have i2 : Integrable (fun x => u₂ x * (q₂ x * moll ε hε (x - y))) (μD ρ) :=
        integrable_mul_of_bound hu₂.1
          (hq₂.measurable.aestronglyMeasurable.mul
            ((continuous_moll hε).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
          (C := C₂ * Cm) fun x => by
            rw [norm_mul]
            exact mul_le_mul (hC₂ x) (hCm _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ x))
      have hsplit : ∫ x, u₂ x * L (x - y) ∂μD ρ =
          -∫ x, u₂ x * (q₂ x * moll ε hε (x - y)) ∂μD ρ := by
        rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h0]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have ea : ∫ x, L (x - y) * (u₂ x * w y) ∂μD ρ = w y * ∫ x, u₂ x * L (x - y) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have eb : ∫ x, moll ε hε (x - y) * ((u₂ x * q₂ x) * w y) ∂μD ρ =
          w y * ∫ x, u₂ x * (q₂ x * moll ε hε (x - y)) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [ea, eb, hsplit, mul_neg]
    · have hw0 : w y = 0 := by simp [hwdef, hyv hyK]
      simp [hw0]
  -- second Fubini: the kernel `φ_ε(x - y)`
  have hF2 : Integrable (Function.uncurry fun x y => moll ε hε (x - y) * ((u₂ x * q₂ x) * w y))
      ((μD ρ).prod (μD ρ)) := by
    have hq : Integrable (fun x => u₂ x * q₂ x) (μD ρ) :=
      integrable_mul_of_bound hu₂.1 hq₂.measurable.aestronglyMeasurable hC₂
    exact (hq.mul_prod hwi).bdd_mul
      ((continuous_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCm _)
  have hsw1 := integral_integral_swap hF
  have hsw2 := integral_integral_swap hF2
  calc ∫ x, u₂ x * (∫ y, moll ε hε (x - y) * G y ∂μD ρ) ∂μD ρ
      = ∫ x, ∫ y, L (x - y) * (u₂ x * w y) ∂μD ρ ∂μD ρ :=
        integral_congr_ae (Eventually.of_forall fun x => (hx x).symm)
    _ = ∫ y, ∫ x, L (x - y) * (u₂ x * w y) ∂μD ρ ∂μD ρ := hsw1
    _ = ∫ y, -∫ x, moll ε hε (x - y) * ((u₂ x * q₂ x) * w y) ∂μD ρ ∂μD ρ := integral_congr_ae hy
    _ = -∫ y, ∫ x, moll ε hε (x - y) * ((u₂ x * q₂ x) * w y) ∂μD ρ ∂μD ρ := integral_neg _
    _ = -∫ x, ∫ y, moll ε hε (x - y) * ((u₂ x * q₂ x) * w y) ∂μD ρ ∂μD ρ := by rw [hsw2]
    _ = -∫ x, (u₂ x * q₂ x) * (∫ y, moll ε hε (x - y) * w y ∂μD ρ) ∂μD ρ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- **Weak Alessandrini identity, exterior-data form.** Let `q₁, q₂` be bounded measurable, let
`u₁, u₂` be `L²(D_ρ)` distributional solutions of `(Δ + q₁) u₁ = 0` and `(Δ + q₂) u₂ = 0`, and let
`v` be a distributional solution of `(Δ + q₂) v = 0` that agrees with `u₁` a.e. outside a compact
`K ⊆ D_ρ` (equal Cauchy data on any curve around `K`). Then `∫_{D_ρ} (q₁ - q₂) u₁ u₂ = 0`.
No regularity beyond `L²` is used: `v - u₁` is mollified, and the mollifier limit is taken in
`L²`. -/
theorem integral_sub_mul_mul_eq_zero (hq₁ : IsBddPot q₁) (hq₂ : IsBddPot q₂)
    (hu₁ : IsWeakSol ρ q₁ u₁) (hu₂ : IsWeakSol ρ q₂ u₂) (hv : IsWeakSol ρ q₂ v)
    (hK : IsCompact K) (hKs : K ⊆ disc ρ) (hvu : ∀ᵐ z ∂μD ρ, z ∉ K → v z = u₁ z) :
    ∫ z, (q₁ z - q₂ z) * u₁ z * u₂ z ∂μD ρ = 0 := by
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKs
  set ε : ℕ → ℝ := fun n => δ / 2 * (1 / ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
    rw [mul_zero] at h
    exact h
  have hεK : ∀ n, Metric.cthickening (2 * ε n) K ⊆ disc ρ := fun n => by
    refine (Metric.cthickening_mono ?_ K).trans hδs
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 2 * ε n = δ * (1 / ((n : ℝ) + 1)) := by rw [hεdef]; ring
    rw [this]
    nlinarith
  obtain ⟨C₂, hC₂⟩ := hq₂.bdd
  have hG := memLp_alessG hq₁ hq₂ hu₁.1 hv.1
  have hw : MemLp (fun z => v z - u₁ z) 2 (μD ρ) := hv.1.sub hu₁.1
  have hq : MemLp (fun x => u₂ x * q₂ x) 2 (μD ρ) :=
    memLp_mul_of_bound hu₂.1 hq₂.measurable.aestronglyMeasurable hC₂
  have hL := tendsto_integral_mul_mollifyD hu₂.1 hG hε hlim
  have hR := (tendsto_integral_mul_mollifyD hq hw hε hlim).neg
  have hstep : ∀ n, _ = _ := fun n =>
    integral_mul_mollify_alessG_eq hq₁ hq₂ hu₁ hu₂ hv hK hvu (hε n) (hεK n)
  simp_rw [hstep] at hL
  have heq := tendsto_nhds_unique hL hR
  have i1 : Integrable (fun z => u₂ z * alessG q₁ q₂ u₁ v z) (μD ρ) := hu₂.1.integrable_mul hG
  have i2 : Integrable (fun z => (u₂ z * q₂ z) * (v z - u₁ z)) (μD ρ) := hq.integrable_mul hw
  have e : ∫ z, (q₁ z - q₂ z) * u₁ z * u₂ z ∂μD ρ =
      ∫ z, u₂ z * alessG q₁ q₂ u₁ v z ∂μD ρ + ∫ z, (u₂ z * q₂ z) * (v z - u₁ z) ∂μD ρ := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [alessG]; ring)
  rw [e, heq, neg_add_cancel]

end WeakAlessandrini

/-! ### Equal exterior data determine the potential -/

section Uniqueness

variable {ρ : ℝ}

/-- **Equal exterior data** for the potentials `q₁`, `q₂` on `D_ρ`: every `L²(D_ρ)` distributional
solution of `(Δ + q₁) u = 0` agrees, a.e. outside some compact `K ⊆ D_ρ`, with a distributional
solution of `(Δ + q₂) v = 0`. For `L²` solutions this is the meaningful form of "equal Cauchy data
on a curve surrounding the contrast" (an `L²` function has no boundary trace), and it is exactly
what equal far fields give through Rellich's lemma (scattered fields agree outside the
scatterer). -/
def ExteriorDataSubset (ρ : ℝ) (q₁ q₂ : ℂ → ℂ) : Prop :=
  ∀ u, IsWeakSol ρ q₁ u → ∃ v, IsWeakSol ρ q₂ v ∧
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ disc ρ ∧ ∀ᵐ z ∂μD ρ, z ∉ K → v z = u z

/-- The hypothesis is satisfiable: every potential has its own exterior data. -/
theorem exteriorDataSubset_self (q : ℂ → ℂ) : ExteriorDataSubset ρ q q := fun u hu =>
  ⟨u, hu, ∅, isCompact_empty, empty_subset _, Eventually.of_forall fun _ _ => rfl⟩

theorem isBddPot_of_isLipc {V : ℂ → ℂ} (h : IsLipc ρ V) : IsBddPot V :=
  ⟨h.continuous.measurable, h.exists_bound⟩

theorem isBddPot_of_isC1c {V : ℂ → ℂ} (h : IsC1c ρ V) : IsBddPot V :=
  isBddPot_of_isLipc h.isLipc

/-- **Calderón-type uniqueness in 2D for Lipschitz potentials** (rung L1): if `V₁, V₂` are
Lipschitz with compact support in `D_ρ` and the exterior data of `V₁` are contained in those of
`V₂`, then `V₁ = V₂`. -/
theorem eq_of_exteriorDataSubset_of_isLipc (hρ : 0 < ρ) {V₁ V₂ : ℂ → ℂ} (h₁ : IsLipc ρ V₁)
    (h₂ : IsLipc ρ V₂) (hdata : ExteriorDataSubset ρ V₁ V₂) : V₁ = V₂ := by
  refine bukhgeim_uniqueness_of_isLipc hρ h₁ h₂ fun u₁ u₂ hu₁ hu₂ => ?_
  obtain ⟨v, hv, K, hK, hKs, hvu⟩ := hdata u₁ hu₁
  exact integral_sub_mul_mul_eq_zero (isBddPot_of_isLipc h₁) (isBddPot_of_isLipc h₂) hu₁ hu₂ hv
    hK hKs hvu

/-- **Calderón-type uniqueness in 2D for `C¹_c` potentials** (Bukhgeim 2008 + the weak
Alessandrini identity): if `V₁, V₂ ∈ C¹_c(D_ρ)` and the exterior data of `V₁` are contained in
those of `V₂`, then `V₁ = V₂`. -/
theorem eq_of_exteriorDataSubset (hρ : 0 < ρ) {V₁ V₂ : ℂ → ℂ} (h₁ : IsC1c ρ V₁)
    (h₂ : IsC1c ρ V₂) (hdata : ExteriorDataSubset ρ V₁ V₂) : V₁ = V₂ :=
  eq_of_exteriorDataSubset_of_isLipc hρ h₁.isLipc h₂.isLipc hdata

theorem integral_μD_eq_of_vanish {R : ℝ} (hρR : ρ ≤ R) {F : ℂ → ℂ}
    (hF : ∀ z ∉ disc ρ, F z = 0) : ∫ z, F z ∂μD R = ∫ z, F z ∂μD ρ := by
  have hR : ∀ z ∉ disc R, F z = 0 := fun z hz =>
    hF z fun h => hz (Metric.ball_subset_ball hρR h)
  change ∫ z in disc R, F z = ∫ z in disc ρ, F z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hR,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]

/-- Restriction of a weak solution to a smaller disc, where the potential is replaced by one that
agrees with it there. -/
theorem isWeakSol_restrict {R : ℝ} (hρR : ρ ≤ R) {V q u : ℂ → ℂ} (hu : IsWeakSol R V u)
    (hVq : ∀ z ∈ disc ρ, V z = q z) : IsWeakSol ρ q u := by
  refine ⟨hu.1.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hρR) le_rfl),
    fun φ hφ hc hs => ?_⟩
  have h0 := hu.2 φ hφ hc (hs.trans (Metric.ball_subset_ball hρR))
  rw [integral_μD_eq_of_vanish hρR fun z hz => ?_] at h0
  · rw [← h0]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by
      simp only [hVq z hz]
  · have hz' : z ∉ tsupport φ := fun h => hz (hs h)
    simp [image_eq_zero_of_notMem_tsupport hz', laplacian_eq_zero_of_notMem_tsupport hz']

end Uniqueness

/-! ### The 2D diffraction-tomography statement -/

section DT

variable {ρ : ℝ}

/-- The 2D Helmholtz potential `k² (1 + η)` of a contrast `η` at wavenumber `k`. -/
def helmholtzPot (k : ℝ) (η : ℂ → ℂ) (z : ℂ) : ℂ := (k : ℂ) ^ 2 * (1 + η z)

/-- Smooth cut-off, `1` on `closedBall 0 ρ` and supported in `closedBall 0 (ρ + 1)`. -/
def cutoff (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℂ) := ⟨ρ, ρ + 1, hρ, by linarith⟩

/-- The cut-off potential `χ k² (1 + η) ∈ C¹_c(D_{ρ+2})` used to build Bukhgeim's CGOs. -/
def cutPot (ρ : ℝ) (hρ : 0 < ρ) (k : ℝ) (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((cutoff ρ hρ z : ℝ) : ℂ) * helmholtzPot k η z

theorem isBddPot_helmholtzPot {k : ℝ} {η : ℂ → ℂ} (h : IsLipc ρ η) :
    IsBddPot (helmholtzPot k η) := by
  obtain ⟨C, hC⟩ := h.exists_bound
  refine ⟨(measurable_const.mul (measurable_const.add h.continuous.measurable)),
    ⟨‖(k : ℂ) ^ 2‖ * (1 + C), fun z => ?_⟩⟩
  simp only [helmholtzPot, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simpa using hC z)) (norm_nonneg _)

theorem cutPot_eq (hρ : 0 < ρ) (k : ℝ) (η : ℂ → ℂ) {z : ℂ} (hz : z ∈ disc ρ) :
    cutPot ρ hρ k η z = helmholtzPot k η z := by
  rw [cutPot, (cutoff ρ hρ).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  simp

theorem lipschitzWith_helmholtzPot (k : ℝ) {η : ℂ → ℂ} {C : ℝ≥0} (h : LipschitzWith C η) :
    LipschitzWith (‖(k : ℂ) ^ 2‖₊ * C) (helmholtzPot k η) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, helmholtzPot, helmholtzPot, ← mul_sub, add_sub_add_left_eq_sub, norm_mul,
      NNReal.coe_mul, coe_nnNorm, mul_assoc, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h.dist_le_mul x y) (norm_nonneg _)

/-- The cut-off potential of a Lipschitz contrast is Lipschitz with compact support in
`D_{ρ+2}`. -/
theorem isLipc_cutPot (hρ : 0 < ρ) (k : ℝ) {η : ℂ → ℂ} (h : IsLipc ρ η) :
    IsLipc (ρ + 2) (cutPot ρ hρ k η) := by
  have hχ : HasCompactSupport (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) :=
    HasCompactSupport.comp_left (g := Complex.ofReal) (cutoff ρ hρ).hasCompactSupport
      Complex.ofReal_zero
  have hχs : tsupport (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) ⊆ Metric.closedBall 0 (ρ + 1) := by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (cutoff ρ hρ)
    rw [(cutoff ρ hρ).tsupport_eq] at h1
    exact h1
  have hχd : ContDiff ℝ 1 (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (cutoff ρ hρ).contDiff
  obtain ⟨Cχ, hCχ⟩ := hχd.lipschitzWith_of_hasCompactSupport hχ one_ne_zero
  obtain ⟨Aχ, hAχ⟩ := hχd.continuous.bounded_above_of_compact_support hχ
  obtain ⟨Cη, hCη⟩ := h.lipschitz
  have hB := isBddPot_helmholtzPot (k := k) h
  obtain ⟨B, hBb⟩ := hB.2
  obtain ⟨C, hC⟩ := exists_lipschitzWith_mul hCχ (lipschitzWith_helmholtzPot k hCη) hAχ hBb
  refine ⟨⟨C, hC⟩, hχ.mul_right, ?_⟩
  refine (tsupport_mul_subset_left.trans hχs).trans ?_
  exact Metric.closedBall_subset_ball (by linarith)

/-- **2D diffraction-tomography uniqueness from exterior data, Lipschitz contrasts** (rung L1).
As `eq_of_exteriorData_helmholtz`, for `η₁, η₂` Lipschitz with compact support in `D_ρ`. -/
theorem eq_of_exteriorData_helmholtz_of_isLipc (hρ : 0 < ρ) {k : ℝ} (hk : k ≠ 0)
    {η₁ η₂ : ℂ → ℂ} (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂)
    (hdata : ExteriorDataSubset ρ (helmholtzPot k η₁) (helmholtzPot k η₂)) : η₁ = η₂ := by
  have hρR : ρ ≤ ρ + 2 := by linarith
  have hzero : ∀ {η : ℂ → ℂ}, IsLipc ρ η → ∀ z ∉ disc ρ, η z = 0 := fun h z hz =>
    h.eq_zero_of_notMem hz
  have hV := bukhgeim_uniqueness_of_isLipc (by linarith) (isLipc_cutPot hρ k h₁)
    (isLipc_cutPot hρ k h₂) fun u₁ u₂ hu₁ hu₂ => by
      have hu₁' := isWeakSol_restrict hρR hu₁ fun z hz => cutPot_eq hρ k η₁ hz
      have hu₂' := isWeakSol_restrict hρR hu₂ fun z hz => cutPot_eq hρ k η₂ hz
      obtain ⟨v, hv, K, hK, hKs, hvu⟩ := hdata u₁ hu₁'
      have h0 := integral_sub_mul_mul_eq_zero (isBddPot_helmholtzPot h₁)
        (isBddPot_helmholtzPot h₂) hu₁' hu₂' hv hK hKs hvu
      rw [integral_μD_eq_of_vanish hρR fun z hz => ?_]
      · rw [← h0]
        exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by
          simp only [cutPot_eq hρ k _ hz]
      · simp [cutPot, helmholtzPot, hzero h₁ z hz, hzero h₂ z hz]
  funext z
  by_cases hz : z ∈ disc ρ
  · have h := congrFun hV z
    rw [cutPot_eq hρ k η₁ hz, cutPot_eq hρ k η₂ hz, helmholtzPot, helmholtzPot] at h
    have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk)
    exact add_left_cancel (mul_left_cancel₀ hk2 h)
  · rw [hzero h₁ z hz, hzero h₂ z hz]

theorem isC1c_cutPot (hρ : 0 < ρ) (k : ℝ) {η : ℂ → ℂ} (h : IsC1c ρ η) :
    IsC1c (ρ + 2) (cutPot ρ hρ k η) := by
  have hχ : HasCompactSupport (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) :=
    HasCompactSupport.comp_left (g := Complex.ofReal) (cutoff ρ hρ).hasCompactSupport
      Complex.ofReal_zero
  have hχs : tsupport (fun z => ((cutoff ρ hρ z : ℝ) : ℂ)) ⊆ Metric.closedBall 0 (ρ + 1) := by
    have h1 := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (cutoff ρ hρ)
    rw [(cutoff ρ hρ).tsupport_eq] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (cutoff ρ hρ).contDiff).mul
      (contDiff_const.mul (contDiff_const.add h.contDiff))
  · exact hχ.mul_right
  · refine (tsupport_mul_subset_left.trans hχs).trans ?_
    exact Metric.closedBall_subset_ball (by linarith)

/-- **2D diffraction-tomography uniqueness from exterior data (`C¹_c` contrasts).** Let `k ≠ 0`
and let `η₁, η₂ ∈ C¹_c(D_ρ)` be complex contrasts. If every `L²(D_ρ)` distributional solution of
`(Δ + k²(1 + η₁)) u = 0` in `D_ρ` agrees, outside some compact subset of `D_ρ`, with a
distributional solution of `(Δ + k²(1 + η₂)) v = 0` (equal Cauchy data on a curve around the
contrasts), then `η₁ = η₂`.

Proof: cut off to `Ṽⱼ = χ k² (1 + ηⱼ) ∈ C¹_c(D_{ρ+2})` with `χ = 1` on `D_ρ`; solutions for `Ṽⱼ` on
`D_{ρ+2}` restrict to solutions for `k²(1 + ηⱼ)` on `D_ρ`; the weak Alessandrini identity gives
`∫ (Ṽ₁ - Ṽ₂) u₁ u₂ = 0`; Bukhgeim's theorem (`bukhgeim_uniqueness`) gives `Ṽ₁ = Ṽ₂`. -/
theorem eq_of_exteriorData_helmholtz (hρ : 0 < ρ) {k : ℝ} (hk : k ≠ 0) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsC1c ρ η₁) (h₂ : IsC1c ρ η₂)
    (hdata : ExteriorDataSubset ρ (helmholtzPot k η₁) (helmholtzPot k η₂)) : η₁ = η₂ :=
  eq_of_exteriorData_helmholtz_of_isLipc hρ hk h₁.isLipc h₂.isLipc hdata

end DT

end MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

end
