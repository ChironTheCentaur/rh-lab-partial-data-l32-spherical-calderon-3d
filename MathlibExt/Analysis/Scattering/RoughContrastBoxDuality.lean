/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Box Far-Field ↔ Boundary-Flux Duality for Rough (Discontinuous) Contrast

The box duality on `main` (`box_alessandrini_boundary_identity_ND`,
`cgo_scattering_eq_neg_boxBoundaryFlux_ND`, `farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D`)
asks for a `ContDiff ℝ 2` total field solving the Helmholtz equation POINTWISE on the box. For a
discontinuous contrast this is out of reach: `continuousAt_potential_of_contDiff_two` shows those
hypotheses force the potential to be continuous wherever `u ≠ 0`, and
`contDiff_two_solution_vanishes_on_interface` makes this concrete for a jump `c · 1_{B(0,r)}`:
`u` must vanish on the whole interface. Real solutions for `η ∈ L^∞` are only `W^{2,p}_loc ⊂ C¹`.

This file removes the restriction. The total field need only be `C¹` and solve
`Δu + (k² + q) u = 0` WEAKLY (`IsWeakHelmholtzOn`, gradient form against smooth compactly
supported test functions) on a `δ`-neighbourhood of the box, with `q` essentially bounded.

## Main results

* `laplacian_mollify_of_weak`: mollifying a `C¹` weak solution gives
  `Δ(ρ ⋆ u) = -ρ ⋆ ((k² + q) u)` pointwise.
* `box_weak_helmholtz_green_identity_ND`: for `C¹` weak `u` and `C²` `v`,
  `∫_{Q_L} (u (Δv + k² v) + q u v) = boxBoundaryFluxND b L u v` (mollify, apply the `C²` identity,
  let the bump shrink: dominated convergence + Lebesgue differentiation).
* `cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak`: the `d ≥ 3` CGO boundary representation.
* `farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak` and
  `farField_cgo_eq_of_matching_box_cauchy_data_3D_weak`: the 3D far-field ↔ 6-face flux duality
  and Cauchy-data uniqueness for any `η ∈ L^∞(X)`.
* `isWeakHelmholtzOn_of_contDiff_two`: the old `C²` pointwise hypotheses imply the new ones.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped Convolution
open _root_.InnerProductSpace Laplacian

variable {d : ℕ}

/-- Mollification `ρ ⋆ u` of `u : ℝᵈ → ℂ` by the normalized bump `ρ = φ.normed volume`. -/
def mollify (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

theorem fderiv_mollify_apply (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d) → ℂ} (hw : LocallyIntegrable w volume)
    (x e : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollify φ w) x e =
      ((fun t => fderiv ℝ (φ.normed volume) t e) ⋆[lsmul ℝ ℝ, volume] w) x := by
  have h := (φ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := volume) (n := 1)) hw x
  unfold mollify
  rw [h.fderiv]
  have hex := ((φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d)))
    ((φ.contDiff_normed (μ := volume) (n := 1)).continuous_fderiv one_ne_zero) hw x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex, convolution_def]
  rfl


theorem hasFDerivAt_comp_sub_left {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 1 u)
    (x t : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun s => u (x - s)) (-(fderiv ℝ u (x - t))) t := by
  have h := ((hu.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  refine h.congr_fderiv ?_
  ext1 v
  simp

theorem hasCompactSupport_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (e : EuclideanSpace ℝ (Fin d)) :
    HasCompactSupport fun t => fderiv ℝ f t e :=
  (hf.fderiv ℝ).mono fun t ht h0 => ht (by simp [h0])

theorem fderiv_mollify_apply_of_contDiff (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 1 u) (x e : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollify φ u) x e = mollify φ (fun y => fderiv ℝ u y e) x := by
  rw [fderiv_mollify_apply φ hu.continuous.locallyIntegrable]
  have hρc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρ1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hDu : Continuous fun y => fderiv ℝ u y e :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg : ∀ t, HasFDerivAt (fun s => u (x - s)) (-(fderiv ℝ u (x - t))) t :=
    hasFDerivAt_comp_sub_left hu x
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := φ.normed volume) (g := fun s => u (x - s)) (v := e) ?_ ?_ ?_
    (fun t _ => (hρ1.differentiable one_ne_zero) t) (fun t _ => (hg t).differentiableAt)
  · simp only [convolution_def, lsmul_apply, mollify]
    simp only [(hg _).fderiv] at hibp
    simp only [neg_apply, smul_neg, integral_neg] at hibp
    rw [neg_eq_iff_eq_neg.mp hibp.symm, neg_neg] -- placeholder
  · exact (((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      (hu.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (hasCompactSupport_fderiv_apply hρc e))
  · have hfun : (fun t => φ.normed volume t • fderiv ℝ (fun s => u (x - s)) t e) =
        fun t => φ.normed volume t • (-(fderiv ℝ u (x - t) e)) := by
      funext t; rw [(hg t).fderiv]; rfl
    rw [hfun]
    exact (hρ1.continuous.smul (hDu.comp (continuous_const.sub continuous_id)).neg
      ).integrable_of_hasCompactSupport hρc.smul_right
  · exact (hρ1.continuous.smul (hu.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hρc.smul_right


theorem fderiv_fderiv_apply {w : EuclideanSpace ℝ (Fin d) → ℂ} (hw : ContDiff ℝ 2 w)
    (x a b : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ w) x a b = fderiv ℝ (fun y => fderiv ℝ w y b) x a := by
  have hc : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hc (differentiableAt_const b)]
  simp

theorem contDiff_mollify (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d) → ℂ} (hw : LocallyIntegrable w volume) {n : ℕ∞} :
    ContDiff ℝ n (mollify φ w) :=
  (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hw

/-- Test function `y ↦ ρ(x - y)` (complex-valued). -/
def mollifyTest (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun y => ((φ.normed volume (x - y) : ℝ) : ℂ)

theorem hasFDerivAt_mollifyTest (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (mollifyTest φ x)
      (-(Complex.ofRealCLM.comp (fderiv ℝ (φ.normed volume) (x - y)))) y := by
  have hρ : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have h := (Complex.ofRealCLM.hasFDerivAt).comp y
    (((hρ.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
  refine h.congr_fderiv ?_
  ext1 v
  simp

theorem fderiv_mollifyTest_apply (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x y e : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyTest φ x) y e = -((fderiv ℝ (φ.normed volume) (x - y) e : ℝ) : ℂ) := by
  rw [(hasFDerivAt_mollifyTest φ x y).fderiv]
  simp

/-- Laplacian of the mollified C¹ function as a pairing of gradients against `mollifyTest`. -/
theorem laplacian_mollify_eq (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 1 u) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (mollify φ u) x =
      -∫ y, ∑ i, fderiv ℝ u y (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ (mollifyTest φ x) y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hw : ContDiff ℝ 2 (mollify φ u) := contDiff_mollify φ hu.continuous.locallyIntegrable
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (mollify φ u) e]
  have hDu : ∀ i, Continuous fun y => fderiv ℝ u y (e i) := fun i =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (mollify φ u) x ![e i, e i] =
      -∫ y, fderiv ℝ u y (e i) * fderiv ℝ (mollifyTest φ x) y (e i) := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_apply hw]
    have hfun : (fun y => fderiv ℝ (mollify φ u) y (e i)) =
        mollify φ (fun y => fderiv ℝ u y (e i)) :=
      funext fun y => fderiv_mollify_apply_of_contDiff φ hu y (e i)
    rw [hfun, fderiv_mollify_apply φ (hDu i).locallyIntegrable, convolution_eq_swap,
      ← integral_neg]
    congr 1
    funext y
    rw [fderiv_mollifyTest_apply, lsmul_apply, Complex.real_smul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, integral_finsetSum]
  intro i _
  have hρ1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hfun : (fun y => fderiv ℝ u y (e i) * fderiv ℝ (mollifyTest φ x) y (e i)) =
      fun y => fderiv ℝ u y (e i) *
        (fun z => -((fderiv ℝ (φ.normed volume) z (e i) : ℝ) : ℂ)) (x - y) :=
    funext fun y => by rw [fderiv_mollifyTest_apply]
  rw [hfun]
  have hc1 : Continuous fun z => -((fderiv ℝ (φ.normed volume) z (e i) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp
      ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).neg
  have hcs1 : HasCompactSupport fun z => -((fderiv ℝ (φ.normed volume) z (e i) : ℝ) : ℂ) := by
    have h0 := hasCompactSupport_fderiv_apply (φ.hasCompactSupport_normed (μ := volume)) (e i)
    exact (h0.comp_left (g := fun r : ℝ => ((r : ℂ))) Complex.ofReal_zero).comp_left
      (g := fun c : ℂ => -c) neg_zero
  have hcs2 : HasCompactSupport fun y =>
      (fun z => -((fderiv ℝ (φ.normed volume) z (e i) : ℝ) : ℂ)) (x - y) :=
    hcs1.comp_homeomorph (Homeomorph.subLeft x)
  exact ((hDu i).mul (hc1.comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport hcs2.mul_left


/-- Weak (gradient-form) Helmholtz equation `Δu + (k² + q) u = 0` on `S`, tested against smooth
compactly supported functions with `tsupport ⊆ S`. -/
def IsWeakHelmholtzOn (S : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (q u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ S →
    ∫ y, ∑ i, fderiv ℝ u y (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin d) ℝ i) =
      ∫ y, ((k : ℂ) ^ 2 + q y) * u y * ψ y

theorem contDiff_mollifyTest (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (mollifyTest φ x) :=
  Complex.ofRealCLM.contDiff.comp
    ((φ.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id))

theorem support_mollifyTest_subset (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Function.support (mollifyTest φ x) ⊆ Metric.closedBall x φ.rOut := by
  intro y hy
  have h1 : x - y ∈ Function.support (φ.normed volume) := by
    intro h0; exact hy (by simp [mollifyTest, h0])
  rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at h1
  rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
  exact h1.le

theorem tsupport_mollifyTest_subset (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : tsupport (mollifyTest φ x) ⊆ Metric.closedBall x φ.rOut :=
  closure_minimal (support_mollifyTest_subset φ x) Metric.isClosed_closedBall

theorem hasCompactSupport_mollifyTest (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (mollifyTest φ x) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut)
    (support_mollifyTest_subset φ x)

theorem mollify_apply_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    mollify φ g x = ∫ y, g y * mollifyTest φ x y := by
  rw [mollify, convolution_eq_swap]
  congr 1
  funext y
  rw [lsmul_apply, Complex.real_smul, mollifyTest, mul_comm]

/-- **Weak Helmholtz ⇒ pointwise Helmholtz for the mollification:** if `u ∈ C¹` solves
`Δu + (k² + q) u = 0` weakly on `S ⊇ closedBall x rOut`, then
`Δ(ρ ⋆ u)(x) = -(ρ ⋆ ((k² + q) u))(x)`. -/
theorem laplacian_mollify_of_weak (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {q u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ 1 u) (hweak : IsWeakHelmholtzOn S k q u) {x : EuclideanSpace ℝ (Fin d)}
    (hx : Metric.closedBall x φ.rOut ⊆ S) :
    laplacian (mollify φ u) x = -mollify φ (fun y => ((k : ℂ) ^ 2 + q y) * u y) x := by
  rw [laplacian_mollify_eq φ hu x, mollify_apply_eq_integral,
    hweak _ (contDiff_mollifyTest φ x) (hasCompactSupport_mollifyTest φ x)
      ((tsupport_mollifyTest_subset φ x).trans hx)]


/-- `‖(ρ ⋆ w)(x)‖ ≤ C` whenever `‖w‖ ≤ C` almost everywhere on `closedBall x rOut`. -/
theorem norm_mollify_le (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hw : ∀ᵐ y ∂volume, y ∈ Metric.closedBall x φ.rOut → ‖w y‖ ≤ C) :
    ‖mollify φ w x‖ ≤ C := by
  have hw' : ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      x - t ∈ Metric.closedBall x φ.rOut → ‖w (x - t)‖ ≤ C :=
    (quasiMeasurePreserving_sub_left volume x).ae hw
  have hb : ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖φ.normed volume t • w (x - t)‖ ≤ C * φ.normed volume t := by
    filter_upwards [hw'] with t ht
    rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
    by_cases h0 : φ.normed volume t = 0
    · rw [h0]; simp
    · have htb : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) φ.rOut := by
        rw [← φ.support_normed_eq (μ := volume)]; exact h0
      have hmem : x - t ∈ Metric.closedBall x φ.rOut := by
        rw [Metric.mem_ball, dist_zero_right] at htb
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact htb.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ht hmem) (φ.nonneg_normed t)
  have hint : Integrable (fun t => C * φ.normed volume t) volume :=
    (φ.integrable_normed (μ := volume)).const_mul C
  calc ‖mollify φ w x‖ = ‖∫ t, φ.normed volume t • w (x - t)‖ := by
        rw [mollify, convolution_def]; rfl
    _ ≤ ∫ t, C * φ.normed volume t := norm_integral_le_of_norm_le hint hb
    _ = C := by rw [integral_const_mul, φ.integral_normed, mul_one]


section Box

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open scoped RealInnerProductSpace

variable {m : ℕ}

/-- Closed box `boxCoordEquiv b '' [-L/2, L/2]^d`. -/
def closedBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2))

theorem isCompact_closedBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    IsCompact (closedBoxND b L) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image
    (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))

theorem boxSetND_subset_closedBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    boxSetND b L ⊆ closedBoxND b L := by
  intro x hx
  refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
  rw [boxCoordEquiv_apply]
  have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
    ext j; rw [b.repr_apply_apply]
  rw [hrepr, LinearIsometryEquiv.symm_apply_apply]

theorem boxPoint_mem_closedBoxND (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L t : ℝ} (ht : t ∈ Set.Icc (-L / 2) (L / 2)) (j : Fin (m + 1)) {y : Fin m → ℝ}
    (hy : y ∈ boxCube m L) : boxPoint b j t y ∈ closedBoxND b L := by
  refine ⟨j.insertNth t y, fun i _ => ?_, rfl⟩
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simpa [Fin.insertNth_apply_same] using ht
  · rw [Fin.insertNth_apply_succAbove]
    exact Set.Ioc_subset_Icc_self (hy k (Set.mem_univ k))

/-- Shrinking bump sequence `rIn = δ/(2(n+2))`, `rOut = δ/(n+2)`. -/
def bumpSeq {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : Rd (m + 1)) where
  rIn := δ / (2 * ((n : ℝ) + 2))
  rOut := δ / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_div_iff_of_pos_left hδ (by positivity) h2]
    linarith

theorem bumpSeq_rOut {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (bumpSeq (m := m) hδ n).rOut = δ / ((n : ℝ) + 2) := rfl

theorem tendsto_bumpSeq_rOut {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (bumpSeq (m := m) hδ n).rOut) atTop (𝓝 0) := by
  simp only [bumpSeq_rOut]
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  exact h.const_div_atTop δ

theorem bumpSeq_rOut_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (bumpSeq (m := m) hδ n).rOut ≤ 2 * (bumpSeq (m := m) hδ n).rIn := by
  change δ / ((n : ℝ) + 2) ≤ 2 * (δ / (2 * ((n : ℝ) + 2)))
  rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

theorem bumpSeq_rOut_lt {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : (bumpSeq (m := m) hδ n).rOut < δ := by
  rw [bumpSeq_rOut, div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem continuous_boxFaceWronskian (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {u v : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (j : Fin (m + 1)) :
    Continuous (boxFaceWronskian b L u v j) := by
  unfold boxFaceWronskian
  exact (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul
      ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (L / 2)))).sub
    (((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (L / 2))).mul
      (hv.continuous.comp (continuous_boxPoint b j (L / 2))))).sub
    (((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
      ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (-L / 2)))).sub
    (((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (-L / 2))).mul
      (hv.continuous.comp (continuous_boxPoint b j (-L / 2)))))

theorem tendsto_mollify_bumpSeq {δ : ℝ} (hδ : 0 < δ) {w : Rd (m + 1) → ℂ} (hw : Continuous w)
    (x : Rd (m + 1)) :
    Tendsto (fun n => mollify (bumpSeq (m := m) hδ n) w x) atTop (𝓝 (w x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (tendsto_bumpSeq_rOut hδ) hw x

theorem dirDeriv_mollify (φ : ContDiffBump (0 : Rd (m + 1))) {u : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 1 u) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (x : Rd (m + 1)) :
    dirDeriv b j (mollify φ u) x = mollify φ (fun y => dirDeriv b j u y) x :=
  fderiv_mollify_apply_of_contDiff φ hu x (b j)

/-- **Weak Helmholtz Green/Alessandrini identity on the box `Q_L(b)`.** For a `C¹` field `u`
solving `Δu + (k² + q) u = 0` only WEAKLY on a `δ`-neighbourhood of the box, with `q` merely
essentially bounded (e.g. a discontinuous contrast), and any `C²` field `v`:
$$\int_{Q_L(b)} \bigl(u\,(\Delta v + k^2 v) + q\,u\,v\bigr)\,dx
  = \mathrm{boxBoundaryFluxND}(b, L, u, v).$$ -/
theorem box_weak_helmholtz_green_identity_ND (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (k : ℝ) {q u v : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hq : AEStronglyMeasurable q volume) (hqM : ∀ᵐ x ∂volume, ‖q x‖ ≤ M)
    (hweak : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND b L)) k q u) :
    ∫ x in boxSetND b L, (u x * (laplacian v x + (k : ℂ) ^ 2 * v x) + q x * u x * v x) =
      boxBoundaryFluxND b L u v := by
  set φ : ℕ → ContDiffBump (0 : Rd (m + 1)) := bumpSeq hδ with hφdef
  set g : Rd (m + 1) → ℂ := fun y => ((k : ℂ) ^ 2 + q y) * u y with hgdef
  set K : Set (Rd (m + 1)) := Metric.cthickening δ (closedBoxND b L) with hKdef
  have hK : IsCompact K := (isCompact_closedBoxND b L).cthickening
  have hball : ∀ n, ∀ x ∈ closedBoxND b L, Metric.closedBall x (φ n).rOut ⊆ K := fun n x hx =>
    (Metric.closedBall_subset_closedBall (bumpSeq_rOut_lt hδ n).le).trans
      (Metric.closedBall_subset_cthickening hx δ)
  have hballS : ∀ n, ∀ x ∈ boxSetND b L,
      Metric.closedBall x (φ n).rOut ⊆ Metric.thickening δ (boxSetND b L) := fun n x hx y hy =>
    Metric.mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
      (bumpSeq_rOut_lt hδ n)⟩
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Md, hMd⟩ := hK.exists_bound_of_continuousOn hDu.continuousOn
  have hgbd : ∀ {C : Set (Rd (m + 1))} {Mc : ℝ}, (∀ y ∈ C, ‖u y‖ ≤ Mc) →
      ∀ᵐ y ∂volume, y ∈ C → ‖g y‖ ≤ (k ^ 2 + M) * Mc := by
    intro C Mc hMc
    filter_upwards [hqM] with y hy hyC
    have h1 : ‖(k : ℂ) ^ 2 + q y‖ ≤ k ^ 2 + M := by
      refine (norm_add_le _ _).trans ?_
      have : ‖(k : ℂ) ^ 2‖ = k ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    rw [hgdef]
    dsimp only
    rw [norm_mul]
    exact mul_le_mul h1 (hMc y hyC) (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hgK := hgbd hMu
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_const.add hq).mul hu.continuous.aestronglyMeasurable
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro C hC
    obtain ⟨Mc, hMc⟩ := hC.exists_bound_of_continuousOn hu.continuous.continuousOn
    refine Measure.integrableOn_of_bounded (M := (k ^ 2 + M) * Mc) hC.measure_lt_top.ne
      hg_meas ?_
    rw [ae_restrict_iff' hC.measurableSet]
    exact hgbd hMc
  have hun : ∀ n, ContDiff ℝ 2 (mollify (φ n) u) := fun n =>
    contDiff_mollify (φ n) hu.continuous.locallyIntegrable
  have hgn : ∀ n, ContDiff ℝ 2 (mollify (φ n) g) := fun n => contDiff_mollify (φ n) hg_loc
  -- the C² identity for each mollified field
  have hid : ∀ n, ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x) =
      boxBoundaryFluxND b L (mollify (φ n) u) v := by
    intro n
    rw [← box_greens_second_identity_ND b hL (hun n) hv]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
    rw [laplacian_mollify_of_weak (φ n) hu hweak (hballS n x hx)]
    ring
  have hΔv : Continuous (laplacian v) := by
    rw [show laplacian v = fun x => ∑ j, dirDeriv2 b j v x from
      funext (laplacian_eq_sum_dirDeriv2 b v)]
    exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b j hv
  obtain ⟨V2, hV2⟩ := (isCompact_closedBoxND b L).exists_bound_of_continuousOn hΔv.continuousOn
  obtain ⟨V0, hV0⟩ :=
    (isCompact_closedBoxND b L).exists_bound_of_continuousOn hv.continuous.continuousOn
  -- interior limit
  have hlimL : Tendsto (fun n => ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x)) atTop
      (𝓝 (∫ x in boxSetND b L, (u x * laplacian v x + g x * v x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mu * V2 + (k ^ 2 + M) * Mu * V0)
      (fun n => (((hun n).continuous.mul hΔv).add
        ((hgn n).continuous.mul hv.continuous)).aestronglyMeasurable)
      (integrableOn_const ((measure_mono (boxSetND_subset_closedBoxND b L)).trans_lt
        (isCompact_closedBoxND b L).measure_lt_top).ne) (fun n => ?_) ?_
    · rw [ae_restrict_iff' (measurableSet_boxSetND b L)]
      refine Eventually.of_forall fun x hx => ?_
      have hxc := boxSetND_subset_closedBoxND b L hx
      have h1 : ‖mollify (φ n) u x‖ ≤ Mu :=
        norm_mollify_le _ (Eventually.of_forall fun y hy => hMu y (hball n x hxc hy))
      have h2 : ‖mollify (φ n) g x‖ ≤ (k ^ 2 + M) * Mu :=
        norm_mollify_le _ (hgK.mono fun y hy hyb => hy (hball n x hxc hyb))
      calc ‖mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x‖
          ≤ ‖mollify (φ n) u x‖ * ‖laplacian v x‖ + ‖mollify (φ n) g x‖ * ‖v x‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ Mu * V2 + (k ^ 2 + M) * Mu * V0 :=
            add_le_add (mul_le_mul h1 (hV2 x hxc) (norm_nonneg _) ((norm_nonneg _).trans h1))
              (mul_le_mul h2 (hV0 x hxc) (norm_nonneg _) ((norm_nonneg _).trans h2))
    · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
        (tendsto_bumpSeq_rOut hδ) (Eventually.of_forall (bumpSeq_rOut_le hδ)) hg_loc
      refine ae_restrict_of_ae ?_
      filter_upwards [hae] with x hx
      exact ((tendsto_mollify_bumpSeq hδ hu.continuous x).mul_const _).add (hx.mul_const _)
  -- boundary limit
  have hlimR : Tendsto (fun n => boxBoundaryFluxND b L (mollify (φ n) u) v) atTop
      (𝓝 (boxBoundaryFluxND b L u v)) := by
    unfold boxBoundaryFluxND
    refine tendsto_finsetSum _ fun j _ => ?_
    have hDvj : Continuous (dirDeriv b j v) := continuous_dirDeriv b j hv
    obtain ⟨V1, hV1⟩ :=
      (isCompact_closedBoxND b L).exists_bound_of_continuousOn hDvj.continuousOn
    have hDuj : Continuous fun y => dirDeriv b j u y := hDu.clm_apply continuous_const
    have hp : ∀ {t : ℝ}, t ∈ Set.Icc (-L / 2) (L / 2) → ∀ n, ∀ y ∈ boxCube m L,
        ‖mollify (φ n) u (boxPoint b j t y)‖ ≤ Mu ∧
          ‖dirDeriv b j (mollify (φ n) u) (boxPoint b j t y)‖ ≤ Md ∧
          ‖v (boxPoint b j t y)‖ ≤ V0 ∧ ‖dirDeriv b j v (boxPoint b j t y)‖ ≤ V1 := by
      intro t ht n y hy
      have hpc := boxPoint_mem_closedBoxND b ht j hy
      refine ⟨norm_mollify_le _ (Eventually.of_forall fun z hz => hMu z (hball n _ hpc hz)), ?_,
        hV0 _ hpc, hV1 _ hpc⟩
      rw [dirDeriv_mollify (φ n) hu b j]
      refine norm_mollify_le _ (Eventually.of_forall fun z hz => ?_)
      calc ‖dirDeriv b j u z‖ ≤ ‖fderiv ℝ u z‖ * ‖b j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u z‖ := by rw [b.orthonormal.1 j, mul_one]
        _ ≤ Md := hMd z (hball n _ hpc hz)
    have htop : L / 2 ∈ Set.Icc (-L / 2) (L / 2) := ⟨by linarith, le_rfl⟩
    have hbot : -L / 2 ∈ Set.Icc (-L / 2) (L / 2) := ⟨le_rfl, by linarith⟩
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (Mu * V1 + Md * V0) + (Mu * V1 + Md * V0))
      (fun n => (continuous_boxFaceWronskian b L (hun n) hv j).aestronglyMeasurable)
      (integrableOn_const (by rw [volume_boxCube m hL.le]; exact ENNReal.ofReal_ne_top))
      (fun n => ?_) (Eventually.of_forall fun y => ?_)
    · rw [ae_restrict_iff' (measurableSet_boxCube m L)]
      refine Eventually.of_forall fun y hy => ?_
      obtain ⟨a1, a2, a3, a4⟩ := hp htop n y hy
      obtain ⟨b1, b2, b3, b4⟩ := hp hbot n y hy
      unfold boxFaceWronskian
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
        first
        | exact mul_le_mul a1 a4 (norm_nonneg _) ((norm_nonneg _).trans a1)
        | exact mul_le_mul a2 a3 (norm_nonneg _) ((norm_nonneg _).trans a2)
        | exact mul_le_mul b1 b4 (norm_nonneg _) ((norm_nonneg _).trans b1)
        | exact mul_le_mul b2 b3 (norm_nonneg _) ((norm_nonneg _).trans b2)
    · unfold boxFaceWronskian
      simp only [dirDeriv_mollify _ hu b j]
      exact (((tendsto_mollify_bumpSeq hδ hu.continuous _).mul_const _).sub
          ((tendsto_mollify_bumpSeq hδ hDuj _).mul_const _)).sub
        (((tendsto_mollify_bumpSeq hδ hu.continuous _).mul_const _).sub
          ((tendsto_mollify_bumpSeq hδ hDuj _).mul_const _))
  have hseq : (fun n => ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x)) =
        fun n => boxBoundaryFluxND b L (mollify (φ n) u) v := funext hid
  rw [hseq] at hlimL
  rw [← tendsto_nhds_unique hlimL hlimR]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  rw [hgdef]
  ring

end Box

section Rough3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open scoped ENNReal

/-- **Weak `d`-dim boundary-to-interior CGO scattering representation (`d ≥ 3`)**: the `C¹`,
weak-PDE, essentially-bounded-`q` version of `cgo_scattering_eq_neg_boxBoundaryFlux_ND`. -/
theorem cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (k s : ℝ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) {q u : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hq : AEStronglyMeasurable q volume) (hqM : ∀ᵐ x ∂volume, ‖q x‖ ≤ M)
    (hweak : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrameND hd ξ) L)) k q u) :
    ∫ x in boxSetND (cgoFrameND hd ξ) L,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) * q x * u x =
      -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u := by
  let b := cgoFrameND hd ξ
  let v := cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))
  have hv : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND _
  have hale := box_weak_helmholtz_green_identity_ND b hL hδ k hu hv hq hqM hweak
  rw [boxBoundaryFluxND_antisymm b L u v] at hale
  rw [← hale]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  have hfree := helmholtz_cgoPlaneWaveND_neg_cgoVec1 hd ξ k s x
  dsimp only [v] at hfree ⊢
  rw [hfree, cgoPlaneWaveND_neg]
  ring

theorem ae_norm_lInfR3_le_norm {X : Set R3} (η : LInfR3 X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) x‖ ≤ ‖η‖ := by
  have hess : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
      ENNReal.ofReal ‖η‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
    (μ := (volume : Measure R3).restrict X)] with x hx
  rw [hess, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx

/-- The rough physical potential `k² · 1_X η` is a.e. bounded by `k² ‖η‖_∞`. -/
theorem ae_norm_contrastPotential_le {X : Set R3} (hX : MeasurableSet X) (k : ℝ)
    (η : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖((k ^ 2 : ℝ) : ℂ) * contrastExt X η x‖ ≤ k ^ 2 * ‖η‖ := by
  have h := (ae_restrict_iff' hX).mp (ae_norm_lInfR3_le_norm η)
  filter_upwards [h] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  unfold contrastExt
  by_cases hxX : x ∈ X
  · rw [Set.indicator_of_mem hxX]; exact hx hxX
  · rw [Set.indicator_of_notMem hxX, norm_zero]; exact norm_nonneg η

theorem aestronglyMeasurable_contrastPotential {X : Set R3} (hX : MeasurableSet X) (k : ℝ)
    (η : LInfR3 X) :
    AEStronglyMeasurable (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η x) (volume : Measure R3) :=
  aestronglyMeasurable_const.mul
    ((aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable η))

/-- Canonical `L^∞(X)` restriction of a merely continuous wavefield on a bounded scatterer. -/
def continuousToLInfR3 {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {u : R3 → ℂ} (hu : Continuous u) : LInfR3 X :=
  have hbdd : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : R3) R, ‖u x‖ ≤ C :=
    (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hu.continuousOn
  let C : ℝ := Classical.choose hbdd
  have hC : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖u x‖ ≤ C := Classical.choose_spec hbdd
  have hmem : MemLp u ∞ ((volume : Measure R3).restrict X) := by
    refine memLp_top_of_bound hu.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hX] with x hx
    exact hC x (hXsub hx)
  hmem.toLp u

theorem continuousToLInfR3_coeFn {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {u : R3 → ℂ} (hu : Continuous u) :
    (continuousToLInfR3 hX hXsub hu : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] u := by
  unfold continuousToLInfR3
  exact MemLp.coeFn_toLp _

/-- **ROUGH-CONTRAST 3D FAR-FIELD ↔ 6-FACE `∂Q_L` BOUNDARY-DtN DUALITY.** Same identity as
`farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D`, but for a `C¹` total field `u` that solves
`(Δ + k²) u + k² (1_X η) u = 0` only WEAKLY on a `δ`-neighbourhood of the box. This is the
regularity a discontinuous contrast `η ∈ L^∞(X)` actually produces (`u ∈ W^{2,p}_loc ⊂ C¹`),
whereas `ContDiff ℝ 2 u` with the pointwise equation forces `(1_X η) u` to be continuous. -/
theorem farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak {X : Set R3}
    (hX : MeasurableSet X) {R L δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hδ : 0 < δ) {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X) (ξ : R3) {s : ℝ}
    (hs : 0 < s) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    (hweak : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrame ξ) L)) k
      (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η x) u) :
    farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η)
        (continuousToLInfR3 hX hXsub hu.continuous)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        boxBoundaryFluxND (cgoFrame ξ) L
          (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))) u := by
  have hL : 0 < L := by linarith
  let b : OrthonormalBasis (Fin 3) ℝ R3 := cgoFrame ξ
  let v : R3 → ℂ := cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))
  have hv : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND _
  have hale0 := box_weak_helmholtz_green_identity_ND b hL hδ k hu hv
    (aestronglyMeasurable_contrastPotential hX k η) (ae_norm_contrastPotential_le hX k η) hweak
  have hale : (∫ x in boxSetND b L,
      ((((k ^ 2 : ℝ) : ℂ) * contrastExt X η x) - 0) * u x * v x) = boxBoundaryFluxND b L u v := by
    rw [← hale0]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
    have hfree := helmholtz_cgoPlaneWaveND_neg_cgoVec1_3D ξ k s x
    dsimp only [v] at hfree ⊢
    rw [hfree]
    ring
  rw [boxBoundaryFluxND_antisymm b L u v] at hale
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  have hscale := scale_sphereComplexMap_cgoAngles ξ hk hs
  have hphase : ∀ y : R3,
      -Complex.I * (k : ℂ) *
          evalR (sphereComplexMap b (cgoPhi ξ s) (cgoTheta k s)) y =
        -Complex.I * evalR (cgoVec1 ξ k s) y := fun y => by
    rw [← hscale, evalR_smulRealCVec]
    ring
  have hbox_eq_X :
      (∫ x in boxSetND b L, ((((k ^ 2 : ℝ) : ℂ) * contrastExt X η x) - 0) * u x * v x) =
        ((k ^ 2 : ℝ) : ℂ) *
          ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) *
            evalR (sphereComplexMap b (cgoPhi ξ s) (cgoTheta k s)) y) *
            (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y *
              (continuousToLInfR3 hX hXsub hu.continuous : R3 → ℂ) y) := by
    have hsplit : (∫ x in boxSetND b L,
          ((((k ^ 2 : ℝ) : ℂ) * contrastExt X η x) - 0) * u x * v x) =
        ∫ x in boxSetND b L,
          X.indicator (fun y : R3 => ((k ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) * ((η : R3 → ℂ) y * u y))) x := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
      dsimp only [v]
      rw [sub_zero, cgoPlaneWaveND_neg, evalRND_toComplexVec3ND]
      unfold contrastExt
      by_cases hx : x ∈ X
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    rw [hsplit, setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, integral_const_mul]
    refine congrArg (fun z => ((k ^ 2 : ℝ) : ℂ) * z) ?_
    refine setIntegral_congr_ae hX ?_
    have hη_ae : (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[
        (volume : Measure R3).restrict X] (η : R3 → ℂ) := by
      have h1 : (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[
          volume] contrastExt X η := by
        rw [lInfToSupportedL2_coe]
        exact contrastExtL2_coeFn hX hR hXsub η
      have h2 := ae_restrict_of_ae (s := X) h1
      filter_upwards [h2, ae_restrict_mem hX] with y hy hyX
      rw [hy, contrastExt, Set.indicator_of_mem hyX]
    have hη_vol : ∀ᵐ y : R3 ∂volume, y ∈ X →
        (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y) = (η : R3 → ℂ) y :=
      (ae_restrict_iff' hX).mp hη_ae
    have hu_vol : ∀ᵐ y : R3 ∂volume, y ∈ X →
        (continuousToLInfR3 hX hXsub hu.continuous : R3 → ℂ) y = u y :=
      (ae_restrict_iff' hX).mp (continuousToLInfR3_coeFn hX hXsub hu.continuous)
    filter_upwards [hη_vol, hu_vol] with y hηy huy hyX
    rw [hphase y, hηy hyX, huy hyX]
  unfold farFieldComplexExt3D
  have hconst : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * ((k ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hconst, mul_assoc, ← hbox_eq_X, hale]
  ring

/-- **Rough-contrast Cauchy-data uniqueness.** Two `C¹` weak solutions (contrasts `η₁, η₂` in
`L^∞(X)`, possibly discontinuous) with identical Dirichlet and normal-Neumann traces on the six
faces of `∂Q_L(cgoFrame ξ)` have identical complex-angle far-field amplitudes at `Ψ(φ₀, θ₀)`. -/
theorem farField_cgo_eq_of_matching_box_cauchy_data_3D_weak {X : Set R3}
    (hX : MeasurableSet X) {R L δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hδ : 0 < δ) {k : ℝ} (hk : k ≠ 0) {η₁ η₂ : LInfR3 X} (ξ : R3) {s : ℝ}
    (hs : 0 < s) {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂)
    (hweak₁ : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrame ξ) L)) k
      (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η₁ x) u₁)
    (hweak₂ : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrame ξ) L)) k
      (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η₂ x) u₂)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) = u₂ (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) = u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y))
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv (cgoFrame ξ) j u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) =
        dirDeriv (cgoFrame ξ) j u₂ (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      dirDeriv (cgoFrame ξ) j u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) =
        dirDeriv (cgoFrame ξ) j u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y)) :
    farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₁)
        (continuousToLInfR3 hX hXsub hu₁.continuous)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₂)
        (continuousToLInfR3 hX hXsub hu₂.continuous)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) := by
  rw [farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX hR hXsub hRL hδ hk η₁ ξ hs hu₁
      hweak₁,
    farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX hR hXsub hRL hδ hk η₂ ξ hs hu₂
      hweak₂]
  congr 1
  exact boxBoundaryFluxND_eq_of_matching_cauchy_data (cgoFrame ξ) L
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) hD hN

end Rough3D

section Consistency

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-- **The new hypothesis is implied by the old one.** A `C²` field solving
`Δu + (k² + q) u = 0` pointwise on `S` solves it weakly on `S` (integration by parts). So
`box_weak_helmholtz_green_identity_ND` contains the `C²` Alessandrini identity as a special case
(given the PDE on a neighbourhood of the box). -/
theorem isWeakHelmholtzOn_of_contDiff_two {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {q u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ S, laplacian u x + (k : ℂ) ^ 2 * u x + q x * u x = 0) :
    IsWeakHelmholtzOn S k q u := by
  intro ψ hψ hcs hsupp
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hDψ : ∀ i, Continuous fun y => fderiv ℝ ψ y (e i) := fun i =>
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψcs : ∀ i, HasCompactSupport fun y => fderiv ℝ ψ y (e i) := fun i =>
    (hcs.fderiv ℝ).mono fun y hy h0 => hy (by simp [h0])
  have hDu : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ u y (e i)) := fun i =>
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hD2u : ∀ i, Continuous fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i) := fun i =>
    ((hDu i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hterm : ∀ i, ∫ y, fderiv ℝ u y (e i) * fderiv ℝ ψ y (e i) =
      -∫ y, fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i) * ψ y := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hD2u i).mul hψ1.continuous).integrable_of_hasCompactSupport hcs.mul_left)
      (((hDu i).continuous.mul (hDψ i)).integrable_of_hasCompactSupport (hDψcs i).mul_left)
      (((hDu i).continuous.mul hψ1.continuous).integrable_of_hasCompactSupport hcs.mul_left)
      (fun y _ => ((hDu i).differentiable one_ne_zero) y)
      (fun y _ => (hψ1.differentiable one_ne_zero) y)
  have hlap : ∀ y, laplacian u y = ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i) := by
    intro y
    rw [congr_fun (laplacian_eq_iteratedFDeriv_orthonormalBasis u e) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_apply hu]
  rw [integral_finsetSum (f := fun i y => fderiv ℝ u y (e i) * fderiv ℝ ψ y (e i)) _
    fun i _ => ((hDu i).continuous.mul (hDψ i)).integrable_of_hasCompactSupport
      (hDψcs i).mul_left]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum
    (f := fun i y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i) * ψ y) _ fun i _ =>
      ((hD2u i).mul hψ1.continuous).integrable_of_hasCompactSupport hcs.mul_left,
    ← integral_neg]
  congr 1
  funext y
  rw [← Finset.sum_mul, ← hlap y]
  by_cases hy : y ∈ tsupport ψ
  · have h := hpde y (hsupp hy)
    linear_combination -(ψ y) * h
  · rw [image_eq_zero_of_notMem_tsupport hy]
    ring

/-- **Gap certificate.** If a `C²` field solves `Δu + k² u + q u = 0` pointwise on the box, then
`q` is continuous at every interior point where `u ≠ 0`. Hence the `C²` hypotheses of the
box-duality theorems on main can only hold for a discontinuous contrast if `u` vanishes at every
interior point where the contrast jumps. -/
theorem continuousAt_potential_of_contDiff_two {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (k : ℝ)
    {q u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, laplacian u x + (k : ℂ) ^ 2 * u x + q x * u x = 0)
    {x₀ : Rd (m + 1)} (hx₀ : boxSetND b L ∈ 𝓝 x₀) (hux : u x₀ ≠ 0) : ContinuousAt q x₀ := by
  have hΔu : Continuous (laplacian u) := by
    rw [show laplacian u = fun x => ∑ j, dirDeriv2 b j u x from
      funext (laplacian_eq_sum_dirDeriv2 b u)]
    exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b j hu
  set F : Rd (m + 1) → ℂ := fun x => -(laplacian u x + (k : ℂ) ^ 2 * u x) / u x
  have hF : ContinuousAt F x₀ :=
    ((hΔu.add (continuous_const.mul hu.continuous)).neg.continuousAt).div
      hu.continuous.continuousAt hux
  have hne : ∀ᶠ x in 𝓝 x₀, u x ≠ 0 := hu.continuous.continuousAt.eventually_ne hux
  have heq : F =ᶠ[𝓝 x₀] q := by
    filter_upwards [hx₀, hne] with x hx hux'
    have h := hpde x hx
    dsimp only [F]
    rw [div_eq_iff hux']
    linear_combination -h
  exact hF.congr heq

/-- A jump contrast `q = c · 1_{B(0,r)}` (`c ≠ 0`) is discontinuous at every point of the sphere
`‖x₀‖ = r`. -/
theorem not_continuousAt_indicator_ball {d : ℕ} {r : ℝ} {c : ℂ} (hc : c ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = r) (hr : 0 < r) :
    ¬ ContinuousAt ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator fun _ => c) x₀ := by
  intro hcont
  set q := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator fun _ => c
  have hq0 : q x₀ = 0 := by
    apply Set.indicator_of_notMem
    rw [Metric.mem_ball, dist_zero_right, hx₀]
    exact lt_irrefl r
  have hpath : Tendsto (fun t : ℝ => t • x₀) (𝓝[<] 1) (𝓝 x₀) := by
    have h : Tendsto (fun t : ℝ => t • x₀) (𝓝 1) (𝓝 ((1 : ℝ) • x₀)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ => q (t • x₀)) (𝓝[<] 1) (𝓝 0) := by
    rw [← hq0]; exact hcont.tendsto.comp hpath
  have h2 : Tendsto (fun t : ℝ => q (t • x₀)) (𝓝[<] 1) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with t ht
    symm
    apply Set.indicator_of_mem
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, hx₀]
    nlinarith [ht.2]
  exact hc (tendsto_nhds_unique h2 h1)

/-- **Concrete gap witness.** For the jump potential `q = c · 1_{B(0,r)}` (`c ≠ 0`), any `C²` field
solving the pointwise equation on the box MUST vanish at every interior point of the interface
`‖x₀‖ = r`. Physical total fields for such contrasts do not vanish on the interface in general, so
they are outside the `ContDiff ℝ 2` hypotheses of the box-duality theorems on main. -/
theorem contDiff_two_solution_vanishes_on_interface {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L r : ℝ} (hr : 0 < r) (k : ℝ) {c : ℂ}
    (hc : c ≠ 0) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, laplacian u x + (k : ℂ) ^ 2 * u x +
      (Metric.ball (0 : Rd (m + 1)) r).indicator (fun _ => c) x * u x = 0)
    {x₀ : Rd (m + 1)} (hx₀ : boxSetND b L ∈ 𝓝 x₀) (hnorm : ‖x₀‖ = r) : u x₀ = 0 := by
  by_contra hux
  exact not_continuousAt_indicator_ball hc hnorm hr
    (continuousAt_potential_of_contDiff_two b k hu hpde hx₀ hux)

end Consistency

end MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
