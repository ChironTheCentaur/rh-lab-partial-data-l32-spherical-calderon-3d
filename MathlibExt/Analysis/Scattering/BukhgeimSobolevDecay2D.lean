/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-!
# Bukhgeim Decay for Sobolev Data (bounded-contrast remainder series, rung R2)

Rung 3a (`BukhgeimRemainderDecay2D`) proved Bukhgeim's oscillatory decay
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ K |σ|^{-6/11}` for `f ∈ C¹_c(D_ρ)`, and rung L1
(`BukhgeimLipschitzDecay2D`) extended it to Lipschitz `f` by mollification. The bounded-contrast
remainder series needs it for `f = χ (A - A(z₀))` with `A = ∂̄⁻¹ q`, `q ∈ L^∞`, which is bounded
but only has `∂A = B q̃ ∈ L^b` (rung R1, `BukhgeimCauchyBeurling2D`), not a bounded derivative.

This file proves the decay with **only `L²` control of the derivative**, by redoing rung 3a's
integration by parts weakly (no mollification):

* `IsDbarSob ρ f g`: `f` bounded, `f, g` supported in a closed ball inside `D_ρ`, `g ∈ L²`, and
  `∂̄ f = g` weakly against `C_c^∞(ℂ)`. `IsDzSob` is the same with `∂`.
  `isDbarSob_of_contDiff`: `C¹_c(D_ρ)` data belong to the class (with `g = ∂̄ f`).
  `isDzSob_of_memLp`, `isDbarSob_of_memLp`: `W^{1,b}` data, `b ≥ 2`, belong to it.
* `IsDbarSob.cauchyT_ae_eq` (**weak Cauchy–Pompeiu**): `∂̄⁻¹ g = f` a.e. on `D_ρ`. Proof by
  duality: the transpose of `∂̄⁻¹` sends `ψ ∈ C_c^∞(D_ρ)` to `-Cψ` (`wholeCauchy`, a convolution
  with the locally integrable kernel `1/(πz)`), which is smooth with `∂̄ Cψ = ψ`
  (`dbar_wholeCauchy`); the weak identity holds for smooth tests without compact support
  (`IsDbarSob.weak_of_contDiff`, a cut-off argument).
* `IsDbarSob.mul_left`: the weak product rule `∂̄(P f) = P g + (∂̄P) f`, `P ∈ C^∞`.
* `phase_mul_eq_weak`: rung 3a's identity with `∂̄ f` replaced by the weak derivative `g`.
* `eLpNorm_cauchyT_phase_le_of_isDbarSob`: for `‖f‖ ≤ M` and `‖g‖_{L²} ≤ N`,
  `‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ sobConst ρ M N · |σ|^{-6/11}` for `|σ| ≥ 1` and **every**
  centre `z₀`; the constant sees `f` only through `(ρ, M, N)`, so it is uniform over families of
  `f` depending on `z₀`.
* `eLpNorm_conjCauchyT_phase_le_of_isDzSob`, `norm_dInv_phase_le_of_isDzSob`: the same for
  `∂⁻¹` on weak `∂`-Sobolev data (the form the remainder series uses).

On the rate: in rung 3a's split the derivative only enters through
`(2σ)⁻¹ ∂̄⁻¹(e^{2iσψ} h ∂̄f)` with `|h| ≤ (2δ)⁻¹`, so `‖∂̄f‖_{L²}` suffices and contributes
`|σ|⁻¹ δ⁻¹`, the same order as the existing `f ∂̄h` term. With `δ = |σ|^{-5/11}` this is
`|σ|^{-6/11}`: there is **no `O(1/b)` loss** for `∂f ∈ L^b`, and `b = 2` already gives `6/11`.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* E. Blåsten, O. Imanuvilov, M. Yamamoto, *Stability and uniqueness for a two-dimensional inverse
  boundary value problem for less regular potentials*, Inverse Probl. Imaging 9 (2015)
  (arXiv:1504.02207), Prop. 4.2 (the `W^{1,p}` oscillatory estimate this rung replaces).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

/-! ### The Cauchy transform of a test function on the whole plane -/

section Kernel

/-- The convolution kernel `k(t) = 1 / (π t)` of the Cauchy transform. -/
def cauchyConv (t : ℂ) : ℂ := cauchyKernel (t, 0)

theorem norm_cauchyConv (t : ℂ) : ‖cauchyConv t‖ = π⁻¹ * (dist t 0)⁻¹ :=
  norm_cauchyKernel (t, 0)

theorem measurable_cauchyConv : Measurable cauchyConv :=
  isCauchyType_cauchyKernel.meas.comp (measurable_id.prodMk measurable_const)

theorem integrableOn_cauchyConv_ball (R : ℝ) :
    IntegrableOn cauchyConv (Metric.ball 0 R) := by
  refine ⟨measurable_cauchyConv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball]
  have h := lintegral_ball_inv_dist 0 R
  calc ∫⁻ t, (Metric.ball (0 : ℂ) R).indicator (fun t => ‖cauchyConv t‖ₑ) t
      = ∫⁻ t, ENNReal.ofReal π⁻¹ *
          (Metric.ball (0 : ℂ) R).indicator (fun ζ => ENNReal.ofReal (dist ζ 0)⁻¹) t := by
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Metric.ball (0 : ℂ) R
        · rw [indicator_of_mem ht, indicator_of_mem ht, ← ofReal_norm, norm_cauchyConv,
            ENNReal.ofReal_mul (inv_nonneg.2 pi_pos.le)]
        · simp [indicator_of_notMem ht]
    _ < ⊤ := by
        rw [lintegral_const_mul _ ((by fun_prop : Measurable fun ζ : ℂ =>
          ENNReal.ofReal (dist ζ 0)⁻¹).indicator measurableSet_ball), h]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem locallyIntegrable_cauchyConv : LocallyIntegrable cauchyConv := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  exact (integrableOn_cauchyConv_ball R).mono_set hR

/-- `L(a, b) = a b` as a real bilinear map. -/
abbrev mulL : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

variable {ψ : ℂ → ℂ}

/-- The Cauchy transform of `ψ` over the whole plane, `Cψ(x) = ∫ ψ(ζ) / (π (x - ζ)) dζ`. -/
def wholeCauchy (ψ : ℂ → ℂ) (x : ℂ) : ℂ := ∫ ζ, cauchyKernel (x, ζ) * ψ ζ

theorem wholeCauchy_eq_convolution (ψ : ℂ → ℂ) :
    wholeCauchy ψ = cauchyConv ⋆[mulL, volume] ψ := by
  ext x
  rw [convolution_def, wholeCauchy]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun t => cauchyConv t * ψ (x - t)) volume x]
  congr 1; ext ζ
  simp [cauchyConv, cauchyKernel]

theorem contDiff_wholeCauchy {n : ℕ∞} (hψ : ContDiff ℝ n ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ n (wholeCauchy ψ) := by
  rw [wholeCauchy_eq_convolution]
  exact hc.contDiff_convolution_right mulL locallyIntegrable_cauchyConv hψ

/-- `∂̄ Cψ = ψ` for `ψ ∈ C¹_c`. -/
theorem dbar_wholeCauchy (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x : ℂ) :
    dbar (wholeCauchy ψ) x = ψ x := by
  have hD := hc.hasFDerivAt_convolution_right mulL locallyIntegrable_cauchyConv hψ x
  rw [← wholeCauchy_eq_convolution] at hD
  have hcf : HasCompactSupport (fderiv ℝ ψ) := hc.fderiv ℝ
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have happ : ∀ v : ℂ, fderiv ℝ (wholeCauchy ψ) x v =
      ∫ t, cauchyConv t * fderiv ℝ ψ (x - t) v := by
    intro v
    rw [hD.fderiv, convolution_precompR_apply mulL locallyIntegrable_cauchyConv hcf hcont,
      convolution_def]
    rfl
  have hi : ∀ v : ℂ, Integrable (fun t => cauchyConv t * fderiv ℝ ψ (x - t) v) := by
    intro v
    have hcv : HasCompactSupport (fun a => fderiv ℝ ψ a v) :=
      hcf.comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
    have := hcv.convolutionExists_right mulL locallyIntegrable_cauchyConv
      (hcont.clm_apply continuous_const) x
    simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using this
  have e1 : dbar (wholeCauchy ψ) x = ∫ t, cauchyConv t * dbar ψ (x - t) := by
    rw [dbar, happ, happ, ← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul _),
      ← integral_const_mul]
    congr 1; ext t; simp only [dbar]; ring
  rw [e1, ← integral_sub_left_eq_self (fun t => cauchyConv t * dbar ψ (x - t)) volume x]
  simp only [sub_sub_cancel]
  have e2 : ∀ ζ, cauchyConv (x - ζ) * dbar ψ ζ = -(cauchyKernel (ζ, x) * dbar ψ ζ) := by
    intro ζ; rw [cauchyKernel_swap ζ x, neg_mul, neg_neg]; simp [cauchyConv, cauchyKernel]
  simp_rw [e2]
  rw [integral_neg, integral_cauchyKernel_mul_dbar hψ hc x, neg_neg]

end Kernel

/-! ### Weak `∂̄`-Sobolev data -/

/-- **Weak `∂̄`-Sobolev data on `D_ρ`**: `f` is bounded and a.e.-strongly measurable, `f` and `g`
vanish outside a closed ball `{|z| ≤ r}` with `r < ρ`, `g ∈ L²(ℂ)`, and `∂̄ f = g` weakly:
`∫ f ∂̄φ = -∫ g φ` for every `φ ∈ C_c^∞(ℂ)`. -/
structure IsDbarSob (ρ : ℝ) (f g : ℂ → ℂ) : Prop where
  aesm : AEStronglyMeasurable f
  bound : ∃ M, ∀ z, ‖f z‖ ≤ M
  support : ∃ r, r < ρ ∧ ∀ z, r < ‖z‖ → f z = 0 ∧ g z = 0
  memLp : MemLp g 2
  weak : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ z, f z * dbar φ z = -∫ z, g z * φ z

section Weak
variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem IsDbarSob.eq_zero_of_notMem (hf : IsDbarSob ρ f g) {z : ℂ} (hz : z ∉ disc ρ) :
    f z = 0 ∧ g z = 0 := by
  obtain ⟨r, hr, h⟩ := hf.support
  refine h z ?_
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
  linarith

/-- The weak identity extends to smooth tests **without** compact support (cut-off argument). -/
theorem IsDbarSob.weak_of_contDiff (hf : IsDbarSob ρ f g) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ∫ z, f z * dbar φ z = -∫ z, g z * φ z := by
  obtain ⟨r, -, hr⟩ := hf.support
  set R : ℝ := max r 0 + 1 with hR
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, by positivity, by linarith⟩
  set Φ : ℂ → ℂ := fun z => (χ z : ℂ) * φ z with hΦ
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (fun z => (χ z : ℂ)) :=
    ofRealCLM.contDiff.comp χ.contDiff
  have hΦd : ContDiff ℝ (⊤ : ℕ∞) Φ := hχc.mul hφ
  have hΦc : HasCompactSupport Φ :=
    (χ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  have h := hf.weak Φ hΦd hΦc
  have hin : ∀ z, ‖z‖ ≤ r → Φ =ᶠ[𝓝 z] φ := by
    intro z hz
    have hmem : Metric.ball (0 : ℂ) R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left r 0])
    filter_upwards [hmem] with w hw
    change (χ w : ℂ) * φ w = φ w
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
    simp
  have e1 : ∀ z, f z * dbar Φ z = f z * dbar φ z := by
    intro z
    by_cases hz : ‖z‖ ≤ r
    · rw [dbar, dbar, (hin z hz).fderiv_eq]
    · rw [(hr z (lt_of_not_ge hz)).1, zero_mul, zero_mul]
  have e2 : ∀ z, g z * Φ z = g z * φ z := by
    intro z
    by_cases hz : ‖z‖ ≤ r
    · rw [(hin z hz).eq_of_nhds]
    · rw [(hr z (lt_of_not_ge hz)).2, zero_mul, zero_mul]
  simp_rw [e1, e2] at h
  exact h

theorem IsDbarSob.memLp_disc (hf : IsDbarSob ρ f g) : MemLp g 2 (μD ρ) :=
  hf.memLp.restrict _

theorem IsDbarSob.memLp_f (hf : IsDbarSob ρ f g) : MemLp f 2 (μD ρ) := by
  obtain ⟨M, hM⟩ := hf.bound
  exact MemLp.of_bound hf.aesm.restrict M (Eventually.of_forall hM)

/-- **Weak Cauchy–Pompeiu.** If `∂̄ H = G` weakly with `H` bounded, `G ∈ L²` and both supported in
a closed ball inside `D_ρ`, then `∂̄⁻¹ G = H` a.e. on `D_ρ`. Proof by duality against
`C_c^∞(D_ρ)`: the transpose of `∂̄⁻¹` maps `ψ` to `-Cψ` (`wholeCauchy`), and `∂̄ Cψ = ψ`. -/
theorem IsDbarSob.cauchyT_ae_eq (hf : IsDbarSob ρ f g) : cauchyT ρ g =ᵐ[μD ρ] f := by
  have hgD := hf.memLp_disc
  have hfD := hf.memLp_f
  have huD : MemLp (cauchyT ρ g) 2 (μD ρ) :=
    (memLp_kernelApply_of_isSchurKernel (isCauchyType_cauchyKernel.isSchurKernel ρ) hgD).1
  have hU : IsOpen (disc ρ) := Metric.isOpen_ball
  have hint : IntegrableOn (fun z => cauchyT ρ g z - f z) (disc ρ) :=
    (huD.sub hfD).integrable one_le_two
  have key : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, cauchyT ρ g z * ψ z ∂μD ρ = ∫ z, f z * ψ z ∂μD ρ := by
    intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hψ1.continuous.bounded_above_of_compact_support hc
    set gl := hgD.toLp g
    have hcongr : ∀ z, cauchyT ρ g z = kernelApply (μD ρ) cauchyKernel gl z := fun z =>
      integral_congr_ae (by filter_upwards [hgD.coeFn_toLp] with ζ hζ; rw [hζ])
    have h1 : ∫ z, cauchyT ρ g z * ψ z ∂μD ρ = ∫ z, dbarInv ρ gl z * ψ z ∂μD ρ := by
      refine integral_congr_ae ?_
      filter_upwards [dbarInv_ae_eq (ρ := ρ) gl] with z hz
      rw [hz, hcongr]; rfl
    rw [h1, dbarInv, integral_schurOp_mul isCauchyType_cauchyKernel ρ gl hψ1.continuous.measurable
      hC]
    have hin : ∀ ζ, ∫ z, cauchyKernel (z, ζ) * ψ z ∂μD ρ = -wholeCauchy ψ ζ := by
      intro ζ
      rw [integral_disc_eq_integral (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), mul_zero]), wholeCauchy,
        ← integral_neg]
      congr 1; ext z; rw [cauchyKernel_swap, neg_mul]
    simp_rw [hin]
    have h2 : ∫ ζ, gl ζ * -wholeCauchy ψ ζ ∂μD ρ = -∫ ζ, g ζ * wholeCauchy ψ ζ := by
      have e : ∫ ζ, gl ζ * -wholeCauchy ψ ζ ∂μD ρ = ∫ ζ, -(g ζ * wholeCauchy ψ ζ) ∂μD ρ :=
        integral_congr_ae (by filter_upwards [hgD.coeFn_toLp] with ζ hζ; rw [hζ]; ring)
      rw [e, integral_disc_eq_integral (fun ζ hζ => by
        rw [(hf.eq_zero_of_notMem hζ).2]; simp), integral_neg]
    rw [h2, ← hf.weak_of_contDiff (contDiff_wholeCauchy hψ hc)]
    simp_rw [dbar_wholeCauchy hψ1 hc]
    rw [integral_disc_eq_integral (fun z hz => by rw [(hf.eq_zero_of_notMem hz).1, zero_mul])]
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hint.locallyIntegrableOn (fun φ hφ hc hs => by
      set ψ : ℂ → ℂ := fun z => (φ z : ℂ)
      have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := ofRealCLM.contDiff.comp hφ
      have hψc : HasCompactSupport ψ := hc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
      have hψs : tsupport ψ ⊆ disc ρ :=
        (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) (by simp) φ).trans hs
      have hk := key ψ hψ hψc hψs
      have e : ∀ z, φ z • (cauchyT ρ g z - f z) = ψ z * cauchyT ρ g z - ψ z * f z := by
        intro z; simp only [ψ, Complex.real_smul]; ring
      simp_rw [e]
      have hi1 : Integrable (fun z => ψ z * cauchyT ρ g z) (μD ρ) := by
        obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
        exact (huD.integrable one_le_two).bdd_mul hψ.continuous.aestronglyMeasurable
          (Eventually.of_forall hC)
      have hi2 : Integrable (fun z => ψ z * f z) (μD ρ) := by
        obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
        exact (hfD.integrable one_le_two).bdd_mul hψ.continuous.aestronglyMeasurable
          (Eventually.of_forall hC)
      rw [← integral_disc_eq_integral (g := fun z => ψ z * cauchyT ρ g z - ψ z * f z)
        (fun z hz => by simp [ψ, image_eq_zero_of_notMem_tsupport fun h => hz (hs h)])]
      rw [integral_sub hi1 hi2]
      simp_rw [mul_comm (ψ _)]
      rw [hk, sub_self])
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [hae] with z hz hzU
  exact sub_eq_zero.1 (hz hzU)

end Weak

/-! ### Integrability and the product rule -/

section Product
variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem integrable_of_eq_zero_of_memLp {u : ℂ → ℂ} {r : ℝ} (hr : ∀ z, r < ‖z‖ → u z = 0)
    (hu : MemLp u 2) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h : IntegrableOn u (Metric.closedBall 0 r) := (hu.restrict _).integrable one_le_two
  refine h.integrable_of_forall_notMem_eq_zero fun z hz => hr z ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hz

theorem memLp_of_bound_of_eq_zero {u : ℂ → ℂ} (hu : AEStronglyMeasurable u) {r C : ℝ}
    (hr : ∀ z, r < ‖z‖ → u z = 0) (hC : ∀ z, ‖u z‖ ≤ C) (p : ℝ≥0∞) : MemLp u p := by
  have hK : MemLp ((Metric.closedBall (0 : ℂ) r).indicator (fun _ => (C : ℂ))) p :=
    memLp_indicator_const p (measurableSet_closedBall (x := (0 : ℂ)) (ε := r)).nullMeasurableSet _
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := r)).ne)
  refine hK.of_le hu (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r
  · rw [indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs]
    exact (hC z).trans (le_abs_self C)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    rw [hr z hz, norm_zero]; exact norm_nonneg _

theorem IsDbarSob.memLp_f_all (hf : IsDbarSob ρ f g) (p : ℝ≥0∞) : MemLp f p := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨r, -, hr⟩ := hf.support
  exact memLp_of_bound_of_eq_zero hf.aesm (fun z hz => (hr z hz).1) hM p

theorem IsDbarSob.integrable_f (hf : IsDbarSob ρ f g) : Integrable f :=
  memLp_one_iff_integrable.1 (hf.memLp_f_all 1)

theorem IsDbarSob.integrable_g (hf : IsDbarSob ρ f g) : Integrable g := by
  obtain ⟨r, -, hr⟩ := hf.support
  exact integrable_of_eq_zero_of_memLp (fun z hz => (hr z hz).2) hf.memLp

theorem integrable_mul_of_compact {u w : ℂ → ℂ} (hu : Integrable u) (hw : Continuous w)
    (hwc : HasCompactSupport w) : Integrable (fun z => u z * w z) := by
  obtain ⟨C, hC⟩ := hw.bounded_above_of_compact_support hwc
  simpa [mul_comm] using hu.bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hC)

theorem exists_bound_closedBall {P : ℂ → ℂ} (hP : Continuous P) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖z‖ ≤ r → ‖P z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    hP.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz => (hC z ?_).trans (le_max_left _ _)⟩
  rwa [Metric.mem_closedBall, dist_zero_right]

/-- **Product rule** for weak `∂̄`: `∂̄(P f) = P g + (∂̄P) f` for smooth `P`. -/
theorem IsDbarSob.mul_left (hf : IsDbarSob ρ f g) {P : ℂ → ℂ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) :
    IsDbarSob ρ (fun z => P z * f z) (fun z => P z * g z + dbar P z * f z) := by
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨r, hrρ, hr⟩ := hf.support
  obtain ⟨C, hC0, hC⟩ := exists_bound_closedBall hP.continuous r
  obtain ⟨C', hC'0, hC'⟩ := exists_bound_closedBall (continuous_dbar hP1) r
  have hPf : ∀ z, ‖P z * f z‖ ≤ C * M := by
    intro z
    by_cases hz : ‖z‖ ≤ r
    · rw [norm_mul]; exact mul_le_mul (hC z hz) (hM z) (norm_nonneg _) hC0
    · rw [(hr z (lt_of_not_ge hz)).1, mul_zero, norm_zero]
      exact mul_nonneg hC0 ((norm_nonneg _).trans (hM 0))
  have hgm := hf.memLp.aestronglyMeasurable
  have m1 : MemLp (fun z => P z * g z) 2 := by
    refine (hf.memLp.const_mul (C : ℂ)).of_le
      (hP.continuous.aestronglyMeasurable.mul hgm) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
    by_cases hz : ‖z‖ ≤ r
    · exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
    · rw [(hr z (lt_of_not_ge hz)).2, norm_zero, mul_zero, mul_zero]
  have m2 : MemLp (fun z => dbar P z * f z) 2 := by
    refine memLp_of_bound_of_eq_zero (u := fun z => dbar P z * f z)
      ((continuous_dbar hP1).aestronglyMeasurable.mul hf.aesm)
      (fun z hz => by rw [(hr z hz).1, mul_zero]) (C := C' * M) (fun z => ?_) 2
    by_cases hz : ‖z‖ ≤ r
    · rw [norm_mul]; exact mul_le_mul (hC' z hz) (hM z) (norm_nonneg _) hC'0
    · rw [(hr z (lt_of_not_ge hz)).1, mul_zero, norm_zero]
      exact mul_nonneg hC'0 ((norm_nonneg _).trans (hM 0))
  refine ⟨hP.continuous.aestronglyMeasurable.mul hf.aesm, ⟨C * M, hPf⟩,
    ⟨r, hrρ, fun z hz => ⟨by rw [(hr z hz).1, mul_zero], by rw [(hr z hz).1, (hr z hz).2]; ring⟩⟩,
    m1.add m2, ?_⟩
  intro φ hφ hc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hPφ : ContDiff ℝ (⊤ : ℕ∞) (fun z => P z * φ z) := hP.mul hφ
  have hPφc : HasCompactSupport (fun z => P z * φ z) := hc.mul_left
  have hw := hf.weak _ hPφ hPφc
  have hprod : ∀ z, dbar (fun w => P w * φ w) z = P z * dbar φ z + φ z * dbar P z := fun z =>
    dbar_mul ((hP1.differentiable one_ne_zero) z) ((hφ1.differentiable one_ne_zero) z)
  simp_rw [hprod] at hw
  have hdc : HasCompactSupport (dbar φ) :=
    hc.mono' fun z hz => by by_contra h; exact hz (dbar_eq_zero_of_notMem h)
  have i1 : Integrable (fun z => f z * (P z * dbar φ z)) :=
    integrable_mul_of_compact hf.integrable_f (hP1.continuous.mul (continuous_dbar hφ1))
      hdc.mul_left
  have i2 : Integrable (fun z => f z * (φ z * dbar P z)) :=
    integrable_mul_of_compact hf.integrable_f (hφ1.continuous.mul (continuous_dbar hP1))
      hc.mul_right
  have i3 : Integrable (fun z => g z * (P z * φ z)) :=
    integrable_mul_of_compact hf.integrable_g (hP1.continuous.mul hφ1.continuous) hPφc
  have hsplit : ∫ z, f z * (P z * dbar φ z + φ z * dbar P z) =
      (∫ z, f z * (P z * dbar φ z)) + ∫ z, f z * (φ z * dbar P z) := by
    rw [show (fun z => f z * (P z * dbar φ z + φ z * dbar P z)) = fun z =>
      f z * (P z * dbar φ z) + f z * (φ z * dbar P z) from by ext z; ring]
    exact integral_add i1 i2
  have hR : ∫ z, (P z * g z + dbar P z * f z) * φ z =
      (∫ z, g z * (P z * φ z)) + ∫ z, f z * (φ z * dbar P z) := by
    rw [show (fun z => (P z * g z + dbar P z * f z) * φ z) = fun z =>
      g z * (P z * φ z) + f z * (φ z * dbar P z) from by ext z; ring]
    exact integral_add i3 i2
  have hL : ∫ z, P z * f z * dbar φ z = ∫ z, f z * (P z * dbar φ z) := by
    congr 1; ext z; ring
  rw [hL, hR]
  linear_combination (-1 : ℂ) * hsplit + hw

end Product

/-! ### Linearity of `∂̄⁻¹` on `L²(D_ρ)` at the level of functions -/

section Linear
variable {ρ : ℝ}

theorem cauchyT_ae_eq_dbarInv {u : ℂ → ℂ} (hu : MemLp u 2 (μD ρ)) :
    cauchyT ρ u =ᵐ[μD ρ] dbarInv ρ (hu.toLp u) := by
  filter_upwards [dbarInv_ae_eq (ρ := ρ) (hu.toLp u)] with z hz
  rw [hz]
  exact integral_congr_ae (by filter_upwards [hu.coeFn_toLp] with ζ hζ; rw [hζ])

theorem cauchyT_add_ae {u v : ℂ → ℂ} (hu : MemLp u 2 (μD ρ)) (hv : MemLp v 2 (μD ρ)) :
    cauchyT ρ (fun z => u z + v z) =ᵐ[μD ρ] fun z => cauchyT ρ u z + cauchyT ρ v z := by
  have huv : MemLp (fun z => u z + v z) 2 (μD ρ) := hu.add hv
  have e : huv.toLp (fun z => u z + v z) = hu.toLp u + hv.toLp v := MemLp.toLp_add hu hv
  filter_upwards [cauchyT_ae_eq_dbarInv huv, cauchyT_ae_eq_dbarInv hu, cauchyT_ae_eq_dbarInv hv,
    Lp.coeFn_add (dbarInv ρ (hu.toLp u)) (dbarInv ρ (hv.toLp v))] with z h1 h2 h3 h4
  rw [h1, h2, h3, e, map_add, h4, Pi.add_apply]

theorem cauchyT_const_mul (c : ℂ) (u : ℂ → ℂ) :
    cauchyT ρ (fun z => c * u z) = fun z => c * cauchyT ρ u z := by
  ext z
  simp only [cauchyT, kernelApply]
  rw [← integral_const_mul]
  congr 1; ext ζ; ring

end Linear

/-! ### The decay estimate -/

section Decay
variable {ρ : ℝ} {f g : ℂ → ℂ} {z₀ : ℂ} {σ δ : ℝ}

/-- The smooth multiplier `P = e^{2iσψ} h` of the integration by parts. -/
def ibpP (z₀ : ℂ) (σ δ : ℝ) (ζ : ℂ) : ℂ := bukhgeimPhase z₀ σ ζ * regInv z₀ δ ζ

theorem contDiff_ibpP (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (ibpP z₀ σ δ) :=
  ((contDiff_bukhgeimPhase z₀ σ).mul (contDiff_regInv z₀ hδ)).of_le le_top

/-- The weak-derivative term `e^{2iσψ} (h g + f ∂̄h)` (`g` stands for `∂̄ f`). -/
def derivTermW (z₀ : ℂ) (σ δ : ℝ) (f g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  bukhgeimPhase z₀ σ ζ * (regInv z₀ δ ζ * g ζ + f ζ * dbar (regInv z₀ δ) ζ)

/-- **The weak integration-by-parts identity**: with `G = P g + (∂̄P) f` the weak `∂̄` of
`P f`, `e^{2iσψ} f = -(2σ)⁻¹ G + concTerm + (2σ)⁻¹ derivTermW`, pointwise. -/
theorem phase_mul_eq_weak (hσ : σ ≠ 0) (hδ : 0 < δ) (ζ : ℂ) :
    bukhgeimPhase z₀ σ ζ * f ζ =
      -(2 * σ : ℂ)⁻¹ * (ibpP z₀ σ δ ζ * g ζ + dbar (ibpP z₀ σ δ) ζ * f ζ) +
        concTerm z₀ σ δ f ζ + (2 * σ : ℂ)⁻¹ * derivTermW z₀ σ δ f g ζ := by
  have hE : DifferentiableAt ℝ (bukhgeimPhase z₀ σ) ζ :=
    (contDiff_bukhgeimPhase z₀ σ).differentiable (by simp) ζ
  have hdP : dbar (ibpP z₀ σ δ) ζ = bukhgeimPhase z₀ σ ζ * dbar (regInv z₀ δ) ζ +
      regInv z₀ δ ζ * (-2 * σ * conj (ζ - z₀) * bukhgeimPhase z₀ σ ζ) := by
    have e : ibpP z₀ σ δ = fun w => bukhgeimPhase z₀ σ w * regInv z₀ δ w := rfl
    rw [e, dbar_mul hE (differentiableAt_regInv z₀ hδ ζ), dbar_bukhgeimPhase]
  have hA := regInv_mul_conj z₀ hδ ζ
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  rw [hdP]
  unfold concTerm derivTermW ibpP
  field_simp
  linear_combination (-(2 * (σ : ℂ)) * bukhgeimPhase z₀ σ ζ * f ζ) * hA

/-- **Weak Bukhgeim decay, explicit form.** For `∂̄ f = g` weakly (`IsDbarSob`), `‖f‖ ≤ M`,
`‖g‖_{L²} ≤ N`, and `δ, L > 0`, `‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)}` is bounded by rung 3a's explicit
sum with `sup |∂̄f| · √π ρ` replaced by `N`, uniformly in the centre `z₀`. -/
theorem eLpNorm_cauchyT_phase_le_explicit_weak (hρ : 0 < ρ) (hσ : σ ≠ 0) (hδ : 0 < δ) {L : ℝ}
    (hL : 0 < L) (hf : IsDbarSob ρ f g) {M : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M) {N : ℝ}
    (hN0 : 0 ≤ N) (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤ ENNReal.ofReal
      ((2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹ * (√π * ρ)) +
        √(24 * ρ * L) * (M * δ ^ 2 * √radialConst / δ) +
        4 * ρ * (M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ)) +
        (2 * |σ|)⁻¹ * (4 * ρ * ((2 * δ)⁻¹ * N + M * √radialConst / δ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc0 := radialConst_nonneg
  set P := ibpP z₀ σ δ
  set G : ℂ → ℂ := fun ζ => P ζ * g ζ + dbar P ζ * f ζ
  set H : ℂ → ℂ := fun ζ => P ζ * f ζ
  have hH : IsDbarSob ρ H G := hf.mul_left (contDiff_ibpP hδ)
  have hTG := hH.cauchyT_ae_eq
  have hEm := measurable_bukhgeimPhase z₀ σ
  have hfD : AEStronglyMeasurable f (μD ρ) := hf.aesm.restrict
  have hgD : MemLp g 2 (μD ρ) := hf.memLp_disc
  -- measurability and `L²` membership of the pieces
  have hcmeas : AEStronglyMeasurable (concTerm z₀ σ δ f) (μD ρ) :=
    ((hEm.aestronglyMeasurable.mul hfD).mul
      (continuous_const.mul (continuous_bracketC_inv z₀ hδ)).aestronglyMeasurable)
  have hcb := norm_concTerm_le_const (z₀ := z₀) (σ := σ) hM hδ
  have hcm : MemLp (concTerm z₀ σ δ f) 2 (μD ρ) :=
    MemLp.of_bound hcmeas M (Eventually.of_forall hcb)
  have hGm : MemLp G 2 (μD ρ) := hH.memLp_disc
  set D1 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (regInv z₀ δ ζ * g ζ)
  set D2 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ * dbar (regInv z₀ δ) ζ)
  have hr1 : ContDiff ℝ 1 (regInv z₀ δ) := (contDiff_regInv z₀ hδ).of_le le_top
  have hD1m : AEStronglyMeasurable D1 (μD ρ) :=
    hEm.aestronglyMeasurable.mul (hr1.continuous.aestronglyMeasurable.mul hgD.aestronglyMeasurable)
  have hD2m : AEStronglyMeasurable D2 (μD ρ) :=
    hEm.aestronglyMeasurable.mul (hfD.mul (continuous_dbar hr1).aestronglyMeasurable)
  have hD1le : ∀ ζ, ‖D1 ζ‖ ≤ (2 * δ)⁻¹ * ‖g ζ‖ := fun ζ => by
    simp only [D1, norm_mul, norm_bukhgeimPhase, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_regInv_le z₀ hδ ζ) (norm_nonneg _)
  have hD2le : ∀ ζ, ‖D2 ζ‖ ≤ M * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := fun ζ => by
    simp only [D2, norm_mul, norm_bukhgeimPhase, one_mul]
    exact mul_le_mul (hM ζ) (norm_dbar_regInv_le z₀ hδ ζ) (norm_nonneg _) hM0
  have hD1L : MemLp D1 2 (μD ρ) :=
    (hgD.const_mul (((2 * δ)⁻¹ : ℝ) : ℂ)).of_le hD1m (Eventually.of_forall fun ζ => by
      refine (hD1le ζ).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)])
  have hD2L : MemLp D2 2 (μD ρ) :=
    MemLp.of_bound hD2m (M * (δ ^ 2)⁻¹) (Eventually.of_forall fun ζ =>
      (hD2le ζ).trans (by gcongr; nlinarith [sq_nonneg ‖ζ - z₀‖]))
  have hDe : derivTermW z₀ σ δ f g = fun ζ => D1 ζ + D2 ζ := by
    ext ζ; simp only [derivTermW, D1, D2]; ring
  have hDm : MemLp (derivTermW z₀ σ δ f g) 2 (μD ρ) := by rw [hDe]; exact hD1L.add hD2L
  -- the decomposition
  set c : ℂ := (2 * σ : ℂ)⁻¹
  set A2 := (Metric.ball z₀ L).indicator (concTerm z₀ σ δ f)
  set A3 := (Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f)
  have hA2 : MemLp A2 2 (μD ρ) := hcm.indicator measurableSet_ball.nullMeasurableSet
  have hA3 : MemLp A3 2 (μD ρ) := hcm.indicator measurableSet_ball.compl.nullMeasurableSet
  have hsum : (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun ζ => (((-c) * G ζ + A2 ζ) + A3 ζ) + c * derivTermW z₀ σ δ f g ζ := by
    ext ζ
    rw [phase_mul_eq_weak (g := g) hσ hδ ζ,
      ← indicator_self_add_compl_apply (Metric.ball z₀ L) (concTerm z₀ σ δ f) ζ]
    ring
  have m1 : MemLp (fun ζ => (-c) * G ζ) 2 (μD ρ) := hGm.const_mul _
  have m12 : MemLp (fun ζ => (-c) * G ζ + A2 ζ) 2 (μD ρ) := m1.add hA2
  have m123 : MemLp (fun ζ => ((-c) * G ζ + A2 ζ) + A3 ζ) 2 (μD ρ) := m12.add hA3
  have m4 : MemLp (fun ζ => c * derivTermW z₀ σ δ f g ζ) 2 (μD ρ) := hDm.const_mul _
  have hae : cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =ᵐ[μD ρ]
      (fun z => -c * H z) + cauchyT ρ A2 + cauchyT ρ A3 +
        (fun z => c * cauchyT ρ (derivTermW z₀ σ δ f g) z) := by
    rw [hsum]
    filter_upwards [cauchyT_add_ae m123 m4, cauchyT_add_ae m12 hA3, cauchyT_add_ae m1 hA2, hTG]
      with z h1 h2 h3 h4
    rw [h1, h2, h3, cauchyT_const_mul, cauchyT_const_mul]
    simp only [Pi.add_apply]
    rw [h4]
  rw [eLpNorm_congr_ae hae]
  -- the four bounds
  have b1 : eLpNorm (fun z => -c * H z) 2 (μD ρ) ≤
      ENNReal.ofReal ((2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹ * (√π * ρ))) := by
    have hHm : AEStronglyMeasurable H (μD ρ) :=
      (contDiff_ibpP hδ).continuous.aestronglyMeasurable.mul hfD
    have hHb : ∀ ζ, ‖H ζ‖ ≤ M * (2 * δ)⁻¹ := fun ζ => by
      simp only [H, P, ibpP, norm_mul, norm_bukhgeimPhase, one_mul]
      rw [mul_comm]
      exact mul_le_mul (hM ζ) (norm_regInv_le z₀ hδ ζ) (norm_nonneg _) hM0
    have := eLpNorm_cmul_le (ρ := ρ) (-c) (eLpNorm_le_of_bound hρ.le hHm (by positivity) hHb)
    rwa [norm_neg, norm_cinv] at this
  have b2 : eLpNorm (cauchyT ρ A2) 2 (μD ρ) ≤
      ENNReal.ofReal (√(24 * ρ * L) * (M * δ ^ 2 * √radialConst / δ)) := by
    refine (eLpNorm_cauchyT_ball_le hρ.le z₀ hL hcm).trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    exact eLpNorm_le_of_radial hcmeas z₀ hδ (by positivity) (norm_concTerm_le hM hδ)
  have b3 : eLpNorm (cauchyT ρ A3) 2 (μD ρ) ≤
      ENNReal.ofReal (4 * ρ * (M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ))) := by
    refine (eLpNorm_cauchyT_le hA3).trans ?_
    rw [ENNReal.ofReal_mul (q := M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ)) (by positivity)]
    gcongr
    refine eLpNorm_le_of_bound hρ.le
      (hcmeas.indicator (measurableSet_ball (x := z₀) (ε := L)).compl)
      (by positivity) fun ζ => ?_
    by_cases hζ : ζ ∈ Metric.ball z₀ L
    · rw [indicator_of_notMem (fun h : ζ ∈ (Metric.ball z₀ L)ᶜ => h hζ), norm_zero]; positivity
    · rw [indicator_of_mem (show ζ ∈ (Metric.ball z₀ L)ᶜ from hζ)]
      exact norm_concTerm_le_of_notMem hM hδ hL hζ
  have b4 : eLpNorm (fun z => c * cauchyT ρ (derivTermW z₀ σ δ f g) z) 2 (μD ρ) ≤
      ENNReal.ofReal ((2 * |σ|)⁻¹ * (4 * ρ * ((2 * δ)⁻¹ * N + M * √radialConst / δ))) := by
    rw [← norm_cinv]
    refine eLpNorm_cmul_le _ ?_
    refine (eLpNorm_cauchyT_le hDm).trans ?_
    rw [ENNReal.ofReal_mul (q := (2 * δ)⁻¹ * N + M * √radialConst / δ) (by positivity)]
    gcongr
    rw [hDe, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hD1m (Eventually.of_forall hD1le) 2).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact (eLpNorm_mono_measure g Measure.restrict_le_self).trans hN
    · exact eLpNorm_le_of_radial hD2m z₀ hδ hM0 hD2le
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ b4)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ b3)
  exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)

/-- The constant of the weak decay bound, as a function of `sup |f| ≤ M` and `‖∂̄f‖_{L²} ≤ N`
(rung 3a's `decayConst` with `sup |∂̄ f| · √π ρ` replaced by `N`). -/
def sobConst (ρ M N : ℝ) : ℝ :=
  M / 4 * (√π * ρ) + √(24 * ρ) * M * √radialConst + 4 * ρ * M * (√π * ρ) +
    2 * ρ * (N / 2 + M * √radialConst)

theorem sobConst_nonneg {ρ M N : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ sobConst ρ M N := by
  have := radialConst_nonneg
  unfold sobConst; positivity

/-- **Bukhgeim decay for weak `∂̄`-Sobolev data, explicit constant.** If `∂̄ f = g` weakly with
`f` bounded by `M`, `‖g‖_{L²} ≤ N`, both supported in a closed ball inside `D_ρ`, then for every
centre `z₀` and every `|σ| ≥ 1`,
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ sobConst ρ M N · |σ|^{-6/11}`.
The constant depends on `f` only through `(ρ, M, N)`, so the bound is uniform over any family
of such `f` (in particular over `f` depending on `z₀`). -/
theorem eLpNorm_cauchyT_phase_le_of_isDbarSob (hρ : 0 < ρ) (hf : IsDbarSob ρ f g) {M : ℝ}
    (hM : ∀ ζ, ‖f ζ‖ ≤ M) {N : ℝ} (hN0 : 0 ≤ N) (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N)
    (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
      ENNReal.ofReal (sobConst ρ M N * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc0 := radialConst_nonneg
  have hs : 0 < |σ| := lt_of_lt_of_le one_pos hσ1
  have hσ : σ ≠ 0 := abs_pos.1 hs
  set u : ℝ := |σ| ^ (-(1 / 11 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hsu : |σ| = (u ^ 11)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have h6 : |σ| ^ (-(6 / 11 : ℝ)) = u ^ 6 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hb := eLpNorm_cauchyT_phase_le_explicit_weak (z₀ := z₀) hρ hσ (pow_pos hu0 5)
    (pow_pos hu0 2) hf hM hN0 hN
  refine hb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [h6, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le, hsu]
  unfold sobConst
  field_simp
  ring

/-- Existential form: one `K` for all centres and all `|σ| ≥ 1`. -/
theorem exists_eLpNorm_cauchyT_phase_le_of_isDbarSob (hρ : 0 < ρ) (hf : IsDbarSob ρ f g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
        ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  obtain ⟨M, hM⟩ := hf.bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set N : ℝ := (eLpNorm g 2 volume).toReal
  have hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N := by
    rw [ENNReal.ofReal_toReal hf.memLp.eLpNorm_ne_top]
  exact ⟨sobConst ρ M N, sobConst_nonneg hρ.le hM0 ENNReal.toReal_nonneg,
    fun σ hσ z₀ => eLpNorm_cauchyT_phase_le_of_isDbarSob hρ hf hM ENNReal.toReal_nonneg hN hσ z₀⟩

end Decay

/-! ### The `∂`-direction: weak `∂f ∈ L²` and `∂⁻¹` -/

/-- **Weak `∂`-Sobolev data on `D_ρ`**: as `IsDbarSob`, with `∂ f = g` weakly:
`∫ f ∂φ = -∫ g φ` for every `φ ∈ C_c^∞(ℂ)`. This is the class of `χ (A - A(z₀))` for
`A = ∂̄⁻¹ q` (rung R1: `∂ A = B q̃`). -/
structure IsDzSob (ρ : ℝ) (f g : ℂ → ℂ) : Prop where
  aesm : AEStronglyMeasurable f
  bound : ∃ M, ∀ z, ‖f z‖ ≤ M
  support : ∃ r, r < ρ ∧ ∀ z, r < ‖z‖ → f z = 0 ∧ g z = 0
  memLp : MemLp g 2
  weak : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ z, f z * dz φ z = -∫ z, g z * φ z

section Dz
variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem dz_conj {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (z : ℂ) :
    dz (fun w => conj (φ w)) z = conj (dbar φ z) := by
  have hψ : ContDiff ℝ 1 (fun w => conj (φ w)) := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hφ
  have h := dbar_conj hψ z
  simp only [conj_conj] at h
  rw [h, conj_conj]

theorem memLp_conj {u : ℂ → ℂ} {p : ℝ≥0∞} {μ : Measure ℂ} (hu : MemLp u p μ) :
    MemLp (fun z => conj (u z)) p μ :=
  hu.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun z => by rw [Complex.norm_conj])

/-- Conjugation swaps the two classes: weak `∂f = g` iff weak `∂̄ f̄ = ḡ`. -/
theorem IsDzSob.conj (hf : IsDzSob ρ f g) :
    IsDbarSob ρ (fun z => conj (f z)) (fun z => conj (g z)) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨r, hrρ, hr⟩ := hf.support
  refine ⟨Complex.continuous_conj.comp_aestronglyMeasurable hf.aesm,
    ⟨M, fun z => by rw [Complex.norm_conj]; exact hM z⟩,
    ⟨r, hrρ, fun z hz => by simp [(hr z hz).1, (hr z hz).2]⟩, memLp_conj hf.memLp, ?_⟩
  intro φ hφ hc
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun w => conj (φ w)) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hφ
  have hψc : HasCompactSupport (fun w => conj (φ w)) := hc.comp_left (map_zero _)
  have h := congrArg (starRingEnd ℂ) (hf.weak _ hψ hψc)
  rw [← integral_conj, map_neg, ← integral_conj] at h
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  simp_rw [dz_conj hφ1, map_mul, conj_conj] at h
  exact h

theorem eLpNorm_conj {u : ℂ → ℂ} {p : ℝ≥0∞} {μ : Measure ℂ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun z => conj (u z)) p μ = eLpNorm u p μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hu) hu
    (Eventually.of_forall fun _ => Complex.norm_conj _)

/-- **Bukhgeim decay for `∂⁻¹` on weak `∂`-Sobolev data, explicit constant**: if `∂ f = g`
weakly, `‖f‖ ≤ M`, `‖g‖_{L²} ≤ N`, then `‖∂⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ sobConst ρ M N ·
|σ|^{-6/11}` for every centre `z₀` and every `|σ| ≥ 1`. -/
theorem eLpNorm_conjCauchyT_phase_le_of_isDzSob (hρ : 0 < ρ) (hf : IsDzSob ρ f g) {M : ℝ}
    (hM : ∀ ζ, ‖f ζ‖ ≤ M) {N : ℝ} (hN0 : 0 ≤ N) (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N)
    {σ : ℝ} (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2
      (μD ρ) ≤ ENNReal.ofReal (sobConst ρ M N * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hg := hf.conj
  have h := eLpNorm_cauchyT_phase_le_of_isDbarSob hρ hg
    (fun ζ => by rw [Complex.norm_conj]; exact hM ζ) hN0
    (by rw [eLpNorm_conj hf.memLp.aestronglyMeasurable]; exact hN)
    (σ := -σ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  have he : kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun z => conj (cauchyT ρ (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) z) := by
    have hfun : (fun ζ => conj (bukhgeimPhase z₀ σ ζ * f ζ)) =
        fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ) := by
      ext ζ; rw [map_mul, ← bukhgeimPhase_neg]
    ext z
    rw [kernelApply_conjCauchyKernel, hfun]
  have hm : MemLp (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) 2 (μD ρ) :=
    MemLp.of_bound ((measurable_bukhgeimPhase z₀ (-σ)).aestronglyMeasurable.mul
      hg.aesm.restrict) M (Eventually.of_forall fun ζ => by
        rw [norm_mul, norm_bukhgeimPhase, one_mul, Complex.norm_conj]; exact hM ζ)
  refine le_trans (le_of_eq ?_) h
  rw [he, eLpNorm_conj (aestronglyMeasurable_cauchyT hm)]

/-- Existential form of the `∂⁻¹` decay. -/
theorem exists_eLpNorm_conjCauchyT_phase_le_of_isDzSob (hρ : 0 < ρ) (hf : IsDzSob ρ f g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2
        (μD ρ) ≤ ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  obtain ⟨M, hM⟩ := hf.bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set N : ℝ := (eLpNorm g 2 volume).toReal
  have hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N := by
    rw [ENNReal.ofReal_toReal hf.memLp.eLpNorm_ne_top]
  exact ⟨sobConst ρ M N, sobConst_nonneg hρ.le hM0 ENNReal.toReal_nonneg,
    fun σ hσ z₀ => eLpNorm_conjCauchyT_phase_le_of_isDzSob hρ hf hM ENNReal.toReal_nonneg hN
      hσ z₀⟩

/-- **Interface for rung R3**: the operator form, `‖∂⁻¹ y‖ ≤ sobConst ρ M N · |σ|^{-6/11}` for
the `L²(D_ρ)` class `y` of `e^{2iσψ} f`. -/
theorem norm_dInv_phase_le_of_isDzSob (hρ : 0 < ρ) (hf : IsDzSob ρ f g) {M : ℝ}
    (hM : ∀ ζ, ‖f ζ‖ ≤ M) {N : ℝ} (hN0 : 0 ≤ N) (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal N)
    {σ : ℝ} (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) (y : Lp ℂ 2 (μD ρ))
    (hy : y =ᵐ[μD ρ] (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) :
    ‖dInv ρ y‖ ≤ sobConst ρ M N * |σ| ^ (-(6 / 11 : ℝ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (sobConst_nonneg hρ.le hM0 hN0) (by positivity))
    (le_trans (le_of_eq ?_) (eLpNorm_conjCauchyT_phase_le_of_isDzSob hρ hf hM hN0 hN hσ1 z₀))
  refine eLpNorm_congr_ae ((dInv_ae_eq ρ y).trans (Eventually.of_forall fun z => ?_))
  simp only [kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ]

end Dz

/-! ### `C¹_c(D_ρ)` data are weak `∂̄`-Sobolev data -/

section Smooth
variable {ρ : ℝ} {f : ℂ → ℂ}

/-- Integration by parts: `∫ f ∂̄φ = -∫ (∂̄f) φ` for `f, φ ∈ C¹_c`. -/
theorem integral_mul_dbar_eq_neg {φ : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ z, f z * dbar φ z = -∫ z, dbar f z * φ z := by
  have hDf := hf.continuous_fderiv one_ne_zero
  have hDφ := hφ.continuous_fderiv one_ne_zero
  have ibp : ∀ v : ℂ, ∫ z, f z * fderiv ℝ φ z v = -∫ z, fderiv ℝ f z v * φ z := by
    intro v
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
    · exact ((hDf.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left
    · exact (hf.continuous.mul (hDφ.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hfc.mul_right
    · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have i1 : ∀ v : ℂ, Integrable (fun z => f z * fderiv ℝ φ z v) := fun v =>
    (hf.continuous.mul (hDφ.clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfc.mul_right
  have i2 : ∀ v : ℂ, Integrable (fun z => fderiv ℝ f z v * φ z) := fun v =>
    ((hDf.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have e1 : ∫ z, f z * dbar φ z =
      (1 / 2 : ℂ) * ((∫ z, f z * fderiv ℝ φ z 1) + I * ∫ z, f z * fderiv ℝ φ z I) := by
    rw [← integral_const_mul, ← integral_add (i1 1) ((i1 I).const_mul _), ← integral_const_mul]
    congr 1; ext z; simp only [dbar]; ring
  have e2 : ∫ z, dbar f z * φ z =
      (1 / 2 : ℂ) * ((∫ z, fderiv ℝ f z 1 * φ z) + I * ∫ z, fderiv ℝ f z I * φ z) := by
    rw [← integral_const_mul, ← integral_add (i2 1) ((i2 I).const_mul _), ← integral_const_mul]
    congr 1; ext z; simp only [dbar]; ring
  rw [e1, e2, ibp, ibp]
  ring

/-- **`C¹_c(D_ρ) ⊆` weak `∂̄`-Sobolev data**, with `g = ∂̄f`: the class of rung 3a embeds, so the
weak decay generalises it. -/
theorem isDbarSob_of_contDiff (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ disc ρ) : IsDbarSob ρ f (dbar f) := by
  obtain ⟨r, hrρ, hsub⟩ := exists_lt_subset_ball (isClosed_tsupport f) hfs
  have hout : ∀ z, r < ‖z‖ → z ∉ tsupport f := fun z hz h => by
    have := hsub h
    rw [Metric.mem_ball, dist_zero_right] at this
    linarith
  have hdc : HasCompactSupport (dbar f) :=
    hfc.mono' fun z hz => by by_contra h; exact hz (dbar_eq_zero_of_notMem h)
  refine ⟨hf.continuous.aestronglyMeasurable,
    hf.continuous.bounded_above_of_compact_support hfc,
    ⟨r, hrρ, fun z hz => ⟨image_eq_zero_of_notMem_tsupport (hout z hz),
      dbar_eq_zero_of_notMem (hout z hz)⟩⟩,
    (continuous_dbar hf).memLp_of_hasCompactSupport hdc, fun φ hφ hφc => ?_⟩
  exact integral_mul_dbar_eq_neg hf hfc (hφ.of_le (by exact_mod_cast le_top)) hφc

end Smooth

/-! ### `W^{1,b}` data, `b ≥ 2` -/

section Wb
variable {ρ : ℝ} {f g : ℂ → ℂ}

/-- On a bounded support, `L^b ⊆ L²` for `b ≥ 2`. -/
theorem memLp_two_of_memLp_of_eq_zero {b r : ℝ} (hb : 2 ≤ b) (hg : MemLp g (ENNReal.ofReal b))
    (hr : ∀ z, r < ‖z‖ → g z = 0) : MemLp g 2 := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal b := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hb
  have hR : MemLp g 2 (volume.restrict (Metric.closedBall 0 r)) :=
    (hg.restrict _).mono_exponent h2
  have hsupp : Function.support g ⊆ Metric.closedBall 0 r := fun z hz => by
    by_contra h
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
    exact hz (hr z h)
  have h : eLpNorm g 2 volume < ⊤ := by
    rw [← eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hsupp]
    exact hR.eLpNorm_lt_top
  exact h

/-- **`W^{1,b}` data (`b ≥ 2`), `∂` direction**: if `f` is bounded, `f` and `g` vanish outside
a closed ball inside `D_ρ`, `g ∈ L^b`, and `∂ f = g` weakly, then `f` satisfies `IsDzSob`, so
the `∂⁻¹` decay `|σ|^{-6/11}` holds uniformly in `z₀`. -/
theorem isDzSob_of_memLp {b : ℝ} (hb : 2 ≤ b) (hfm : AEStronglyMeasurable f)
    (hfb : ∃ M, ∀ z, ‖f z‖ ≤ M) (hs : ∃ r, r < ρ ∧ ∀ z, r < ‖z‖ → f z = 0 ∧ g z = 0)
    (hg : MemLp g (ENNReal.ofReal b))
    (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, f z * dz φ z = -∫ z, g z * φ z) : IsDzSob ρ f g := by
  obtain ⟨r, hrρ, hr⟩ := hs
  exact ⟨hfm, hfb, ⟨r, hrρ, hr⟩,
    memLp_two_of_memLp_of_eq_zero hb hg (fun z hz => (hr z hz).2), hw⟩

/-- The `∂̄` analogue of `isDzSob_of_memLp`. -/
theorem isDbarSob_of_memLp {b : ℝ} (hb : 2 ≤ b) (hfm : AEStronglyMeasurable f)
    (hfb : ∃ M, ∀ z, ‖f z‖ ≤ M) (hs : ∃ r, r < ρ ∧ ∀ z, r < ‖z‖ → f z = 0 ∧ g z = 0)
    (hg : MemLp g (ENNReal.ofReal b))
    (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, f z * dbar φ z = -∫ z, g z * φ z) : IsDbarSob ρ f g := by
  obtain ⟨r, hrρ, hr⟩ := hs
  exact ⟨hfm, hfb, ⟨r, hrρ, hr⟩,
    memLp_two_of_memLp_of_eq_zero hb hg (fun z hz => (hr z hz).2), hw⟩

end Wb

end MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

end
