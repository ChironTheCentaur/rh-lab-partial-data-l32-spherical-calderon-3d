/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D

/-!
# Cutoff (Green) representation of the Novikov kernel (NB-2a)

Rung NB-1 (`NovikovKernelConvolution3D`) shows that the Novikov kernel `q = G_ζ - Φ_k` (periodic
Faddeev kernel minus outgoing Helmholtz kernel) satisfies `(Δ + k²) q = 0` in distributions on
`B(0, L/2)`. This file turns that freeness into a representation of `q` through its values on a
shell only, with no derivative on `Φ_k`:

* `greenConv k f = f ∗ Φ_k`, the outgoing potential of a test function: smooth
  (`contDiff_greenConv`), derivatives fall on `f` (`dirDeriv_greenConv`, `laplacian_greenConv`),
  and `(Δ + k²)(f ∗ Φ_k) = -f` (`helmholtz_greenConv`, from the fundamental solution);
* `laplacian_mul`: `Δ(χ u) = (Δχ) u + 2 ∇χ · ∇u + χ Δu` in the frame `e3`;
* `cutoffSource k χ ψ y = 2 ∇χ(y) · (∇ψ ∗ Φ_k)(y) + Δχ(y) (ψ ∗ Φ_k)(y)`, and `cutoffSource_eq`:
  it is `∫ (2 ∇χ(y) · ∇ψ(x) + Δχ(y) ψ(x)) Φ_k(y - x) dx`;
* `cutoff_representation_of_free`: for any `q` integrable on `B(0, r)` and Helmholtz-free there,
  any cutoff `χ` (support in `B(0, r)`) equal to `1` on the support of the test function `ψ`,
  `∫ q ψ = ∫ q · cutoffSource k χ ψ`;
* `cutoffSource_eq_zero_of_eq_one`, `cutoff_representation_shell_of_free`: when `χ = 1` on
  `B(0, a)` the right side only sees `q` on the shell `a ≤ |y|`;
* `novikovKernel_cutoff_representation`, `novikovKernel_cutoff_representation_shell`: the same
  for the Novikov kernel `q = G_ζ - Φ_k` of NB-1.

This is the first half of rung NB-2 of the data-only Novikov route: NB-2b expands `Φ_k(y - x)`
for `y` on the shell and `x` in the inner ball in free plane waves (Weyl), face by face.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D

open MeasureTheory Filter Topology Set
open scoped Laplacian Convolution

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D

/-! ### Section 1: the outgoing potential of a test function -/

section GreenConv

theorem helmholtzGreen3D_neg (k : ℝ) (z : R3) :
    helmholtzGreen3D k (-z) = helmholtzGreen3D k z := by
  simp only [helmholtzGreen3D, norm_neg]

/-- The outgoing Helmholtz kernel is locally integrable on `ℝ³`. -/
theorem locallyIntegrable_helmholtzGreen3D (k : ℝ) :
    LocallyIntegrable (helmholtzGreen3D k) volume := by
  intro x
  refine ⟨Metric.ball (0 : R3) (‖x‖ + 1), Metric.isOpen_ball.mem_nhds ?_,
    integrableOn_helmholtzGreen3D_ball k (by positivity)⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- Outgoing Helmholtz potential of a test function: `(f ∗ Φ_k)(y) = ∫ f(x) Φ_k(y - x) dx`. -/
def greenConv (k : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] helmholtzGreen3D k

theorem greenConv_apply (k : ℝ) (f : R3 → ℂ) (y : R3) :
    greenConv k f y = ∫ x, f x * helmholtzGreen3D k (y - x) := by
  simp only [greenConv, convolution_def, ContinuousLinearMap.mul_apply']

theorem integrable_mul_green (k : ℝ) {f : R3 → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (y : R3) : Integrable (fun x => f x * helmholtzGreen3D k (y - x)) := by
  have h := hfc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) hf
    (locallyIntegrable_helmholtzGreen3D k) y
  simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using h

theorem contDiff_greenConv (k : ℝ) {f : R3 → ℂ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (hfc : HasCompactSupport f) : ContDiff ℝ n (greenConv k f) :=
  hfc.contDiff_convolution_left _ hf (locallyIntegrable_helmholtzGreen3D k)

/-- Derivatives of `f ∗ Φ_k` fall on `f`. -/
theorem fderiv_greenConv_apply (k : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x e : R3) :
    fderiv ℝ (greenConv k f) x e = greenConv k (fun t => fderiv ℝ f t e) x := by
  have h := hfc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hf
    (locallyIntegrable_helmholtzGreen3D k) x
  unfold greenConv
  rw [h.fderiv]
  have hex := (hfc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.mul ℝ ℂ).precompL R3) (hf.continuous_fderiv one_ne_zero)
    (locallyIntegrable_helmholtzGreen3D k) x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex, convolution_def]
  rfl

theorem dirDeriv_greenConv (k : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) :
    dirDeriv b j (greenConv k f) = greenConv k (dirDeriv b j f) :=
  funext fun x => fderiv_greenConv_apply k hf hfc x (b j)

theorem contDiff_dirDeriv_of_two (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dirDeriv b j f) := by
  unfold dirDeriv
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem dirDeriv2_greenConv (k : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) (x : R3) :
    dirDeriv2 b j (greenConv k f) x = greenConv k (dirDeriv2 b j f) x := by
  have hG : ContDiff ℝ 2 (greenConv k f) := contDiff_greenConv k hf hfc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [← fderiv_dirDeriv_apply b j hG x, dirDeriv_greenConv k hf1 hfc b j,
    fderiv_greenConv_apply k (contDiff_dirDeriv_of_two b j hf) (hasCompactSupport_dirDeriv b j hfc)
      x (b j)]
  congr 1
  funext t
  exact fderiv_dirDeriv_apply b j hf t

/-- `Δ(f ∗ Φ_k) = (Δf) ∗ Φ_k`. -/
theorem laplacian_greenConv (k : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (x : R3) :
    Δ (greenConv k f) x = greenConv k (Δ f) x := by
  rw [laplacian_eq_sum (greenConv k f), laplacian_eq_sum f]
  simp only [dirDeriv2_greenConv k hf hfc e3, greenConv_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ =>
    integrable_mul_green k (continuous_dirDeriv2 e3 j hf) (hasCompactSupport_dirDeriv2 e3 j hfc) x]

theorem greenConv_eq_integral_add (k : ℝ) (f : R3 → ℂ) (y : R3) :
    greenConv k f y = ∫ z, helmholtzGreen3D k z * f (y + z) := by
  rw [greenConv_apply, ← integral_add_left_eq_self (fun x => f x * helmholtzGreen3D k (y - x)) y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [show y - (y + z) = -z by abel, helmholtzGreen3D_neg, mul_comm]

theorem laplacian_comp_add_left (f : R3 → ℂ) (y z : R3) :
    Δ (fun w => f (y + w)) z = Δ f (y + z) := by
  rw [_root_.InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    _root_.InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_comp_add_left 2 y z]

/-- **The outgoing potential of a test function solves `(Δ + k²) u = -f`.** -/
theorem helmholtz_greenConv (k : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hfc : HasCompactSupport f) (y : R3) :
    Δ (greenConv k f) y + (k : ℂ) ^ 2 * greenConv k f y = -f y := by
  have hf2 := contDiff_two_of_top hf
  have hsum : Δ (greenConv k f) y + (k : ℂ) ^ 2 * greenConv k f y =
      greenConv k (fun x => Δ f x + (k : ℂ) ^ 2 * f x) y := by
    rw [laplacian_greenConv k hf2 hfc, greenConv_apply, greenConv_apply, greenConv_apply,
      ← integral_const_mul,
      ← integral_add (integrable_mul_green k (continuous_laplacian hf2)
        (hasCompactSupport_laplacian hfc) y)
        ((integrable_mul_green k hf.continuous hfc y).const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hcs : HasCompactSupport (fun w => f (y + w)) :=
    hfc.comp_homeomorph (Homeomorph.addLeft y)
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w => f (y + w)) :=
    hf.comp (contDiff_const.add contDiff_id)
  obtain ⟨φ, hφ⟩ : ∃ φ : SchwartzMap R3 ℂ, ∀ z, φ z = f (y + z) :=
    ⟨hcs.toSchwartzMap hcd, fun z => rfl⟩
  have hφfun : (φ : R3 → ℂ) = fun w => f (y + w) := funext hφ
  have hfs := helmholtzGreen3D_distributional_fundamental_solution k φ
  simp only [SchwartzMap.laplacian_apply, hφfun, laplacian_comp_add_left, add_zero] at hfs
  rw [hsum, greenConv_eq_integral_add]
  exact hfs

end GreenConv

/-! ### Section 2: the Laplacian of a product -/

section ProductRule

theorem dirDeriv_mul (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {χ u : R3 → ℂ}
    (hχ : Differentiable ℝ χ) (hu : Differentiable ℝ u) :
    dirDeriv b j (fun y => χ y * u y) =
      fun x => dirDeriv b j χ x * u x + χ x * dirDeriv b j u x := by
  funext x
  simp only [dirDeriv]
  rw [fderiv_fun_mul (hχ x) (hu x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dirDeriv2_mul (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {χ u : R3 → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : R3) :
    dirDeriv2 b j (fun y => χ y * u y) x =
      dirDeriv2 b j χ x * u x + 2 * (dirDeriv b j χ x * dirDeriv b j u x) +
        χ x * dirDeriv2 b j u x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdχ : Differentiable ℝ (dirDeriv b j χ) := fun y =>
    (hasFDerivAt_dirDeriv b j hχ y).differentiableAt
  have hdu : Differentiable ℝ (dirDeriv b j u) := fun y =>
    (hasFDerivAt_dirDeriv b j hu y).differentiableAt
  rw [← fderiv_dirDeriv_apply b j (hχ.mul hu) x, dirDeriv_mul b j hχd hud,
    fderiv_fun_add ((hdχ x).fun_mul (hud x)) ((hχd x).fun_mul (hdu x)),
    fderiv_fun_mul (hdχ x) (hud x), fderiv_fun_mul (hχd x) (hdu x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_dirDeriv_apply b j hχ x, fderiv_dirDeriv_apply b j hu x]
  have e1 : fderiv ℝ u x (b j) = dirDeriv b j u x := rfl
  have e2 : fderiv ℝ χ x (b j) = dirDeriv b j χ x := rfl
  rw [e1, e2]
  ring

/-- **Product rule for the Laplacian:** `Δ(χ u) = (Δχ) u + 2 ∇χ · ∇u + χ Δu`. -/
theorem laplacian_mul {χ u : R3 → ℂ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ (fun y => χ y * u y) x =
      Δ χ x * u x + 2 * ∑ j : Fin 3, dirDeriv e3 j χ x * dirDeriv e3 j u x + χ x * Δ u x := by
  rw [laplacian_eq_sum, laplacian_eq_sum χ, laplacian_eq_sum u]
  simp only [dirDeriv2_mul e3 _ hχ hu, Fin.sum_univ_three]
  ring

end ProductRule

/-! ### Section 3: the cutoff representation -/

section Cutoff

/-- The shell source of the cutoff representation:
`2 ∇χ(y) · (∇ψ ∗ Φ_k)(y) + Δχ(y) (ψ ∗ Φ_k)(y)`. -/
def cutoffSource (k : ℝ) (χ ψ : R3 → ℂ) (y : R3) : ℂ :=
  2 * ∑ j : Fin 3, dirDeriv e3 j χ y * greenConv k (dirDeriv e3 j ψ) y +
    Δ χ y * greenConv k ψ y

/-- The shell source is one integral against the outgoing kernel, with no derivative on it:
`∫ (2 ∇χ(y) · ∇ψ(x) + Δχ(y) ψ(x)) Φ_k(y - x) dx`. -/
theorem cutoffSource_eq (k : ℝ) (χ : R3 → ℂ) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (y : R3) :
    cutoffSource k χ ψ y =
      ∫ x, (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * dirDeriv e3 j ψ x + Δ χ y * ψ x) *
        helmholtzGreen3D k (y - x) := by
  have hI : ∀ j : Fin 3, Integrable (fun x => dirDeriv e3 j ψ x * helmholtzGreen3D k (y - x)) :=
    fun j => integrable_mul_green k (continuous_dirDeriv e3 j hψ)
      (hasCompactSupport_dirDeriv e3 j hψc) y
  have hI0 : Integrable (fun x => ψ x * helmholtzGreen3D k (y - x)) :=
    integrable_mul_green k hψ.continuous hψc y
  have hcongr : (fun x => (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * dirDeriv e3 j ψ x +
      Δ χ y * ψ x) * helmholtzGreen3D k (y - x)) =
      fun x => ∑ j : Fin 3, (2 * dirDeriv e3 j χ y) *
        (dirDeriv e3 j ψ x * helmholtzGreen3D k (y - x)) +
        Δ χ y * (ψ x * helmholtzGreen3D k (y - x)) := by
    funext x
    simp only [Fin.sum_univ_three]
    ring
  rw [hcongr, integral_add (integrable_finsetSum _ fun j _ => (hI j).const_mul _)
      (hI0.const_mul _), integral_finsetSum _ fun j _ => (hI j).const_mul _]
  simp only [integral_const_mul, cutoffSource, greenConv_apply, Fin.sum_univ_three]
  ring

theorem integrable_mul_of_integrableOn_ball {q g : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r)) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Metric.ball 0 r) : Integrable (fun y => q y * g y) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  obtain ⟨qB, hqBdef⟩ : ∃ qB : R3 → ℂ, qB = (Metric.ball (0 : R3) r).indicator q := ⟨_, rfl⟩
  have hqB : Integrable qB := by
    rw [hqBdef]; exact (integrable_indicator_iff measurableSet_ball).mpr hq
  refine (hqB.bdd_mul (c := M) hg.aestronglyMeasurable (Eventually.of_forall hM)).congr ?_
  refine Eventually.of_forall fun y => ?_
  simp only
  by_cases hy : y ∈ tsupport g
  · rw [hqBdef, Set.indicator_of_mem (hgs hy)]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hy]
    ring

theorem dirDeriv_eq_zero_of_notMem_tsupport (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} {x : R3} (hx : x ∉ tsupport f) : dirDeriv b j f x = 0 := by
  simp only [dirDeriv, fderiv_of_notMem_tsupport ℝ hx, zero_apply]

theorem cutoffSource_eq_zero_of_notMem_tsupport (k : ℝ) {χ : R3 → ℂ} (ψ : R3 → ℂ) {y : R3}
    (hy : y ∉ tsupport χ) : cutoffSource k χ ψ y = 0 := by
  simp only [cutoffSource, dirDeriv_eq_zero_of_notMem_tsupport e3 _ hy,
    laplacian_eq_zero_of_notMem_tsupport hy, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero]

theorem tsupport_cutoffSource_subset (k : ℝ) (χ ψ : R3 → ℂ) :
    tsupport (cutoffSource k χ ψ) ⊆ tsupport χ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (cutoffSource_eq_zero_of_notMem_tsupport k ψ h)) (isClosed_tsupport χ)

theorem continuous_cutoffSource (k : ℝ) {χ ψ : R3 → ℂ} (hχ : ContDiff ℝ 2 χ)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) : Continuous (cutoffSource k χ ψ) := by
  unfold cutoffSource
  refine (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_dirDeriv e3 j hχ).mul ?_)).add ((continuous_laplacian hχ).mul ?_)
  · exact (contDiff_greenConv k (n := 1) (contDiff_dirDeriv_of_two e3 j hψ)
      (hasCompactSupport_dirDeriv e3 j hψc)).continuous
  · exact (contDiff_greenConv k (n := 2) hψ hψc).continuous

/-- Pointwise identity behind the cutoff representation:
`(Δ + k²)(χ (ψ ∗ Φ_k)) = -ψ + cutoffSource` when `χ = 1` on the support of `ψ`. -/
theorem helmholtz_cutoff_greenConv (k : ℝ) {χ ψ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (hχψ : ∀ x ∈ tsupport ψ, χ x = 1) (y : R3) :
    Δ (fun z => χ z * greenConv k ψ z) y + (k : ℂ) ^ 2 * (χ y * greenConv k ψ y) =
      -ψ y + cutoffSource k χ ψ y := by
  have hχ2 := contDiff_two_of_top hχ
  have hψ2 := contDiff_two_of_top hψ
  have hu2 : ContDiff ℝ 2 (greenConv k ψ) := contDiff_greenConv k hψ2 hψc
  have hH := helmholtz_greenConv k hψ hψc y
  have hχψy : χ y * ψ y = ψ y := by
    by_cases hy : y ∈ tsupport ψ
    · rw [hχψ y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [laplacian_mul hχ2 hu2]
  simp only [cutoffSource, dirDeriv_greenConv k (hψ2.of_le (by norm_num)) hψc e3]
  linear_combination χ y * hH - hχψy

/-- **NB-2a, abstract form.** Let `q` be integrable on `B(0, r)` and Helmholtz-free there in
distributions. Let `χ` be a smooth cutoff with support in `B(0, r)` and `ψ` a test function with
`χ = 1` on its support. Then `∫ q ψ = ∫ q · cutoffSource k χ ψ`: `q` against `ψ` is read off the
values of `q` where `∇χ ≠ 0` or `Δχ ≠ 0`, with no derivative falling on `Φ_k`. -/
theorem cutoff_representation_of_free {k : ℝ} {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (hχψ : ∀ x ∈ tsupport ψ, χ x = 1) :
    ∫ x, q x * ψ x = ∫ y, q y * cutoffSource k χ ψ y := by
  have hχ2 := contDiff_two_of_top hχ
  have hψ2 := contDiff_two_of_top hψ
  have hψs : tsupport ψ ⊆ Metric.ball 0 r := fun x hx =>
    hχs (subset_tsupport χ (by rw [Function.mem_support, hχψ x hx]; exact one_ne_zero))
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => χ z * greenConv k ψ z) :=
    hχ.mul (contDiff_greenConv k hψ hψc)
  have hφc : HasCompactSupport (fun z => χ z * greenConv k ψ z) := hχc.mul_right
  have hφs : tsupport (fun z => χ z * greenConv k ψ z) ⊆ Metric.ball 0 r :=
    tsupport_mul_subset_left.trans hχs
  have h0 := hfree _ hφ hφc hφs
  simp only [helmholtz_cutoff_greenConv k hχ hψ hψc hχψ] at h0
  have hIψ := integrable_mul_of_integrableOn_ball hq hψ.continuous hψc hψs
  have hIS := integrable_mul_of_integrableOn_ball hq (continuous_cutoffSource k hχ2 hψ2 hψc)
    (hχc.mono' ((subset_tsupport _).trans (tsupport_cutoffSource_subset k χ ψ)))
    ((tsupport_cutoffSource_subset k χ ψ).trans hχs)
  have hsplit : (fun z => q z * (-ψ z + cutoffSource k χ ψ z)) =
      fun z => q z * cutoffSource k χ ψ z - q z * ψ z := by
    funext z; ring
  rw [hsplit, integral_sub hIS hIψ, sub_eq_zero] at h0
  exact h0.symm

theorem cutoffSource_eq_zero_of_eq_one (k : ℝ) {χ : R3 → ℂ} (ψ : R3 → ℂ) {a : ℝ}
    (hχa : ∀ y ∈ Metric.ball (0 : R3) a, χ y = 1) {y : R3} (hy : y ∈ Metric.ball (0 : R3) a) :
    cutoffSource k χ ψ y = 0 := by
  have hev : χ =ᶠ[𝓝 y] fun _ => (1 : ℂ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hχa
  have hd : ∀ j : Fin 3, dirDeriv e3 j χ y = 0 := fun j => by
    simp [dirDeriv, hev.fderiv_eq]
  have hl : Δ χ y = 0 := by
    rw [(_root_.InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      _root_.InnerProductSpace.laplacian_const]
    rfl
  simp only [cutoffSource, hd, hl, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

/-- **NB-2a, shell form.** If moreover `χ = 1` on `B(0, a)`, only the shell `a ≤ |y|` (inside the
support of `χ`) contributes: `∫ q ψ = ∫_{|y| ≥ a} q · cutoffSource k χ ψ`. -/
theorem cutoff_representation_shell_of_free {k : ℝ} {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ Metric.ball (0 : R3) a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball 0 a) :
    ∫ x, q x * ψ x = ∫ y in (Metric.ball (0 : R3) a)ᶜ, q y * cutoffSource k χ ψ y := by
  rw [cutoff_representation_of_free hq hfree hχ hχc hχs hψ hψc fun x hx => hχa x (hψs hx)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [Set.mem_compl_iff, not_not] at hy
  rw [cutoffSource_eq_zero_of_eq_one k ψ hχa hy, mul_zero]

end Cutoff

/-! ### Section 4: the Novikov kernel -/

section NovikovKernel

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

theorem integrableOn_novikovKernel_ball {k : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r ≤ L / 2) :
    IntegrableOn (fun z => faddeevKernelR h hL z - helmholtzGreen3D k z) (Metric.ball 0 r) :=
  (integrableOn_faddeevKernelR_ball h hL hrL).sub (integrableOn_helmholtzGreen3D_ball k hr)

/-- **NB-2a for the Novikov kernel.** For `ζ · ζ = k²`, `k ≠ 0`, the kernel
`q = G_ζ - Φ_k` of NB-1, a cutoff `χ` supported in `B(0, r)`, `r < L/2`, and a test function `ψ`
with `χ = 1` on its support: `∫ q ψ = ∫ q · cutoffSource k χ ψ`. -/
theorem novikovKernel_cutoff_representation {k : ℝ} (hk : k ≠ 0)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (hχψ : ∀ x ∈ tsupport ψ, χ x = 1) :
    ∫ x, (faddeevKernelR h hL x - helmholtzGreen3D k x) * ψ x =
      ∫ y, (faddeevKernelR h hL y - helmholtzGreen3D k y) * cutoffSource k χ ψ y :=
  cutoff_representation_of_free (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs => faddeevKernelR_sub_green_helmholtz_free hk hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hψ hψc hχψ

/-- **NB-2a for the Novikov kernel, shell form.** With `χ = 1` on `B(0, a)` and `ψ` supported in
`B(0, a)`, `q` against `ψ` is an integral of `q` over the shell `a ≤ |y|` only. -/
theorem novikovKernel_cutoff_representation_shell {k : ℝ} (hk : k ≠ 0)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ Metric.ball (0 : R3) a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball 0 a) :
    ∫ x, (faddeevKernelR h hL x - helmholtzGreen3D k x) * ψ x =
      ∫ y in (Metric.ball (0 : R3) a)ᶜ,
        (faddeevKernelR h hL y - helmholtzGreen3D k y) * cutoffSource k χ ψ y :=
  cutoff_representation_shell_of_free (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs => faddeevKernelR_sub_green_helmholtz_free hk hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hψ hψc hψs

end NovikovKernel

end MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
