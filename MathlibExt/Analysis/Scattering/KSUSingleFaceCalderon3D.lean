/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
public import MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/-!
# Kenig–Sjöstrand–Uhlmann (2007) Logarithmic Carleman Weight & Single-Face 3D Calderón (AH70)

Formalizes the **Kenig–Sjöstrand–Uhlmann (2007, *Annals of Mathematics*)** logarithmic Carleman
weight `φ_σ(x) = σ ln ‖x - x_*‖ + (c₀ / (2 τ)) (ln ‖x - x_*‖)²` (`σ ∈ {-1, 1}`, pole
`x_* = (a, 0, 0)` outside the cube `Q_L = (-L/2, L/2]³`), spherical complex geometric optics
(CGO) quasimodes, and **single-face (`1/6`-boundary, 5 of 6 faces completely unmeasured!)**
3D Calderón uniqueness in the non-vacuous Hilbert Sobolev space `H¹(Q_L)`.

## Architecture

1. **Section 0–1 — Smooth Logarithmic Weight & Exact 3D Euclidean KSU Carleman Estimates:**
   - Globally `C^∞` floor `ksuNegY0 a m` (`0 < m < a`) agreeing identically with `a - x 0` on
     `{|x 0| < m}`, avoiding the pole `x_* = (a, 0, 0)` cleanly without piecewise `if` branches.
   - `ksuConjOpC_exp_mul`: exact conjugation
     `r^{5/2} e^{τ φ} (-Δ)(r^{-1/2} e^{-τ φ} w) = S w + A w` on `{|x 0| < m}`.
   - `ksu_carleman_identity_3D_real`: exact 3D divergence identity for `2 (S w)(A w) r^{-3}` with
     ALL 6 boundary faces explicit (no microlocal machinery, pure 3D divergence theorem).
   - `ksu_carleman_single_face_estimate_3D_complex`: with `σ = -1`, `α = c₀ / τ`, and `a > L/2`,
     `(x - x_*) · ν ≥ L/2 > 0` on ALL 5 unmeasured faces and `(x - x_*) · ν = -(a - L/2) < 0`
     ONLY on the single measured face `{x 0 = L/2}`.
   - `ksu_carleman_compact_support_estimate_3D_complex`: zero-boundary `O(1/τ)` `L²` Carleman
     estimate on `C²_c(Ω')` for BOTH signs `σ = ±1`, yielding the adjoint estimates for both CGOs.
2. **Section 2 — Spherical CGO Amplitudes, Exact Holomorphic Laplacian Cancellation, Hahn–Banach
   Riesz Remainder Solver & Smooth Caccioppoli Quasimodes.**
3. **Section 3 — Single-Face Weak `H¹(Q_L)` DtN, Spectral Approximants, Gnomonic-Log-Radial
   Diffeomorphism, Holomorphic-Moment Induction, 2D Fourier Slice & Weierstrass Uniqueness.**
4. **Section 4 — Non-Vacuous Smooth Single-Face Separation Witness & Capstone.**

## Attribution & Honest Scope

Formalizes Kenig–Sjöstrand–Uhlmann (2007), *The Calderón problem with partial data*,
Annals of Mathematics 165(2), 567–591, specialized to the 3D cube `Q_L = (-L/2, L/2]³` in weak
`H¹(Q_L)`, reducing the measured Neumann boundary from the 3-face half-boundary (`50%` of `∂Q_L`)
of `AH57` (Bukhgeim–Uhlmann 2002) to a **single face** `{x 0 = L/2}` (`1/6 = 16.7%` of `∂Q_L`,
with 5 of 6 faces completely unmeasured). Conductivities are `C²(ℝ³, ℝ)` agreeing with `1`
outside a compact ball `closedBall 0 R` (`2 R < L`); arbitrary open-subset partial data without
geometric/known-collar restrictions remains open in 3D.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

open MeasureTheory Filter Topology Real Laplacian ContinuousLinearMap
open scoped BigOperators RealInnerProductSpace ENNReal ComplexConjugate FourierTransform

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/-! ## Section 0: Coordinate Calculus Helpers & Globally Smooth Logarithmic Weight -/

section SmoothLogWeight

private lemma e3_apply (j k : Fin 3) : (e3 j) k = if k = j then 1 else 0 := by
  simp [e3, EuclideanSpace.basisFun_apply]

private lemma inner_e3_apply (j : Fin 3) (x : R3) : ⟪e3 j, x⟫ = x j := by
  simp [e3, EuclideanSpace.inner_single_left]

private lemma boxPoint_e3_apply_same (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    boxPoint e3 j s y j = s := by
  rw [← inner_e3_apply, boxPoint_inner_same]

private lemma boxPoint_e3_apply_succAbove (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) (k : Fin 2) :
    boxPoint e3 j s y (j.succAbove k) = y k := by
  rw [← inner_e3_apply, boxPoint_inner_succAbove]

private lemma dR3_const (c : ℝ) (j : Fin 3) (x : R3) : dR3 j (fun _ => c) x = 0 := by
  unfold dR3; rw [fderiv_const_apply]; simp

private lemma dR3_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z + g z) x = dR3 j f x + dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  change fderiv ℝ (f + g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dR3_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z - g z) x = dR3 j f x - dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  change fderiv ℝ (f - g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dR3_const_mul (c : ℝ) {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) : dR3 j (fun z => c * f z) x = c * dR3 j f x := by
  unfold dR3
  have h := hf.hasFDerivAt.const_mul c
  rw [h.fderiv]; simp

private lemma dR3_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z * g z) x = dR3 j f x * g x + f x * dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, add_comm, mul_comm]

private lemma dR3_pow {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (n : ℕ) (j : Fin 3) :
    dR3 j (fun z => f z ^ n) x = (n : ℝ) * f x ^ (n - 1) * dR3 j f x := by
  unfold dR3
  have h := (hasDerivAt_pow n (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ ((fun t : ℝ => t ^ n) ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_inv {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) : dR3 j (fun z => (f z)⁻¹) x = -((f x) ^ 2)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Inv.inv ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_sqrt {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) :
    dR3 j (fun z => Real.sqrt (f z)) x = (2 * Real.sqrt (f x))⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_sqrt h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.sqrt ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_log {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) : dR3 j (fun z => Real.log (f z)) x = (f x)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_log h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.log ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_coord (k j : Fin 3) (x : R3) :
    dR3 j (fun z : R3 => z k) x = if j = k then 1 else 0 := by
  unfold dR3
  have h : HasFDerivAt (fun z : R3 => z k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [h.fderiv]
  change (e3 j) k = _
  rw [e3_apply]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]

private lemma dR3_dR3 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3 j (dR3 k f) x = dR3_2 j k f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd : HasFDerivAt (dR3 k f)
      ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e3 k)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dR3 k f) x (e3 j) = dR3_2 j k f x
  rw [hd.fderiv]
  unfold dR3_2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma dR3_2_symm {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3_2 j k f x = dR3_2 k j f x := by
  unfold dR3_2
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hsym (e3 j) (e3 k)

private lemma continuous_dR3_ksu (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (dR3 j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma continuous_dR3_2_ksu (j k : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (dR3_2 j k f) := by
  unfold dR3_2
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ ![e3 j, e3 k]).continuous.comp
    (hf.continuous_iteratedFDeriv le_rfl)

private lemma contDiff_dR3_ksu (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dR3 j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2

private lemma contDiff_dirDeriv_ksu (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dirDeriv e3 j f) :=
  (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2

private lemma dirDeriv_dirDeriv_ksu (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    dirDeriv e3 j (dirDeriv e3 j f) x = dirDeriv2 e3 j f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd : HasFDerivAt (dirDeriv e3 j f)
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dirDeriv e3 j f) x (e3 j) = dirDeriv2 e3 j f x
  rw [hd.fderiv]
  unfold dirDeriv2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma dirDeriv_add_ksu (j : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv e3 j (fun z => f z + g z) x = dirDeriv e3 j f x + dirDeriv e3 j g x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  change fderiv ℝ (f + g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dirDeriv_mul_ksu (j : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv e3 j (fun z => f z * g z) x =
      dirDeriv e3 j f x * g x + f x * dirDeriv e3 j g x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, add_comm, mul_comm]

private lemma continuous_finsetSum_ksu {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_box3_R_ksu {L : ℝ} {g : R3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

private lemma integrableOn_boxCubeR_ksu (L : ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxCube 2 L) volume := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

private lemma integral_boxSet3DR_dR3_eq_face_sub_ksu {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x in boxSetND e3 L, dR3 j f x =
      ∫ y in boxCube 2 L, (f (boxPoint e3 j (L / 2) y) - f (boxPoint e3 j (-L / 2) y)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have hcont : Continuous (fun x : R3 => ((dR3 j f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_dR3_ksu j hf)
  rw [integral_boxSetND_eq_iterated e3 hL j hcont]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s : ℝ => (f (boxPoint e3 j s y) : ℂ))
        ((dR3 j f (boxPoint e3 j t y) : ℝ) : ℂ) t := fun t _ => by
    have hr : HasDerivAt (fun s : ℝ => f (boxPoint e3 j s y))
        (dR3 j f (boxPoint e3 j t y)) t :=
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_boxPoint e3 j y t)
    exact hr.ofReal_comp
  have hcont_line : Continuous (fun s : ℝ => boxPoint e3 j s y) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_boxPoint e3 j y s).continuousAt
  have hint : IntervalIntegrable (fun t => ((dR3 j f (boxPoint e3 j t y) : ℝ) : ℂ))
      volume (-L / 2) (L / 2) :=
    (hcont.comp hcont_line).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast; rfl

private lemma tangential_dR3_eq_zero_on_face_ksu {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 1 v) (hbdry : VanishesOnBoxBdry3DR L v)
    (j k : Fin 3) (hkj : k ≠ j) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2)
    (y : Fin 2 → ℝ) (hy : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) :
    dR3 k v (boxPoint e3 j s y) = 0 := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
  have hline : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      v (boxPoint e3 j s (Function.update y r t)) = 0 := fun t ht => by
    have hu : ∀ i : Fin 2, Function.update y r t i ∈ Set.Icc (-L / 2) (L / 2) := fun i => by
      by_cases hir : i = r
      · subst hir; simp [ht]
      · simp [hir, hy i]
    rcases hs with rfl | rfl
    · exact (hbdry j _ hu).1
    · exact (hbdry j _ hu).2
  have hbp : ∀ t : ℝ, boxPoint e3 j s (Function.update y r t) =
      boxPoint e3 j s y + (t - y r) • e3 (j.succAbove r) := fun t => by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply]
    by_cases hij : i = j
    · rcases hij with rfl
      rw [boxPoint_e3_apply_same, boxPoint_e3_apply_same]
      have hne : i ≠ i.succAbove r := (Fin.succAbove_ne i r).symm
      simp [hne]
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hij
      rw [boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
      by_cases hrr' : r' = r
      · subst hrr'; simp
      · have hne : j.succAbove r' ≠ j.succAbove r := fun h => hrr' (Fin.succAbove_right_injective h)
        simp [hrr', hne]
  have hfd_line : ∀ t : ℝ, HasDerivAt (fun τ => v (boxPoint e3 j s (Function.update y r τ)))
      (dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t))) t := fun t => by
    have hlin : HasDerivAt (fun τ : ℝ => boxPoint e3 j s y + (τ - y r) • e3 (j.succAbove r))
        (e3 (j.succAbove r)) t := by
      have h1 := ((hasDerivAt_id t).sub_const (y r)).smul_const (e3 (j.succAbove r))
      simpa using h1.const_add (boxPoint e3 j s y)
    have hfd := (hv.differentiable one_ne_zero
      (boxPoint e3 j s (Function.update y r t))).hasFDerivAt
    rw [hbp t] at hfd
    have hcomp := hfd.comp_hasDerivAt t hlin
    have hfun : (v ∘ fun τ => boxPoint e3 j s y + (τ - y r) • e3 (j.succAbove r)) =
        fun τ => v (boxPoint e3 j s (Function.update y r τ)) := funext fun τ => by
      simp [Function.comp, hbp τ]
    rw [hfun] at hcomp
    unfold dR3; rw [hbp t]; convert hcomp using 1
  have hzero_open : ∀ t ∈ Set.Ioo (-L / 2) (L / 2),
      dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t)) = 0 := fun t ht => by
    have hev : (fun τ => v (boxPoint e3 j s (Function.update y r τ))) =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ => hline τ ⟨hτ.1.le, hτ.2.le⟩
    exact (hfd_line t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hcont : Continuous (fun t : ℝ =>
      dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t))) := by
    have hmap : Continuous (fun t : ℝ => boxPoint e3 j s (Function.update y r t)) := by
      simp_rw [hbp]
      exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    exact (continuous_dR3_ksu (j.succAbove r) hv).comp hmap
  have hmem_cl : y r ∈ closure (Set.Ioo (-L / 2) (L / 2)) := by
    rw [closure_Ioo (by linarith : (-L / 2 : ℝ) ≠ L / 2)]; exact hy r
  have hsub_cl : closure (Set.Ioo (-L / 2) (L / 2)) ⊆
      {t : ℝ | dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t)) = 0} :=
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hzero_open
  have hval := hsub_cl hmem_cl
  simpa using hval

/-- 1D smooth bump on `ℝ` equal to `1` on `[-m, m]` and `0` outside `(-(m+a)/2, (m+a)/2)`. -/
def ksuSlabBump {a m : ℝ} (hm : 0 < m) (hma : m < a) : ContDiffBump (0 : ℝ) :=
  ⟨m, (m + a) / 2, hm, by linarith⟩

/-- Globally `C^∞` strictly positive floor agreeing identically with `a - x 0` on `{|x 0| < m}`. -/
def ksuNegY0 {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : ℝ :=
  ksuSlabBump hm hma (x 0) * (a - x 0) + (1 - ksuSlabBump hm hma (x 0)) * 1

lemma contDiff_ksuNegY0 {a m : ℝ} (hm : 0 < m) (hma : m < a) {n : ℕ∞} :
    ContDiff ℝ n (ksuNegY0 hm hma) := by
  unfold ksuNegY0
  have h0 : ContDiff ℝ n (fun x : R3 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hχ : ContDiff ℝ n (fun x : R3 => ksuSlabBump hm hma (x 0)) :=
    (ksuSlabBump hm hma).contDiff.comp h0
  exact (hχ.mul (contDiff_const.sub h0)).add ((contDiff_const.sub hχ).mul contDiff_const)

lemma ksuNegY0_pos_lower {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) :
    min ((a - m) / 2) 1 ≤ ksuNegY0 hm hma x := by
  unfold ksuNegY0
  set χ := ksuSlabBump hm hma (x 0)
  have hχ0 : 0 ≤ χ := (ksuSlabBump hm hma).nonneg
  have hχ1 : χ ≤ 1 := (ksuSlabBump hm hma).le_one
  by_cases hlt : |x 0| < (m + a) / 2
  · have hax : (a - m) / 2 ≤ a - x 0 := by linarith [(abs_lt.mp hlt).2]
    have h1 : χ * min ((a - m) / 2) 1 ≤ χ * (a - x 0) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hax) hχ0
    have h2 : (1 - χ) * min ((a - m) / 2) 1 ≤ (1 - χ) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  · have hχz : χ = 0 := (ksuSlabBump hm hma).zero_of_le_dist (by
      simpa [ksuSlabBump, Real.dist_eq] using not_lt.mp hlt)
    rw [hχz]; simp

lemma ksuNegY0_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) :
    0 < ksuNegY0 hm hma x :=
  lt_of_lt_of_le (lt_min (by linarith) zero_lt_one) (ksuNegY0_pos_lower hm hma x)

lemma ksuNegY0_eq_of_abs_le {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| ≤ m) :
    ksuNegY0 hm hma x = a - x 0 := by
  have h1 : ksuSlabBump hm hma (x 0) = 1 :=
    (ksuSlabBump hm hma).one_of_mem_closedBall (by simpa [ksuSlabBump, Real.dist_eq] using hx)
  unfold ksuNegY0; rw [h1]; ring

lemma ksuNegY0_eventuallyEq {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m) :
    ksuNegY0 hm hma =ᶠ[𝓝 x] fun z : R3 => a - z 0 := by
  have hopen : IsOpen {z : R3 | |z 0| < m} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs) continuous_const
  exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz =>
    ksuNegY0_eq_of_abs_le hm hma (le_of_lt hz)

/-- Globally `C^∞` positive squared distance to `x_* = a • e3 0` (exact on `{|x 0| < m}`). -/
def ksuRSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : ℝ :=
  ksuNegY0 hm hma x ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- Globally `C^∞` positive distance `r = √(ksuRSq)` to `x_* = a • e3 0`. -/
def ksuR {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : ℝ :=
  Real.sqrt (ksuRSq hm hma x)

/-- Globally `C^∞` logarithmic coordinate `t = ln r = (1/2) ln(ksuRSq)`. -/
def ksuLogR {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : ℝ :=
  (1 / 2 : ℝ) * Real.log (ksuRSq hm hma x)

/-- Globally `C^∞` strictly convex KSU logarithmic Carleman weight
`φ_σ(t) = σ t + (α / 2) t²` (`σ ∈ {-1, 1}`, `α > 0`). -/
def ksuPhi {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) (x : R3) : ℝ :=
  σ * ksuLogR hm hma x + (α / 2) * ksuLogR hm hma x ^ 2

/-- Derivative `φ_σ'(t) = σ + α t` of the KSU logarithmic weight with respect to `t = ln r`. -/
def ksuPhiDeriv {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) (x : R3) : ℝ :=
  σ + α * ksuLogR hm hma x

/-- Displacement vector `y(x) = x - a • e3 0` from the pole `x_* = (a, 0, 0)`. -/
def ksuDisp (a : ℝ) (x : R3) : R3 := x - a • e3 0

lemma ksuDisp_apply (a : ℝ) (x : R3) (j : Fin 3) :
    ksuDisp a x j = if j = 0 then x 0 - a else x j := by
  unfold ksuDisp
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_apply]
  by_cases hj : j = 0 <;> simp [hj]

lemma ksuRSq_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : 0 < ksuRSq hm hma x := by
  unfold ksuRSq
  have h0 : 0 < ksuNegY0 hm hma x ^ 2 := sq_pos_of_pos (ksuNegY0_pos hm hma x)
  linarith [sq_nonneg (x 1), sq_nonneg (x 2)]

lemma ksuR_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) : 0 < ksuR hm hma x :=
  Real.sqrt_pos.mpr (ksuRSq_pos hm hma x)

lemma ksuR_sq {a m : ℝ} (hm : 0 < m) (hma : m < a) (x : R3) :
    ksuR hm hma x ^ 2 = ksuRSq hm hma x :=
  Real.sq_sqrt (ksuRSq_pos hm hma x).le

lemma ksuRSq_eq_of_abs_le {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| ≤ m) :
    ksuRSq hm hma x = (x 0 - a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  unfold ksuRSq; rw [ksuNegY0_eq_of_abs_le hm hma hx]; ring

lemma ksuRSq_eq_norm_sq {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| ≤ m) :
    ksuRSq hm hma x = ‖ksuDisp a x‖ ^ 2 := by
  rw [ksuRSq_eq_of_abs_le hm hma hx, norm_sq_R3_eq_sum, Fin.sum_univ_three]
  simp [ksuDisp_apply]

lemma ksuR_eq_norm {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| ≤ m) :
    ksuR hm hma x = ‖ksuDisp a x‖ := by
  unfold ksuR; rw [ksuRSq_eq_norm_sq hm hma hx, Real.sqrt_sq (norm_nonneg _)]

lemma contDiff_ksuRSq {a m : ℝ} (hm : 0 < m) (hma : m < a) {n : ℕ∞} :
    ContDiff ℝ n (ksuRSq hm hma) := by
  unfold ksuRSq
  exact ((contDiff_ksuNegY0 hm hma).pow 2).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).pow 2) |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).pow 2)

lemma contDiff_ksuR {a m : ℝ} (hm : 0 < m) (hma : m < a) {n : ℕ∞} :
    ContDiff ℝ n (ksuR hm hma) := by
  rw [contDiff_iff_contDiffAt]; intro x
  exact ContDiffAt.sqrt (contDiff_ksuRSq hm hma).contDiffAt (ksuRSq_pos hm hma x).ne'

lemma contDiff_ksuLogR {a m : ℝ} (hm : 0 < m) (hma : m < a) {n : ℕ∞} :
    ContDiff ℝ n (ksuLogR hm hma) := by
  unfold ksuLogR
  refine contDiff_const.mul ?_
  rw [contDiff_iff_contDiffAt]; intro x
  exact (Real.contDiffAt_log.mpr (ksuRSq_pos hm hma x).ne').comp x
    (contDiff_ksuRSq hm hma).contDiffAt

lemma contDiff_ksuPhi {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuPhi hm hma σ α) :=
  (contDiff_const.mul (contDiff_ksuLogR hm hma)).add
    (contDiff_const.mul ((contDiff_ksuLogR hm hma).pow 2))

lemma contDiff_ksuPhiDeriv {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuPhiDeriv hm hma σ α) :=
  contDiff_const.add (contDiff_const.mul (contDiff_ksuLogR hm hma))

lemma dR3_ksuRSq {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuRSq hm hma) x = 2 * ksuDisp a x j := by
  have hev : ksuRSq hm hma =ᶠ[𝓝 x] fun z : R3 => (z 0 - a) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 :=
    (ksuNegY0_eventuallyEq hm hma hx).mono fun z hz => by
      dsimp only at hz ⊢; unfold ksuRSq; rw [hz]; ring
  unfold dR3
  rw [hev.fderiv_eq]
  have hd0' : DifferentiableAt ℝ (fun z : R3 => z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hd0 : DifferentiableAt ℝ (fun z : R3 => z 0 - a) x :=
    hd0'.fun_sub (differentiableAt_const a)
  have hd1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  change dR3 j (fun z : R3 => ((z 0 - a) ^ 2 + z 1 ^ 2) + z 2 ^ 2) x = _
  rw [dR3_add ((hd0.fun_pow 2).fun_add (hd1.fun_pow 2)) (hd2.fun_pow 2) j,
      dR3_add (hd0.fun_pow 2) (hd1.fun_pow 2) j,
      dR3_pow hd0 2 j, dR3_pow hd1 2 j, dR3_pow hd2 2 j,
      dR3_sub hd0' (differentiableAt_const a) j,
      dR3_const, dR3_coord, dR3_coord, dR3_coord, ksuDisp_apply]
  fin_cases j <;> simp

lemma dR3_ksuR {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuR hm hma) x = ksuDisp a x j / ksuR hm hma x := by
  unfold ksuR
  rw [dR3_sqrt ((contDiff_ksuRSq hm hma (n := 1)).differentiable one_ne_zero x)
      (ksuRSq_pos hm hma x).ne' j, dR3_ksuRSq hm hma hx j]
  have hr : Real.sqrt (ksuRSq hm hma x) ≠ 0 := (ksuR_pos hm hma x).ne'
  field_simp [hr]

lemma dR3_ksuLogR {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuLogR hm hma) x = ksuDisp a x j / ksuR hm hma x ^ 2 := by
  unfold ksuLogR
  have hlog_d : DifferentiableAt ℝ (fun z => Real.log (ksuRSq hm hma z)) x :=
    (Real.differentiableAt_log (ksuRSq_pos hm hma x).ne').comp x
      ((contDiff_ksuRSq hm hma (n := 1)).differentiable one_ne_zero x)
  rw [dR3_const_mul (1 / 2) hlog_d j,
      dR3_log ((contDiff_ksuRSq hm hma (n := 1)).differentiable one_ne_zero x)
        (ksuRSq_pos hm hma x).ne' j,
      dR3_ksuRSq hm hma hx j, ksuR_sq]
  field_simp [(ksuRSq_pos hm hma x).ne']

lemma dR3_ksuPhi {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) {x : R3} (hx : |x 0| < m)
    (j : Fin 3) :
    dR3 j (ksuPhi hm hma σ α) x =
      ksuPhiDeriv hm hma σ α x * ksuDisp a x j / ksuR hm hma x ^ 2 := by
  unfold ksuPhi ksuPhiDeriv
  have ht : DifferentiableAt ℝ (ksuLogR hm hma) x :=
    (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero x
  have ht2 : DifferentiableAt ℝ (fun z => ksuLogR hm hma z ^ 2) x := ht.fun_pow 2
  have h1 : DifferentiableAt ℝ (fun z => σ * ksuLogR hm hma z) x := ht.const_mul σ
  have h2 : DifferentiableAt ℝ (fun z => (α / 2) * ksuLogR hm hma z ^ 2) x :=
    ht2.const_mul (α / 2)
  rw [dR3_add h1 h2 j, dR3_const_mul σ ht j, dR3_const_mul (α / 2) ht2 j,
      dR3_pow ht 2 j, dR3_ksuLogR hm hma hx j]
  ring

lemma dR3_ksuPhiDeriv {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) {x : R3} (hx : |x 0| < m)
    (j : Fin 3) :
    dR3 j (ksuPhiDeriv hm hma σ α) x = α * ksuDisp a x j / ksuR hm hma x ^ 2 := by
  unfold ksuPhiDeriv
  have ht : DifferentiableAt ℝ (ksuLogR hm hma) x :=
    (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero x
  rw [dR3_add (differentiableAt_const σ) (ht.const_mul α) j, dR3_const,
      dR3_const_mul α ht j, dR3_ksuLogR hm hma hx j]
  ring

lemma dR3_ksuDisp (a : ℝ) (k j : Fin 3) (x : R3) :
    dR3 j (fun z => ksuDisp a z k) x = if j = k then 1 else 0 := by
  have heq : (fun z => ksuDisp a z k) = fun z => z k - (if k = 0 then a else 0) :=
    funext fun z => by rw [ksuDisp_apply]; split_ifs with hk <;> simp [hk]
  have hpk : DifferentiableAt ℝ (fun z : R3 => z k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  rw [heq, dR3_sub hpk (differentiableAt_const _) j, dR3_const, sub_zero, dR3_coord]

lemma sum_sq_ksuDisp {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| ≤ m) :
    (ksuDisp a x 0) ^ 2 + (ksuDisp a x 1) ^ 2 + (ksuDisp a x 2) ^ 2 = ksuR hm hma x ^ 2 := by
  rw [ksuR_sq, ksuRSq_eq_of_abs_le hm hma hx]
  simp [ksuDisp_apply]

end SmoothLogWeight

/-! ## Section 1: Exact 3D Euclidean KSU Logarithmic Carleman Identity & Estimates -/

section KSUCarlemanEstimates

/-- Symmetric part `S w = -r² Δw + (y · ∇w) + (1/4 - τ² (φ')²) w` of the KSU conjugated operator
`L_τ w = r^{5/2} e^{τ φ} (-Δ)(r^{-1/2} e^{-τ φ} w)` (self-adjoint w.r.t. `r^{-3} dx`). -/
def ksuSymOpR {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ) (w : R3 → ℝ) (x : R3) : ℝ :=
  -(ksuR hm hma x ^ 2) * lapR3 w x +
    (∑ k : Fin 3, ksuDisp a x k * dR3 k w x) +
    ((1 / 4 : ℝ) - τ ^ 2 * ksuPhiDeriv hm hma σ α x ^ 2) * w x

/-- Skew-adjoint part `A w = 2 τ φ' (y · ∇w) + τ α w` (skew-adjoint w.r.t. `r^{-3} dx`). -/
def ksuAntiOpR {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ) (w : R3 → ℝ) (x : R3) : ℝ :=
  2 * τ * ksuPhiDeriv hm hma σ α x * (∑ k : Fin 3, ksuDisp a x k * dR3 k w x) + τ * α * w x

/-- Full real KSU conjugated operator `L_τ w = S w + A w`. -/
def ksuConjOpR {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ) (w : R3 → ℝ) (x : R3) : ℝ :=
  ksuSymOpR hm hma σ α τ w x + ksuAntiOpR hm hma σ α τ w x

/-- Complex KSU conjugated operator `L_τ w = S w + A w`. -/
def ksuConjOpC {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ) (w : R3 → ℂ) (x : R3) : ℂ :=
  -((ksuR hm hma x ^ 2 : ℝ) : ℂ) * laplacian w x +
    (∑ k : Fin 3, ((ksuDisp a x k : ℝ) : ℂ) * dirDeriv e3 k w x) +
    ((((1 / 4 : ℝ) - τ ^ 2 * ksuPhiDeriv hm hma σ α x ^ 2 : ℝ) : ℂ) +
      ((τ * α : ℝ) : ℂ)) * w x +
    ((2 * τ * ksuPhiDeriv hm hma σ α x : ℝ) : ℂ) *
      (∑ k : Fin 3, ((ksuDisp a x k : ℝ) : ℂ) * dirDeriv e3 k w x)

/-- Exact real-imaginary splitting of `ksuConjOpC`: `L_τ(u + i v) = L_τ u + i L_τ v`. -/
lemma ksuConjOpC_split {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ)
    {w : R3 → ℂ} (hw : ContDiff ℝ 2 w) (x : R3) :
    ksuConjOpC hm hma σ α τ w x =
      ((ksuConjOpR hm hma σ α τ (fun z => (w z).re) x : ℝ) : ℂ) +
      Complex.I * ((ksuConjOpR hm hma σ α τ (fun z => (w z).im) x : ℝ) : ℂ) := by
  have hre : ContDiff ℝ 2 (fun z => (w z).re) := Complex.reCLM.contDiff.comp hw
  have him : ContDiff ℝ 2 (fun z => (w z).im) := Complex.imCLM.contDiff.comp hw
  have hd1 : ∀ k : Fin 3, dirDeriv e3 k w x =
      ((dR3 k (fun z => (w z).re) x : ℝ) : ℂ) +
      Complex.I * ((dR3 k (fun z => (w z).im) x : ℝ) : ℂ) := fun k => by
    have hre_f := Complex.reCLM.hasFDerivAt.comp x (hw.differentiable (by norm_num) x).hasFDerivAt
    have him_f := Complex.imCLM.hasFDerivAt.comp x (hw.differentiable (by norm_num) x).hasFDerivAt
    have h1 : (dirDeriv e3 k w x).re = dR3 k (fun z => (w z).re) x := by
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.reCLM ∘ w) x (e3 k)
      rw [hre_f.fderiv]; rfl
    have h2 : (dirDeriv e3 k w x).im = dR3 k (fun z => (w z).im) x := by
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.imCLM ∘ w) x (e3 k)
      rw [him_f.fderiv]; rfl
    apply Complex.ext <;> simp [h1, h2]
  have hd2 : ∀ k : Fin 3, dirDeriv2 e3 k w x =
      ((dR3_2 k k (fun z => (w z).re) x : ℝ) : ℂ) +
      Complex.I * ((dR3_2 k k (fun z => (w z).im) x : ℝ) : ℂ) := fun k => by
    rw [← dirDeriv_dirDeriv_ksu k hw, ← dR3_dR3 hre k k x, ← dR3_dR3 him k k x]
    have hdk_c1 : ContDiff ℝ 1 (dirDeriv e3 k w) := contDiff_dirDeriv_ksu k hw
    have hre_k : (fun z => (dirDeriv e3 k w z).re) = dR3 k (fun z => (w z).re) := funext fun z => by
      have hf := Complex.reCLM.hasFDerivAt.comp z (hw.differentiable (by norm_num) z).hasFDerivAt
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.reCLM ∘ w) z (e3 k)
      rw [hf.fderiv]; rfl
    have him_k : (fun z => (dirDeriv e3 k w z).im) = dR3 k (fun z => (w z).im) := funext fun z => by
      have hf := Complex.imCLM.hasFDerivAt.comp z (hw.differentiable (by norm_num) z).hasFDerivAt
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.imCLM ∘ w) z (e3 k)
      rw [hf.fderiv]; rfl
    have hre_f := Complex.reCLM.hasFDerivAt.comp x (hdk_c1.differentiable one_ne_zero x).hasFDerivAt
    have him_f := Complex.imCLM.hasFDerivAt.comp x (hdk_c1.differentiable one_ne_zero x).hasFDerivAt
    have h1 : (dirDeriv e3 k (dirDeriv e3 k w) x).re = dR3 k (dR3 k (fun z => (w z).re)) x := by
      rw [← hre_k]; unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.reCLM ∘ dirDeriv e3 k w) x (e3 k)
      rw [hre_f.fderiv]; rfl
    have h2 : (dirDeriv e3 k (dirDeriv e3 k w) x).im = dR3 k (dR3 k (fun z => (w z).im)) x := by
      rw [← him_k]; unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.imCLM ∘ dirDeriv e3 k w) x (e3 k)
      rw [him_f.fderiv]; rfl
    apply Complex.ext <;> simp [h1, h2]
  have hlap : laplacian w x =
      ((lapR3 (fun z => (w z).re) x : ℝ) : ℂ) +
      Complex.I * ((lapR3 (fun z => (w z).im) x : ℝ) : ℂ) := by
    rw [laplacian_eq_sum_dirDeriv2 e3]
    unfold lapR3
    simp_rw [hd2, Fin.sum_univ_three]
    push_cast; ring
  have hw_eq : w x = (((w x).re : ℝ) : ℂ) + Complex.I * (((w x).im : ℝ) : ℂ) :=
    (Complex.re_add_im (w x)).symm.trans (by ring)
  unfold ksuConjOpC ksuConjOpR ksuSymOpR ksuAntiOpR
  rw [hlap]
  simp_rw [Fin.sum_univ_three, hd1]
  conv_lhs => rw [hw_eq]
  push_cast; ring

/-- **Exact 3D KSU Conjugation Identity:**
For every `x` with `|x 0| < m` and every `C²` complex function `u : R3 → ℂ`, setting
`W(z) = r(z)^{1/2} e^{τ φ(z)}`:
`ksuConjOpC (W * u) x = (r(x)² * W(x)) * (-laplacian u x)`. -/
theorem ksuConjOpC_exp_mul {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) {x : R3} (hx : |x 0| < m) :
    let W : R3 → ℝ := fun z => Real.sqrt (ksuR hm hma z) * Real.exp (τ * ksuPhi hm hma σ α z)
    ksuConjOpC hm hma σ α τ (fun z => (W z : ℂ) * u z) x =
      (((ksuR hm hma x ^ 2 * W x : ℝ) : ℂ)) * (-laplacian u x) := by
  intro W
  set r := ksuR hm hma
  set φ := ksuPhi hm hma σ α
  set φ' := ksuPhiDeriv hm hma σ α
  have hsr_cd : ContDiff ℝ 2 (fun z => Real.sqrt (r z)) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma z).ne'
  have hexp_cd : ContDiff ℝ 2 (fun z => Real.exp (τ * φ z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_ksuPhi hm hma σ α))
  have hW_cd : ContDiff ℝ 2 W := hsr_cd.mul hexp_cd
  have hWC_cd : ContDiff ℝ 2 (fun z => (W z : ℂ)) := Complex.ofRealCLM.contDiff.comp hW_cd
  have hr_pos : 0 < r x := ksuR_pos hm hma x
  have hsr_pos : 0 < Real.sqrt (r x) := Real.sqrt_pos.mpr hr_pos
  have hdW : ∀ (j : Fin 3) {z : R3}, |z 0| < m →
      dR3 j W z = ((1 / 2 : ℝ) + τ * φ' z) * ksuDisp a z j / r z ^ 2 * W z := fun j {z} hz => by
    have hsr_d := (hsr_cd.differentiable (by norm_num) z)
    have hexp_d := (hexp_cd.differentiable (by norm_num) z)
    have hr_d := ((contDiff_ksuR hm hma (n := 1)).differentiable one_ne_zero z)
    have hφ_d := ((contDiff_ksuPhi hm hma σ α (n := 1)).differentiable one_ne_zero z)
    have h1 : dR3 j (fun w => Real.sqrt (r w)) z =
        (2 * Real.sqrt (r z))⁻¹ * (ksuDisp a z j / r z) := by
      rw [dR3_sqrt hr_d (ksuR_pos hm hma z).ne' j, dR3_ksuR hm hma hz j]
    have h2 : dR3 j (fun w => Real.exp (τ * φ w)) z =
        (τ * φ' z * ksuDisp a z j / r z ^ 2) * Real.exp (τ * φ z) := by
      unfold dR3
      have hfd := (Real.hasDerivAt_exp (τ * φ z)).comp_hasFDerivAt z
        (hφ_d.hasFDerivAt.const_mul τ)
      change fderiv ℝ (Real.exp ∘ fun w => τ * φ w) z (e3 j) = _
      rw [hfd.fderiv]
      simp only [smul_apply, smul_eq_mul]
      change Real.exp (τ * φ z) * (τ * dR3 j φ z) = _
      rw [dR3_ksuPhi hm hma σ α hz j]; ring
    dsimp only [W]
    rw [dR3_mul hsr_d hexp_d j, h1, h2]
    dsimp only [r, φ, φ']
    have hrz := (ksuR_pos hm hma z).ne'
    have hsrz := (Real.sqrt_pos.mpr (ksuR_pos hm hma z)).ne'
    field_simp [hrz, hsrz]
    rw [Real.sq_sqrt (ksuR_pos hm hma z).le]
    ring
  have hd2W : ∀ j : Fin 3,
      dR3_2 j j W x =
        (((1 / 2 : ℝ) + τ * φ' x) / r x ^ 2 +
         (τ * α - 2 * ((1 / 2 : ℝ) + τ * φ' x) + ((1 / 2 : ℝ) + τ * φ' x) ^ 2) *
           ksuDisp a x j ^ 2 / r x ^ 4) * W x := fun j => by
    rw [← dR3_dR3 hW_cd j j x]
    have hopen : IsOpen {z : R3 | |z 0| < m} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs) continuous_const
    have hev : dR3 j W =ᶠ[𝓝 x]
        fun z => (((1 / 2 : ℝ) + τ * φ' z) * ksuDisp a z j) * (r z ^ 2)⁻¹ * W z :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
        rw [hdW j hz]; ring
    unfold dR3 at hev ⊢
    rw [hev.fderiv_eq]
    have hφ'_d : DifferentiableAt ℝ φ' x :=
      (contDiff_ksuPhiDeriv hm hma σ α (n := 1)).differentiable one_ne_zero x
    have hA_d : DifferentiableAt ℝ (fun z => (1 / 2 : ℝ) + τ * φ' z) x :=
      (differentiableAt_const _).fun_add (hφ'_d.const_mul τ)
    have hD_d : DifferentiableAt ℝ (fun z => ksuDisp a z j) x := by
      have heq : (fun z => ksuDisp a z j) = fun z => z j - (if j = 0 then a else 0) :=
        funext fun z => by rw [ksuDisp_apply]; split_ifs with hj <;> simp [hj]
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.fun_sub (differentiableAt_const _)
    have hr_d : DifferentiableAt ℝ r x :=
      (contDiff_ksuR hm hma (n := 1)).differentiable one_ne_zero x
    have hR2_d : DifferentiableAt ℝ (fun z => r z ^ 2) x := hr_d.fun_pow 2
    have hR2i_d : DifferentiableAt ℝ (fun z => (r z ^ 2)⁻¹) x :=
      hR2_d.fun_inv (pow_ne_zero 2 hr_pos.ne')
    have hW_d : DifferentiableAt ℝ W x := hW_cd.differentiable (by norm_num) x
    change dR3 j (fun z => (((1 / 2 : ℝ) + τ * φ' z) * ksuDisp a z j) * (r z ^ 2)⁻¹ * W z) x = _
    rw [dR3_mul ((hA_d.fun_mul hD_d).fun_mul hR2i_d) hW_d j,
        dR3_mul (hA_d.fun_mul hD_d) hR2i_d j,
        dR3_mul hA_d hD_d j,
        dR3_add (differentiableAt_const _) (hφ'_d.const_mul τ) j,
        dR3_const,
        dR3_const_mul τ hφ'_d j,
        dR3_ksuPhiDeriv hm hma σ α hx j,
        dR3_ksuDisp a j j x,
        dR3_inv hR2_d (pow_ne_zero 2 hr_pos.ne') j,
        dR3_pow hr_d 2 j,
        dR3_ksuR hm hma hx j,
        hdW j hx]
    simp only [↓reduceIte, Nat.cast_ofNat]
    dsimp only [r, φ']
    field_simp [(ksuR_pos hm hma x).ne']
    ring
  have hdWC : ∀ (j : Fin 3) (z : R3),
      dirDeriv e3 j (fun w => (W w : ℂ)) z = ((dR3 j W z : ℝ) : ℂ) := fun j z => by
    unfold dirDeriv dR3
    have hf := Complex.ofRealCLM.hasFDerivAt.comp z
      (hW_cd.differentiable (by norm_num) z).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ W) z (e3 j) = _
    rw [hf.fderiv]; rfl
  have hd2WC : ∀ j : Fin 3,
      dirDeriv2 e3 j (fun w => (W w : ℂ)) x = ((dR3_2 j j W x : ℝ) : ℂ) := fun j => by
    rw [← dirDeriv_dirDeriv_ksu j hWC_cd, ← dR3_dR3 hW_cd j j x]
    have hfun : dirDeriv e3 j (fun w => (W w : ℂ)) = fun z => ((dR3 j W z : ℝ) : ℂ) :=
      funext fun z => hdWC j z
    rw [hfun]; unfold dirDeriv dR3
    have hf := Complex.ofRealCLM.hasFDerivAt.comp x
      ((contDiff_dR3_ksu j hW_cd).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ dR3 j W) x (e3 j) = _
    rw [hf.fderiv]; rfl
  have hprod_d1 : ∀ (j : Fin 3) (z : R3),
      dirDeriv e3 j (fun w => (W w : ℂ) * u w) z =
        dirDeriv e3 j (fun w => (W w : ℂ)) z * u z + (W z : ℂ) * dirDeriv e3 j u z := fun j z =>
    dirDeriv_mul_ksu j (hWC_cd.differentiable (by norm_num) z)
      (hu.differentiable (by norm_num) z)
  have hprod_d2 : ∀ j : Fin 3,
      dirDeriv2 e3 j (fun w => (W w : ℂ) * u w) x =
        dirDeriv2 e3 j (fun w => (W w : ℂ)) x * u x +
        2 * dirDeriv e3 j (fun w => (W w : ℂ)) x * dirDeriv e3 j u x +
        (W x : ℂ) * dirDeriv2 e3 j u x := fun j => by
    rw [← dirDeriv_dirDeriv_ksu j (hWC_cd.mul hu), ← dirDeriv_dirDeriv_ksu j hWC_cd,
        ← dirDeriv_dirDeriv_ksu j hu]
    have hfun : dirDeriv e3 j (fun w => (W w : ℂ) * u w) =
        fun z => dirDeriv e3 j (fun w => (W w : ℂ)) z * u z + (W z : ℂ) * dirDeriv e3 j u z :=
      funext fun z => hprod_d1 j z
    rw [hfun]
    have h1 := ((contDiff_dirDeriv_ksu j hWC_cd).differentiable one_ne_zero x).fun_mul
      (hu.differentiable (by norm_num) x)
    have h2 := (hWC_cd.differentiable (by norm_num) x).fun_mul
      ((contDiff_dirDeriv_ksu j hu).differentiable one_ne_zero x)
    rw [dirDeriv_add_ksu j h1 h2,
        dirDeriv_mul_ksu j ((contDiff_dirDeriv_ksu j hWC_cd).differentiable one_ne_zero x)
          (hu.differentiable (by norm_num) x),
        dirDeriv_mul_ksu j (hWC_cd.differentiable (by norm_num) x)
          ((contDiff_dirDeriv_ksu j hu).differentiable one_ne_zero x)]
    ring
  have hsum_y : ((ksuDisp a x 0 : ℂ) ^ 2 + (ksuDisp a x 1 : ℂ) ^ 2 + (ksuDisp a x 2 : ℂ) ^ 2) =
      (ksuR hm hma x : ℂ) ^ 2 := by
    exact_mod_cast sum_sq_ksuDisp hm hma (le_of_lt hx)
  have hY : (ksuDisp a x 0 : ℂ) ^ 2 =
      (ksuR hm hma x : ℂ) ^ 2 - (ksuDisp a x 1 : ℂ) ^ 2 - (ksuDisp a x 2 : ℂ) ^ 2 := by
    linear_combination hsum_y
  have hrC : (ksuR hm hma x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  unfold ksuConjOpC
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
  simp only [Fin.sum_univ_three, hprod_d2, hprod_d1, hdWC, hd2WC, hdW _ hx, hd2W]
  dsimp only [r, φ']
  push_cast
  field_simp [hrC]
  ring_nf
  rw [hY]
  ring

/-- **EXACT 3D EUCLIDEAN KSU LOGARITHMIC CARLEMAN IDENTITY WITH ALL 6 BOUNDARY FACES:**
For ANY `L > 0`, `m > L / 2`, `a > m`, ANY `σ, α, τ : ℝ`, and ANY `C²` real function
`w : R3 → ℝ` vanishing on all 6 faces of `∂Q_L`:
```
∫_{Q_L} (L_τ w)² r⁻³ = ∫_{Q_L} (S w)² r⁻³ + ∫_{Q_L} (A w)² r⁻³
  + 4 α τ ∫_{Q_L} (y · ∇w)² r⁻³ + 4 α τ³ ∫_{Q_L} (φ')² w² r⁻³
  + ∑_j 2 τ (∫_{x_j = +L/2} (-φ') r⁻¹ y_j (∂_j w)² - ∫_{x_j = -L/2} (-φ') r⁻¹ y_j (∂_j w)²)
```
No microlocal analysis — pure 3D divergence theorem on the exact 4-term KSU flux field! -/
theorem ksu_carleman_identity_3D_real {L a m : ℝ} (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m)
    (hma : m < a) (σ α τ : ℝ) {w : R3 → ℝ} (hw : ContDiff ℝ 2 w)
    (hbdry : VanishesOnBoxBdry3DR L w) :
    ∫ x in boxSetND e3 L, ksuConjOpR hm hma σ α τ w x ^ 2 / ksuR hm hma x ^ 3 =
      (∫ x in boxSetND e3 L, ksuSymOpR hm hma σ α τ w x ^ 2 / ksuR hm hma x ^ 3) +
      (∫ x in boxSetND e3 L, ksuAntiOpR hm hma σ α τ w x ^ 2 / ksuR hm hma x ^ 3) +
      4 * α * τ * (∫ x in boxSetND e3 L,
        (∑ k : Fin 3, ksuDisp a x k * dR3 k w x) ^ 2 / ksuR hm hma x ^ 3) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L,
        ksuPhiDeriv hm hma σ α x ^ 2 * w x ^ 2 / ksuR hm hma x ^ 3) +
      ∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L, (-ksuPhiDeriv hm hma σ α (boxPoint e3 j (L / 2) y)) *
            ksuDisp a (boxPoint e3 j (L / 2) y) j *
            dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / ksuR hm hma (boxPoint e3 j (L / 2) y)) -
         (∫ y in boxCube 2 L, (-ksuPhiDeriv hm hma σ α (boxPoint e3 j (-L / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y) j *
            dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 / ksuR hm hma (boxPoint e3 j (-L / 2) y))) := by
  set r := ksuR hm hma
  set φ' := ksuPhiDeriv hm hma σ α
  let Dw : R3 → ℝ := fun x => ∑ k : Fin 3, ksuDisp a x k * dR3 k w x
  let Gsq : R3 → ℝ := fun x => ∑ k : Fin 3, dR3 k w x ^ 2
  let F : Fin 3 → R3 → ℝ := fun j x =>
    -4 * τ * φ' x * Dw x * dR3 j w x * (r x)⁻¹ +
    2 * τ * φ' x * Gsq x * ksuDisp a x j * (r x)⁻¹ -
    2 * τ * α * w x * dR3 j w x * (r x)⁻¹ +
    2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 * ksuDisp a x j * (r x ^ 3)⁻¹
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (dR3 k w) := fun k => contDiff_dR3_ksu k hw
  have hD_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun z => ksuDisp a z k) := fun k => by
    have heq : (fun z => ksuDisp a z k) = fun z => z k - (if k = 0 then a else 0) :=
      funext fun z => by rw [ksuDisp_apply]; split_ifs with hk <;> simp [hk]
    rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).sub contDiff_const
  have hφ'_c1 : ContDiff ℝ 1 φ' := contDiff_ksuPhiDeriv hm hma σ α
  have hr_c1 : ContDiff ℝ 1 r := contDiff_ksuR hm hma
  have hri_c1 : ContDiff ℝ 1 (fun z => (r z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (ksuR_pos hm hma z).ne').comp z hr_c1.contDiffAt
  have hr3i_c1 : ContDiff ℝ 1 (fun z => (r z ^ 3)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (pow_ne_zero 3 (ksuR_pos hm hma z).ne')).comp z
      (hr_c1.pow 3).contDiffAt
  have hDw_c1 : ContDiff ℝ 1 Dw := ContDiff.sum fun k _ => (hD_c1 k).mul (hd_c1 k)
  have hGsq_c1 : ContDiff ℝ 1 Gsq := ContDiff.sum fun k _ => (hd_c1 k).pow 2
  have hF_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (F j) := fun j =>
    ((((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).mul hri_c1).add
      (((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).mul hri_c1))).sub
      ((((contDiff_const.mul hw1).mul (hd_c1 j)).mul hri_c1))).add
      ((((((contDiff_const.mul ((contDiff_const.mul hφ'_c1).sub
        (contDiff_const.mul (hφ'_c1.pow 3)))).mul (hw1.pow 2)).mul (hD_c1 j)).mul hr3i_c1)))
  -- Exact pointwise divergence identity on {|x 0| < m}:
  -- 2 (S w)(A w) r⁻³ = ∑_j ∂_j F_j + 4 α τ (Dw)² r⁻³ + 4 α τ³ (φ')² w² r⁻³
  have hdiv_pt : ∀ x : R3, |x 0| < m →
      2 * ksuSymOpR hm hma σ α τ w x * ksuAntiOpR hm hma σ α τ w x / r x ^ 3 =
        (∑ j : Fin 3, dR3 j (F j) x) +
        4 * α * τ * Dw x ^ 2 / r x ^ 3 +
        4 * α * τ ^ 3 * φ' x ^ 2 * w x ^ 2 / r x ^ 3 := fun x hx => by
    have hrx : 0 < r x := ksuR_pos hm hma x
    have hsum_y : (ksuDisp a x 0) ^ 2 + (ksuDisp a x 1) ^ 2 + (ksuDisp a x 2) ^ 2 = r x ^ 2 :=
      sum_sq_ksuDisp hm hma (le_of_lt hx)
    have hdDw : ∀ j : Fin 3, dR3 j Dw x =
        dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x := fun j => by
      dsimp only [Dw]
      simp_rw [Fin.sum_univ_three]
      have hd0 : DifferentiableAt ℝ (fun z => ksuDisp a z 0 * dR3 0 w z) x :=
        ((hD_c1 0).mul (hd_c1 0)).differentiable one_ne_zero x
      have hd1 : DifferentiableAt ℝ (fun z => ksuDisp a z 1 * dR3 1 w z) x :=
        ((hD_c1 1).mul (hd_c1 1)).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (fun z => ksuDisp a z 2 * dR3 2 w z) x :=
        ((hD_c1 2).mul (hd_c1 2)).differentiable one_ne_zero x
      have hD0 := (hD_c1 0).differentiable one_ne_zero x
      have hD1 := (hD_c1 1).differentiable one_ne_zero x
      have hD2 := (hD_c1 2).differentiable one_ne_zero x
      have hw0' := (hd_c1 0).differentiable one_ne_zero x
      have hw1' := (hd_c1 1).differentiable one_ne_zero x
      have hw2' := (hd_c1 2).differentiable one_ne_zero x
      rw [dR3_add (hd0.fun_add hd1) hd2 j, dR3_add hd0 hd1 j,
          dR3_mul hD0 hw0' j, dR3_mul hD1 hw1' j, dR3_mul hD2 hw2' j,
          dR3_ksuDisp a 0 j x, dR3_ksuDisp a 1 j x, dR3_ksuDisp a 2 j x,
          dR3_dR3 hw j 0 x, dR3_dR3 hw j 1 x, dR3_dR3 hw j 2 x]
      fin_cases j <;> simp <;> ring
    have hdGsq : ∀ j : Fin 3, dR3 j Gsq x =
        ∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x := fun j => by
      dsimp only [Gsq]
      simp_rw [Fin.sum_univ_three]
      have h0 : DifferentiableAt ℝ (fun z => dR3 0 w z ^ 2) x :=
        ((hd_c1 0).pow 2).differentiable one_ne_zero x
      have h1 : DifferentiableAt ℝ (fun z => dR3 1 w z ^ 2) x :=
        ((hd_c1 1).pow 2).differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ (fun z => dR3 2 w z ^ 2) x :=
        ((hd_c1 2).pow 2).differentiable one_ne_zero x
      rw [dR3_add (h0.fun_add h1) h2 j, dR3_add h0 h1 j,
          dR3_pow ((hd_c1 0).differentiable one_ne_zero x) 2 j,
          dR3_pow ((hd_c1 1).differentiable one_ne_zero x) 2 j,
          dR3_pow ((hd_c1 2).differentiable one_ne_zero x) 2 j,
          dR3_dR3 hw j 0 x, dR3_dR3 hw j 1 x, dR3_dR3 hw j 2 x]
      simp only [Nat.cast_ofNat]; ring
    have hd_ri : ∀ j : Fin 3, dR3 j (fun z => (r z)⁻¹) x = -ksuDisp a x j / r x ^ 3 := fun j => by
      rw [dR3_inv (hr_c1.differentiable one_ne_zero x) hrx.ne' j, dR3_ksuR hm hma hx j]
      dsimp only [r]
      field_simp [(ksuR_pos hm hma x).ne']
    have hd_r3i : ∀ j : Fin 3, dR3 j (fun z => (r z ^ 3)⁻¹) x =
        -3 * ksuDisp a x j / r x ^ 5 := fun j => by
      rw [dR3_inv ((hr_c1.pow 3).differentiable one_ne_zero x) (pow_ne_zero 3 hrx.ne') j,
          dR3_pow (hr_c1.differentiable one_ne_zero x) 3 j, dR3_ksuR hm hma hx j]
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      dsimp only [r]
      field_simp [(ksuR_pos hm hma x).ne']
    have hdF : ∀ j : Fin 3, dR3 j (F j) x =
        (-4 * τ * (α * ksuDisp a x j / r x ^ 2) * Dw x * dR3 j w x / r x -
         4 * τ * φ' x * (dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x) *
           dR3 j w x / r x -
         4 * τ * φ' x * Dw x * dR3_2 j j w x / r x +
         4 * τ * φ' x * Dw x * dR3 j w x * ksuDisp a x j / r x ^ 3) +
        (2 * τ * (α * ksuDisp a x j / r x ^ 2) * Gsq x * ksuDisp a x j / r x +
         2 * τ * φ' x * (∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x) * ksuDisp a x j / r x +
         2 * τ * φ' x * Gsq x / r x -
         2 * τ * φ' x * Gsq x * ksuDisp a x j ^ 2 / r x ^ 3) -
        (2 * τ * α * dR3 j w x ^ 2 / r x + 2 * τ * α * w x * dR3_2 j j w x / r x -
         2 * τ * α * w x * dR3 j w x * ksuDisp a x j / r x ^ 3) +
        (2 * τ * ((1 / 4 : ℝ) - 3 * τ ^ 2 * φ' x ^ 2) * (α * ksuDisp a x j / r x ^ 2) *
           w x ^ 2 * ksuDisp a x j / r x ^ 3 +
         4 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x * dR3 j w x *
           ksuDisp a x j / r x ^ 3 +
         2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 / r x ^ 3 -
         6 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 *
           ksuDisp a x j ^ 2 / r x ^ 5) := fun j => by
      dsimp only [F]
      have hT1 : ContDiff ℝ 1 (fun z => -4 * τ * φ' z * Dw z * dR3 j w z * (r z)⁻¹) :=
        ((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).mul hri_c1)
      have hT2 : ContDiff ℝ 1 (fun z => 2 * τ * φ' z * Gsq z * ksuDisp a z j * (r z)⁻¹) :=
        ((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).mul hri_c1)
      have hT3 : ContDiff ℝ 1 (fun z => 2 * τ * α * w z * dR3 j w z * (r z)⁻¹) :=
        (((contDiff_const.mul hw1).mul (hd_c1 j)).mul hri_c1)
      have hT4 : ContDiff ℝ 1 (fun z =>
          2 * τ * ((1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) * w z ^ 2 *
            ksuDisp a z j * (r z ^ 3)⁻¹) :=
        (((((contDiff_const.mul ((contDiff_const.mul hφ'_c1).sub
          (contDiff_const.mul (hφ'_c1.pow 3)))).mul (hw1.pow 2)).mul (hD_c1 j)).mul hr3i_c1))
      rw [dR3_add (((hT1.add hT2).sub hT3).differentiable one_ne_zero x)
            (hT4.differentiable one_ne_zero x) j,
          dR3_sub ((hT1.add hT2).differentiable one_ne_zero x)
            (hT3.differentiable one_ne_zero x) j,
          dR3_add (hT1.differentiable one_ne_zero x) (hT2.differentiable one_ne_zero x) j]
      have hd1 : dR3 j (fun z => -4 * τ * φ' z * Dw z * dR3 j w z * (r z)⁻¹) x =
          -4 * τ * (α * ksuDisp a x j / r x ^ 2) * Dw x * dR3 j w x / r x -
          4 * τ * φ' x * (dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x) *
            dR3 j w x / r x -
          4 * τ * φ' x * Dw x * dR3_2 j j w x / r x +
          4 * τ * φ' x * Dw x * dR3 j w x * ksuDisp a x j / r x ^ 3 := by
        rw [dR3_mul ((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).differentiable
              one_ne_zero x) (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hφ'_c1).mul hDw_c1).differentiable one_ne_zero x)
              ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              (hDw_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (-4 * τ) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_ksuPhiDeriv hm hma σ α hx j, hdDw j, dR3_dR3 hw j j x, hd_ri j]
        dsimp only [r, φ']
        field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd2 : dR3 j (fun z => 2 * τ * φ' z * Gsq z * ksuDisp a z j * (r z)⁻¹) x =
          2 * τ * (α * ksuDisp a x j / r x ^ 2) * Gsq x * ksuDisp a x j / r x +
          2 * τ * φ' x * (∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x) * ksuDisp a x j / r x +
          2 * τ * φ' x * Gsq x / r x -
          2 * τ * φ' x * Gsq x * ksuDisp a x j ^ 2 / r x ^ 3 := by
        rw [dR3_mul ((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).differentiable
              one_ne_zero x) (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hφ'_c1).mul hGsq_c1).differentiable one_ne_zero x)
              ((hD_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              (hGsq_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_ksuPhiDeriv hm hma σ α hx j, hdGsq j, dR3_ksuDisp a j j x, hd_ri j]
        simp only [↓reduceIte]; dsimp only [r, φ']; field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd3 : dR3 j (fun z => 2 * τ * α * w z * dR3 j w z * (r z)⁻¹) x =
          2 * τ * α * dR3 j w x ^ 2 / r x + 2 * τ * α * w x * dR3_2 j j w x / r x -
          2 * τ * α * w x * dR3 j w x * ksuDisp a x j / r x ^ 3 := by
        rw [dR3_mul (((contDiff_const.mul hw1).mul (hd_c1 j)).differentiable one_ne_zero x)
              (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hw1).differentiable one_ne_zero x)
              ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ * α) (hw1.differentiable one_ne_zero x) j,
            dR3_dR3 hw j j x, hd_ri j]
        dsimp only [r]; field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd4 : dR3 j (fun z => 2 * τ * ((1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) * w z ^ 2 *
            ksuDisp a z j * (r z ^ 3)⁻¹) x =
          2 * τ * ((1 / 4 : ℝ) - 3 * τ ^ 2 * φ' x ^ 2) * (α * ksuDisp a x j / r x ^ 2) *
            w x ^ 2 * ksuDisp a x j / r x ^ 3 +
          4 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x * dR3 j w x *
            ksuDisp a x j / r x ^ 3 +
          2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 / r x ^ 3 -
          6 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 *
            ksuDisp a x j ^ 2 / r x ^ 5 := by
        have hP : ContDiff ℝ 1 (fun z => (1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) :=
          (contDiff_const.mul hφ'_c1).sub (contDiff_const.mul (hφ'_c1.pow 3))
        rw [dR3_mul ((((contDiff_const.mul hP).mul (hw1.pow 2)).mul (hD_c1 j)).differentiable
              one_ne_zero x) (hr3i_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hP).mul (hw1.pow 2)).differentiable one_ne_zero x)
              ((hD_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hP).differentiable one_ne_zero x)
              ((hw1.pow 2).differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ) (hP.differentiable one_ne_zero x) j,
            dR3_sub ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              ((contDiff_const.mul (hφ'_c1.pow 3)).differentiable one_ne_zero x) j,
            dR3_const_mul (1 / 4) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (τ ^ 2) ((hφ'_c1.pow 3).differentiable one_ne_zero x) j,
            dR3_pow (hφ'_c1.differentiable one_ne_zero x) 3 j,
            dR3_ksuPhiDeriv hm hma σ α hx j,
            dR3_pow (hw1.differentiable one_ne_zero x) 2 j,
            dR3_ksuDisp a j j x, hd_r3i j]
        simp only [↓reduceIte, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        dsimp only [r, φ']; field_simp [(ksuR_pos hm hma x).ne']; ring
      rw [hd1, hd2, hd3, hd4]
    have hs01 := dR3_2_symm hw 0 1 x
    have hs02 := dR3_2_symm hw 0 2 x
    have hs12 := dR3_2_symm hw 1 2 x
    have hY : ksuDisp a x 0 ^ 2 =
        ksuR hm hma x ^ 2 - ksuDisp a x 1 ^ 2 - ksuDisp a x 2 ^ 2 := by
      linarith [hsum_y]
    unfold ksuSymOpR ksuAntiOpR lapR3
    simp only [Fin.sum_univ_three, hdF]
    dsimp only [Dw, Gsq, r, φ']
    simp only [Fin.sum_univ_three]
    rw [hs01, hs02, hs12]
    field_simp [(ksuR_pos hm hma x).ne']
    ring_nf
    rw [hY]
    ring
  -- Boundary flux on each face x_j = ±L/2 simplifies to 2 τ (-φ') r⁻¹ y_j (∂_j w)²
  have hflux : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, dR3 j (F j) x =
        2 * τ *
          ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
              ksuDisp a (boxPoint e3 j (L / 2) y) j *
              dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y)) -
           (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
              ksuDisp a (boxPoint e3 j (-L / 2) y) j *
              dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y))) := fun j => by
    rw [integral_boxSet3DR_dR3_eq_face_sub_ksu hL j (hF_c1 j)]
    have hface : ∀ (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
        F j (boxPoint e3 j s y) =
          (2 * τ) * ((-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
            dR3 j w (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y)) := fun s hs y hy => by
      have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
        fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
      have hw0 : w (boxPoint e3 j s y) = 0 := by
        rcases hs with rfl | rfl
        · exact (hbdry j y hy_icc).1
        · exact (hbdry j y hy_icc).2
      have hDw_val : Dw (boxPoint e3 j s y) =
          ksuDisp a (boxPoint e3 j s y) j * dR3 j w (boxPoint e3 j s y) := by
        dsimp only [Dw]
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          rw [tangential_dR3_eq_zero_on_face_ksu hL hw1 hbdry j k hkj s hs y hy_icc, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hGsq_val : Gsq (boxPoint e3 j s y) = dR3 j w (boxPoint e3 j s y) ^ 2 := by
        dsimp only [Gsq]
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          rw [tangential_dR3_eq_zero_on_face_ksu hL hw1 hbdry j k hkj s hs y hy_icc]; norm_num
        · intro h; exact absurd (Finset.mem_univ j) h
      dsimp only [F]
      rw [hw0, hDw_val, hGsq_val]; ring
    have hcongr : ∫ y in boxCube 2 L, (F j (boxPoint e3 j (L / 2) y) -
          F j (boxPoint e3 j (-L / 2) y)) =
        ∫ y in boxCube 2 L, (2 * τ) *
          ((-φ' (boxPoint e3 j (L / 2) y)) * ksuDisp a (boxPoint e3 j (L / 2) y) j *
              dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y) -
           (-φ' (boxPoint e3 j (-L / 2) y)) * ksuDisp a (boxPoint e3 j (-L / 2) y) j *
              dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y)) :=
      setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => by
        rw [hface (L / 2) (Or.inl rfl) y hy, hface (-L / 2) (Or.inr rfl) y hy]; ring
    rw [hcongr, integral_const_mul, integral_sub]
    · refine integrableOn_boxCubeR_ksu L ?_
      have hc_bp := continuous_boxPoint e3 j (L / 2)
      exact ((((hφ'_c1.continuous.neg.comp hc_bp).mul ((hD_c1 j).continuous.comp hc_bp)).mul
        (((continuous_dR3_ksu j hw1).comp hc_bp).pow 2)).div
          (hr_c1.continuous.comp hc_bp) fun y => (ksuR_pos hm hma _).ne')
    · refine integrableOn_boxCubeR_ksu L ?_
      have hc_bp := continuous_boxPoint e3 j (-L / 2)
      exact ((((hφ'_c1.continuous.neg.comp hc_bp).mul ((hD_c1 j).continuous.comp hc_bp)).mul
        (((continuous_dR3_ksu j hw1).comp hc_bp).pow 2)).div
          (hr_c1.continuous.comp hc_bp) fun y => (ksuR_pos hm hma _).ne')
  -- Integrate (S w + A w)² / r³ = (S w)² / r³ + (A w)² / r³ + 2 (S w)(A w) / r³ over Q_L!
  have hc_S : Continuous (ksuSymOpR hm hma σ α τ w) := by
    unfold ksuSymOpR lapR3
    exact (((hr_c1.continuous.pow 2).neg.mul
      (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_2_ksu j j hw)).add
        hDw_c1.continuous).add
      ((continuous_const.sub (continuous_const.mul (hφ'_c1.continuous.pow 2))).mul hw.continuous)
  have hc_A : Continuous (ksuAntiOpR hm hma σ α τ w) :=
    ((continuous_const.mul hφ'_c1.continuous).mul hDw_c1.continuous).add
      (continuous_const.mul hw.continuous)
  have hc_r3 : ∀ x : R3, r x ^ 3 ≠ 0 := fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
  have hi_S : IntegrableOn (fun x => ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3)
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu ((hc_S.pow 2).div (hr_c1.continuous.pow 3) hc_r3)
  have hi_A : IntegrableOn (fun x => ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3)
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu ((hc_A.pow 2).div (hr_c1.continuous.pow 3) hc_r3)
  have hi_div : ∀ j : Fin 3, IntegrableOn (dR3 j (F j)) (boxSetND e3 L) volume := fun j =>
    integrableOn_box3_R_ksu (continuous_dR3_ksu j (hF_c1 j))
  have hi_divS : IntegrableOn (fun x => ∑ j : Fin 3, dR3 j (F j) x) (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_ksu j (hF_c1 j))
  have hi_Dw : IntegrableOn (fun x => 4 * α * τ * (Dw x ^ 2 / r x ^ 3))
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_const.mul
      ((hDw_c1.continuous.pow 2).div (hr_c1.continuous.pow 3) hc_r3))
  have hi_v2 : IntegrableOn (fun x => 4 * α * τ ^ 3 * (φ' x ^ 2 * w x ^ 2 / r x ^ 3))
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_const.mul
      (((hφ'_c1.continuous.pow 2).mul (hw.continuous.pow 2)).div (hr_c1.continuous.pow 3) hc_r3))
  have hi_SA : IntegrableOn (fun x => ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
      ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3) (boxSetND e3 L) volume := hi_S.add hi_A
  have hi_SAD : IntegrableOn (fun x => (ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
      ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3) + (∑ j : Fin 3, dR3 j (F j) x))
      (boxSetND e3 L) volume := hi_SA.add hi_divS
  have hi_SADD : IntegrableOn (fun x => ((ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
      ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3) + (∑ j : Fin 3, dR3 j (F j) x)) +
      4 * α * τ * (Dw x ^ 2 / r x ^ 3)) (boxSetND e3 L) volume := hi_SAD.add hi_Dw
  have hexp_pt : ∀ x ∈ boxSetND e3 L,
      ksuConjOpR hm hma σ α τ w x ^ 2 / r x ^ 3 =
        (((ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
          ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3) +
         (∑ j : Fin 3, dR3 j (F j) x)) +
        4 * α * τ * (Dw x ^ 2 / r x ^ 3)) +
        4 * α * τ ^ 3 * (φ' x ^ 2 * w x ^ 2 / r x ^ 3) := fun x hx => by
    have hx0 : |x 0| < m := by
      have h0 := hx 0
      rw [inner_e3_apply] at h0
      exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hd := hdiv_pt x hx0
    have hsq : ksuConjOpR hm hma σ α τ w x ^ 2 / r x ^ 3 =
        ksuSymOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
        ksuAntiOpR hm hma σ α τ w x ^ 2 / r x ^ 3 +
        2 * ksuSymOpR hm hma σ α τ w x * ksuAntiOpR hm hma σ α τ w x / r x ^ 3 := by
      unfold ksuConjOpR; ring
    rw [hsq, hd]; ring
  rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L) hexp_pt,
      integral_add hi_SADD hi_v2,
      integral_add hi_SAD hi_Dw,
      integral_add hi_SA hi_divS,
      integral_add hi_S hi_A,
      integral_finsetSum _ fun j _ => hi_div j,
      integral_const_mul, integral_const_mul]
  simp_rw [hflux]
  ring

/-- The 5-face unmeasured weighted boundary energy on `∂Q_L \ {x 0 = +L/2}`:
back face `{x 0 = -L/2}` plus all four side faces `{x 1 = ±L/2}` and `{x 2 = ±L/2}`. -/
def unmeasuredFiveFacesWeightedSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L σ α τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  (∫ y in boxCube 2 L,
      Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 0 (-L / 2) y)) *
        ‖dirDeriv e3 0 u (boxPoint e3 0 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
      Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 1 (L / 2) y)) *
        ‖dirDeriv e3 1 u (boxPoint e3 1 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
      Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 1 (-L / 2) y)) *
        ‖dirDeriv e3 1 u (boxPoint e3 1 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
      Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 2 (L / 2) y)) *
        ‖dirDeriv e3 2 u (boxPoint e3 2 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
      Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 2 (-L / 2) y)) *
        ‖dirDeriv e3 2 u (boxPoint e3 2 (-L / 2) y)‖ ^ 2)

/-- Single-face measured weighted boundary energy on ONLY the single face `{x 0 = +L/2}`
(`1/6` of `∂Q_L`). -/
def measuredSingleFaceWeightedSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L σ α τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  ∫ y in boxCube 2 L,
    Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 0 (L / 2) y)) *
      ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2

private lemma norm_sq_dirDeriv_W_mul_on_face {a m L σ α τ : ℝ} (hm : 0 < m) (hma : m < a)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hbdry : VanishesOnBoxBdry3D L u)
    (j : Fin 3) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2)
    {y : Fin 2 → ℝ} (hy : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) :
    let W : R3 → ℝ := fun z => Real.sqrt (ksuR hm hma z) * Real.exp (τ * ksuPhi hm hma σ α z)
    let x := boxPoint e3 j s y
    (dR3 j (fun z => W z * (u z).re) x ^ 2 + dR3 j (fun z => W z * (u z).im) x ^ 2) /
        ksuR hm hma x =
      Real.exp (2 * τ * ksuPhi hm hma σ α x) * ‖dirDeriv e3 j u x‖ ^ 2 := by
  intro W x
  have hW_cd : ContDiff ℝ 1 W := by
    refine (ContDiff.mul ?_ (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma σ α))))
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma z).ne'
  have hu0 : u x = 0 := by
    rcases hs with rfl | rfl
    · exact (hbdry j y hy).1
    · exact (hbdry j y hy).2
  have hre0 : (u x).re = 0 := by rw [hu0]; rfl
  have him0 : (u x).im = 0 := by rw [hu0]; rfl
  have hre_d : DifferentiableAt ℝ (fun z => (u z).re) x :=
    (Complex.reCLM.contDiff.comp hu).differentiable (by norm_num) x
  have him_d : DifferentiableAt ℝ (fun z => (u z).im) x :=
    (Complex.imCLM.contDiff.comp hu).differentiable (by norm_num) x
  have h1 : dR3 j (fun z => W z * (u z).re) x = W x * dR3 j (fun z => (u z).re) x := by
    rw [dR3_mul (hW_cd.differentiable one_ne_zero x) hre_d j, hre0, mul_zero, zero_add]
  have h2 : dR3 j (fun z => W z * (u z).im) x = W x * dR3 j (fun z => (u z).im) x := by
    rw [dR3_mul (hW_cd.differentiable one_ne_zero x) him_d j, him0, mul_zero, zero_add]
  have hnorm_d : ‖dirDeriv e3 j u x‖ ^ 2 =
      dR3 j (fun z => (u z).re) x ^ 2 + dR3 j (fun z => (u z).im) x ^ 2 := by
    have hre_f := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    have him_f := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    have hr' : (dirDeriv e3 j u x).re = dR3 j (fun z => (u z).re) x := by
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.reCLM ∘ u) x (e3 j)
      rw [hre_f.fderiv]; rfl
    have hi' : (dirDeriv e3 j u x).im = dR3 j (fun z => (u z).im) x := by
      unfold dirDeriv dR3
      change _ = fderiv ℝ (Complex.imCLM ∘ u) x (e3 j)
      rw [him_f.fderiv]; rfl
    rw [Complex.sq_norm, Complex.normSq_apply, hr', hi']; ring
  rw [h1, h2, hnorm_d]
  have hWsq : W x ^ 2 / ksuR hm hma x = Real.exp (2 * τ * ksuPhi hm hma σ α x) := by
    dsimp only [W]
    rw [mul_pow, Real.sq_sqrt (ksuR_pos hm hma x).le, ← Real.exp_nat_mul]
    have hr := (ksuR_pos hm hma x).ne'
    have hex : (2 : ℕ) * (τ * ksuPhi hm hma σ α x) = 2 * τ * ksuPhi hm hma σ α x := by
      push_cast; ring
    rw [hex]; field_simp [hr]
  calc ((W x * dR3 j (fun z => (u z).re) x) ^ 2 + (W x * dR3 j (fun z => (u z).im) x) ^ 2) /
          ksuR hm hma x
      = (W x ^ 2 / ksuR hm hma x) *
          (dR3 j (fun z => (u z).re) x ^ 2 + dR3 j (fun z => (u z).im) x ^ 2) := by ring
    _ = _ := by rw [hWsq]

/-- **Complex 3D KSU Single-Face Carleman Estimate with Potential `q`:**
For `σ = -1`, `α = c₀ / τ` (`c₀ > 0`), `a > m > L / 2`, `τ > 0` large enough that
`1 / 2 ≤ -φ'(x) ≤ 3 / 2` on `Q_L` and `4 M_q² R_max⁴ ≤ c₀ τ²`:
the bulk weighted `L²` norm AND ALL **FIVE unmeasured faces** are controlled by the bulk PDE
residual `‖-Δ u + q u‖²` plus ONLY the **SINGLE measured face `{x 0 = +L/2}`** (`1/6` of `∂Q_L`)!
Notice the critical factor `2 τ * (3/2) * (a - L/2) = 3 τ (a - L/2)` on the single measured face,
with `c₀ τ²` on the bulk and `(L / 2) τ` on all 5 unmeasured faces! -/
theorem ksu_carleman_single_face_estimate_3D_complex {L a m c₀ M_q R_max τ : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ : 0 < τ)
    (_hRmax : 0 < R_max)
    (hR_le : ∀ x ∈ closedBox3 L, ksuR hm hma x ≤ R_max)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ≤ 3 / 2)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    {q : R3 → ℂ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M_q)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hbdry : VanishesOnBoxBdry3D L u) :
    (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
        Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) x) * ‖u x‖ ^ 2 / ksuR hm hma x ^ 2) +
      (L / 2) * τ * unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ u ≤
      2 * (∫ x in boxSetND e3 L,
        ksuR hm hma x ^ 2 * Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) x) *
          ‖-laplacian u x + q x * u x‖ ^ 2) +
      3 * (a - L / 2) * τ * measuredSingleFaceWeightedSq hm hma L (-1) (c₀ / τ) τ u := by
  set α := c₀ / τ
  set r := ksuR hm hma
  set φ := ksuPhi hm hma (-1) α
  set φ' := ksuPhiDeriv hm hma (-1) α
  let W : R3 → ℝ := fun z => Real.sqrt (r z) * Real.exp (τ * φ z)
  let w_re : R3 → ℝ := fun z => W z * (u z).re
  let w_im : R3 → ℝ := fun z => W z * (u z).im
  have hW_cd : ContDiff ℝ 2 W := by
    refine ContDiff.mul ?_ (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) α)))
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma z).ne'
  have hwre_cd : ContDiff ℝ 2 w_re := hW_cd.mul (Complex.reCLM.contDiff.comp hu)
  have hwim_cd : ContDiff ℝ 2 w_im := hW_cd.mul (Complex.imCLM.contDiff.comp hu)
  have hbd_re : VanishesOnBoxBdry3DR L w_re := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    exact ⟨by dsimp only [w_re]; rw [h1]; simp, by dsimp only [w_re]; rw [h2]; simp⟩
  have hbd_im : VanishesOnBoxBdry3DR L w_im := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    exact ⟨by dsimp only [w_im]; rw [h1]; simp, by dsimp only [w_im]; rw [h2]; simp⟩
  have hid_re := ksu_carleman_identity_3D_real hL hm hmL hma (-1) α τ hwre_cd hbd_re
  have hid_im := ksu_carleman_identity_3D_real hL hm hmL hma (-1) α τ hwim_cd hbd_im
  have hατ3 : α * τ ^ 3 = c₀ * τ ^ 2 := by
    dsimp only [α]; field_simp [hτ.ne']
  have hnn_int : ∀ (g : R3 → ℝ), (∀ x, 0 ≤ g x) → 0 ≤ ∫ x in boxSetND e3 L, g x :=
    fun g hg => setIntegral_nonneg (measurableSet_boxSetND e3 L) fun x _ => hg x
  have hα_pos : 0 < α := div_pos hc₀ hτ
  -- LHS sum = ∫ r² e^{2 τ φ} ‖-Δ u‖²
  have hlhs_eq :
      (∫ x in boxSetND e3 L, ksuConjOpR hm hma (-1) α τ w_re x ^ 2 / r x ^ 3) +
      (∫ x in boxSetND e3 L, ksuConjOpR hm hma (-1) α τ w_im x ^ 2 / r x ^ 3) =
      ∫ x in boxSetND e3 L, r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2 := by
    have hcont_w : ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w →
        Continuous (fun x => ksuConjOpR hm hma (-1) α τ w x ^ 2 / r x ^ 3) := fun {w} hw => by
      have hc : Continuous (ksuConjOpR hm hma (-1) α τ w) := by
        unfold ksuConjOpR ksuSymOpR ksuAntiOpR lapR3
        refine ((((contDiff_ksuR hm hma (n := 1)).continuous.pow 2).neg.mul
          (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_2_ksu j j hw)).add
          (continuous_finsetSum_ksu _ fun k _ =>
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
              (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
          ((continuous_const.sub (continuous_const.mul
            ((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.pow 2))).mul
              hw.continuous) |>.add
          (((continuous_const.mul (contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous).mul
            (continuous_finsetSum_ksu _ fun k _ =>
              (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
                (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
            (continuous_const.mul hw.continuous))
      exact (hc.pow 2).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    rw [← integral_add (integrableOn_box3_R_ksu (hcont_w hwre_cd))
        (integrableOn_box3_R_ksu (hcont_w hwim_cd))]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hx0 : |x 0| < m := by
      have h0 := hx 0
      rw [inner_e3_apply] at h0
      exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hWu_cd : ContDiff ℝ 2 (fun z => (W z : ℂ) * u z) :=
      (Complex.ofRealCLM.contDiff.comp hW_cd).mul hu
    have hsp := ksuConjOpC_split hm hma (-1) α τ hWu_cd x
    have hcj := ksuConjOpC_exp_mul hm hma (-1) α τ hu hx0
    have hre_w : (fun z => ((W z : ℂ) * u z).re) = w_re := funext fun z => by simp [w_re]
    have him_w : (fun z => ((W z : ℂ) * u z).im) = w_im := funext fun z => by simp [w_im]
    rw [hre_w, him_w] at hsp
    have hnsq : ‖ksuConjOpC hm hma (-1) α τ (fun z => (W z : ℂ) * u z) x‖ ^ 2 =
        ksuConjOpR hm hma (-1) α τ w_re x ^ 2 + ksuConjOpR hm hma (-1) α τ w_im x ^ 2 := by
      rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hnsq2 : ‖ksuConjOpC hm hma (-1) α τ (fun z => (W z : ℂ) * u z) x‖ ^ 2 =
        (r x ^ 2 * W x) ^ 2 * ‖-laplacian u x‖ ^ 2 := by
      rw [hcj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hWsq : (r x ^ 2 * W x) ^ 2 / r x ^ 3 = r x ^ 2 * Real.exp (2 * τ * φ x) := by
      dsimp only [W]
      rw [mul_pow, mul_pow, Real.sq_sqrt (ksuR_pos hm hma x).le, ← Real.exp_nat_mul]
      have hex : (2 : ℕ) * (τ * φ x) = 2 * τ * φ x := by push_cast; ring
      rw [hex]; field_simp [(ksuR_pos hm hma x).ne']; ring
    calc ksuConjOpR hm hma (-1) α τ w_re x ^ 2 / r x ^ 3 +
            ksuConjOpR hm hma (-1) α τ w_im x ^ 2 / r x ^ 3
        = (ksuConjOpR hm hma (-1) α τ w_re x ^ 2 +
            ksuConjOpR hm hma (-1) α τ w_im x ^ 2) / r x ^ 3 := by ring
      _ = ((r x ^ 2 * W x) ^ 2 / r x ^ 3) * ‖-laplacian u x‖ ^ 2 := by
          rw [← hnsq, hnsq2]; ring
      _ = _ := by rw [hWsq]
  -- Bulk w² lower bound: 4 α τ³ (∫ φ'² w_re² / r³ + ∫ φ'² w_im² / r³) ≥ c₀ τ² ∫ e^{2 τ φ} ‖u‖² / r²
  have hbulk_ge :
      c₀ * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2) ≤
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, φ' x ^ 2 * w_re x ^ 2 / r x ^ 3) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) := by
    rw [← mul_add, mul_assoc 4 α (τ ^ 3), hατ3]
    have hc_r : Continuous (fun x => φ' x ^ 2 * w_re x ^ 2 / r x ^ 3) :=
      (((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.pow 2).mul
        (hwre_cd.continuous.pow 2)).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    have hc_i : Continuous (fun x => φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) :=
      (((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.pow 2).mul
        (hwim_cd.continuous.pow 2)).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    have hc_l : Continuous (fun x => Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous)).mul
        (hu.continuous.norm.pow 2)).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2)
        fun x => pow_ne_zero 2 (ksuR_pos hm hma x).ne'
    rw [← integral_add (integrableOn_box3_R_ksu hc_r) (integrableOn_box3_R_ksu hc_i),
        show 4 * (c₀ * τ ^ 2) * (∫ x in boxSetND e3 L, _) =
          c₀ * τ ^ 2 * ∫ x in boxSetND e3 L,
            4 * (φ' x ^ 2 * w_re x ^ 2 / r x ^ 3 + φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) by
          rw [integral_const_mul]; ring]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (integrableOn_box3_R_ksu hc_l)
        ((integrableOn_box3_R_ksu hc_r).add (integrableOn_box3_R_ksu hc_i) |>.const_mul 4)
        (measurableSet_boxSetND e3 L) fun x hx => ?_) (by positivity)
    have hφ2 : (1 / 4 : ℝ) ≤ φ' x ^ 2 := by
      have hlo := (hφ_bd x (boxSetND_subset_closedBox3 L hx)).1
      nlinarith
    have hW2 : (w_re x ^ 2 + w_im x ^ 2) / r x ^ 3 =
        Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2 := by
      dsimp only [w_re, w_im, W]
      have hns : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsq : Real.sqrt (r x) ^ 2 = r x := Real.sq_sqrt (ksuR_pos hm hma x).le
      have hex : Real.exp (τ * φ x) ^ 2 = Real.exp (2 * τ * φ x) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hrx := (ksuR_pos hm hma x).ne'
      calc ((Real.sqrt (r x) * Real.exp (τ * φ x) * (u x).re) ^ 2 +
            (Real.sqrt (r x) * Real.exp (τ * φ x) * (u x).im) ^ 2) / r x ^ 3
          = (Real.sqrt (r x) ^ 2 * Real.exp (τ * φ x) ^ 2 *
              ((u x).re ^ 2 + (u x).im ^ 2)) / r x ^ 3 := by ring
        _ = (r x * Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2) / r x ^ 3 := by rw [hsq, hex, hns]
        _ = Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2 := by field_simp [hrx]
    have hnn : 0 ≤ Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2 := by positivity
    calc Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2
        ≤ (4 * φ' x ^ 2) * (Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2) := by
          nlinarith
      _ = 4 * (φ' x ^ 2 * w_re x ^ 2 / r x ^ 3 + φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) := by
          rw [← hW2]; ring
  -- Boundary sum: evaluate each of the 6 faces cleanly!
  have hface_sum : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
          dR3 j w_re (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y)) +
      (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
          dR3 j w_im (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y)) =
      ∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
        (Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) := fun j s hs => by
    have hc_bp := continuous_boxPoint e3 j s
    have hD_c : Continuous (fun z => ksuDisp a z j) := by
      have heq : (fun z => ksuDisp a z j) = fun z => z j - (if j = 0 then a else 0) :=
        funext fun z => by rw [ksuDisp_apply]; split_ifs with hj <;> simp [hj]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const
    have hr_c : Continuous r := (contDiff_ksuR hm hma (n := 1)).continuous
    have hφ'_c : Continuous φ' := (contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous
    have h1 : IntegrableOn (fun y => (-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
        dR3 j w_re (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y)) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L
        ((((hφ'_c.neg.comp hc_bp).mul (hD_c.comp hc_bp)).mul
          (((continuous_dR3_ksu j (hwre_cd.of_le (by norm_num))).comp hc_bp).pow 2)).div
            (hr_c.comp hc_bp) fun _ => (ksuR_pos hm hma _).ne')
    have h2 : IntegrableOn (fun y => (-φ' (boxPoint e3 j s y)) * ksuDisp a (boxPoint e3 j s y) j *
        dR3 j w_im (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y)) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L
        ((((hφ'_c.neg.comp hc_bp).mul (hD_c.comp hc_bp)).mul
          (((continuous_dR3_ksu j (hwim_cd.of_le (by norm_num))).comp hc_bp).pow 2)).div
            (hr_c.comp hc_bp) fun _ => (ksuR_pos hm hma _).ne')
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
    have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
      fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hnw := norm_sq_dirDeriv_W_mul_on_face (a := a) (m := m) (L := L) (σ := -1) (α := α)
      (τ := τ) hm hma hu hbdry j s hs hy_icc
    rw [← hnw]; ring
  have hbp_mem : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      ∀ y ∈ boxCube 2 L, boxPoint e3 j s y ∈ closedBox3 L := fun j s hs y hy => by
    refine ⟨fun k => (boxPoint e3 j s y) k, fun k _ => ?_, ?_⟩
    · dsimp only
      by_cases hkj : k = j
      · subst hkj; rw [boxPoint_e3_apply_same]
        rcases hs with rfl | rfl <;> constructor <;> linarith
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
        rw [boxPoint_e3_apply_succAbove]
        exact Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    · ext k
      have h1 : ⟪e3 k, boxCoordEquiv e3 (fun i => boxPoint e3 j s y i)⟫ =
          (boxCoordEquiv e3 (fun i => boxPoint e3 j s y i)) k := inner_e3_apply k _
      rw [← h1, boxCoordEquiv_apply, ← e3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hface_int : ∀ (j : Fin 3) (s : ℝ),
      IntegrableOn (fun y => Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
        ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) (boxCube 2 L) volume := fun j s =>
    integrableOn_boxCubeR_ksu L
      ((Real.continuous_exp.comp (continuous_const.mul
        ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp
          (continuous_boxPoint e3 j s)))).mul
        (((continuous_dirDeriv e3 j hu).comp (continuous_boxPoint e3 j s)).norm.pow 2))
  have hface_int_w : ∀ (j : Fin 3) (s : ℝ) (c : ℝ),
      IntegrableOn (fun y => c * (-φ' (boxPoint e3 j s y)) *
        (Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2)) (boxCube 2 L) volume := fun j s c =>
    integrableOn_boxCubeR_ksu L
      ((continuous_const.mul (((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.neg).comp
        (continuous_boxPoint e3 j s))).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp
            (continuous_boxPoint e3 j s)))).mul
          (((continuous_dirDeriv e3 j hu).comp (continuous_boxPoint e3 j s)).norm.pow 2)))
  have hdisp_bp : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ),
      ksuDisp a (boxPoint e3 j s y) j = if j = 0 then s - a else s := fun j s y => by
    by_cases hj : j = 0
    · subst hj; rw [ksuDisp_apply, boxPoint_e3_apply_same]
    · simp [hj, ksuDisp_apply, boxPoint_e3_apply_same]
  -- Bound each of the 5 unmeasured faces from below by (L/4) * face_energy,
  -- and the 1 measured face from below by -(3/2)(a - L/2) * face_energy!
  have h5_bd : (L / 2) * τ * unmeasuredFiveFacesWeightedSq hm hma L (-1) α τ u -
      3 * (a - L / 2) * τ * measuredSingleFaceWeightedSq hm hma L (-1) α τ u ≤
      (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
            ksuDisp a (boxPoint e3 j (L / 2) y) j *
            dR3 j w_re (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y)) -
         (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y) j *
            dR3 j w_re (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y)))) +
      (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
            ksuDisp a (boxPoint e3 j (L / 2) y) j *
            dR3 j w_im (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y)) -
         (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y) j *
            dR3 j w_im (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y)))) := by
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ j : Fin 3,
        2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
              ksuDisp a (boxPoint e3 j (L / 2) y) j *
              dR3 j w_re (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y)) -
            (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
              ksuDisp a (boxPoint e3 j (-L / 2) y) j *
              dR3 j w_re (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y))) +
        2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
              ksuDisp a (boxPoint e3 j (L / 2) y) j *
              dR3 j w_im (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y)) -
            (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
              ksuDisp a (boxPoint e3 j (-L / 2) y) j *
              dR3 j w_im (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y))) =
        2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y)) *
            ksuDisp a (boxPoint e3 j (L / 2) y) j *
            (Real.exp (2 * τ * φ (boxPoint e3 j (L / 2) y)) *
              ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) -
          (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y) j *
            (Real.exp (2 * τ * φ (boxPoint e3 j (-L / 2) y)) *
              ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2))) := fun j => by
      have hp := hface_sum j (L / 2) (Or.inl rfl)
      have hm' := hface_sum j (-L / 2) (Or.inr rfl)
      linear_combination (2 * τ) * hp - (2 * τ) * hm'
    simp_rw [hcomb, Fin.sum_univ_three]
    have h0p : -((3 / 2 : ℝ) * (a - L / 2)) * measuredSingleFaceWeightedSq hm hma L (-1) α τ u ≤
        ∫ y in boxCube 2 L, (-φ' (boxPoint e3 0 (L / 2) y)) *
          ksuDisp a (boxPoint e3 0 (L / 2) y) 0 *
          (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y)) *
            ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2) := by
      unfold measuredSingleFaceWeightedSq
      rw [← integral_const_mul]
      have hcongr : (fun y => (-φ' (boxPoint e3 0 (L / 2) y)) *
            ksuDisp a (boxPoint e3 0 (L / 2) y) 0 *
            (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y)) *
              ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2)) =
          fun y => (L / 2 - a) * (-φ' (boxPoint e3 0 (L / 2) y)) *
            (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y)) *
              ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2) := funext fun y => by
        rw [hdisp_bp]; simp only [↓reduceIte]; ring
      rw [hcongr]
      refine setIntegral_mono_on ((hface_int 0 (L / 2)).const_mul _)
        (hface_int_w 0 (L / 2) (L / 2 - a)) (measurableSet_boxCube 2 L) fun y hy => ?_
      have hhi := (hφ_bd _ (hbp_mem 0 (L / 2) (Or.inl rfl) y hy)).2
      have hnn : 0 ≤ Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y)) *
          ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2 := by positivity
      have hc : -((3 / 2 : ℝ) * (a - L / 2)) ≤ (L / 2 - a) * (-φ' (boxPoint e3 0 (L / 2) y)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right hc hnn
    have hunm : ∀ (j : Fin 3) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2) (sgn c_disp : ℝ),
        (∀ y, sgn * ksuDisp a (boxPoint e3 j s y) j = c_disp) → L / 2 ≤ c_disp →
        (L / 4) * (∫ y in boxCube 2 L, Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) ≤
        sgn * (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y)) *
          ksuDisp a (boxPoint e3 j s y) j *
          (Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2)) :=
      fun j s hs sgn c_disp hc_eq hc_ge => by
        rw [← integral_const_mul, ← integral_const_mul]
        have hcongr : (fun y => sgn * ((-φ' (boxPoint e3 j s y)) *
              ksuDisp a (boxPoint e3 j s y) j *
              (Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
                ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2))) =
            fun y => c_disp * (-φ' (boxPoint e3 j s y)) *
              (Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
                ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) := funext fun y => by
          rw [← hc_eq y]; ring
        rw [hcongr]
        refine setIntegral_mono_on ((hface_int j s).const_mul _)
          (hface_int_w j s c_disp) (measurableSet_boxCube 2 L) fun y hy => ?_
        have hlo := (hφ_bd _ (hbp_mem j s hs y hy)).1
        have hnn : 0 ≤ Real.exp (2 * τ * φ (boxPoint e3 j s y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
    have h0m := hunm 0 (-L / 2) (Or.inr rfl) (-1) (a + L / 2)
      (fun y => by rw [hdisp_bp]; simp; ring) (by linarith)
    have h1p := hunm 1 (L / 2) (Or.inl rfl) 1 (L / 2)
      (fun y => by rw [hdisp_bp]; simp) le_rfl
    have h1m := hunm 1 (-L / 2) (Or.inr rfl) (-1) (L / 2)
      (fun y => by rw [hdisp_bp]; simp; ring) le_rfl
    have h2p := hunm 2 (L / 2) (Or.inl rfl) 1 (L / 2)
      (fun y => by rw [hdisp_bp]; simp) le_rfl
    have h2m := hunm 2 (-L / 2) (Or.inr rfl) (-1) (L / 2)
      (fun y => by rw [hdisp_bp]; simp; ring) le_rfl
    have h2τ : (0 : ℝ) ≤ 2 * τ := by positivity
    have h0p' := mul_le_mul_of_nonneg_left h0p h2τ
    have h0m' := mul_le_mul_of_nonneg_left h0m h2τ
    have h1p' := mul_le_mul_of_nonneg_left h1p h2τ
    have h1m' := mul_le_mul_of_nonneg_left h1m h2τ
    have h2p' := mul_le_mul_of_nonneg_left h2p h2τ
    have h2m' := mul_le_mul_of_nonneg_left h2m h2τ
    unfold unmeasuredFiveFacesWeightedSq
    linarith only [h0p', h0m', h1p', h1m', h2p', h2m']
  -- Step 3: Absorb q * u on the RHS using (c₀ / 2) τ² on the LHS!
  have hrhs_split :
      ∫ x in boxSetND e3 L, r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2 ≤
      2 * (∫ x in boxSetND e3 L, r x ^ 2 * Real.exp (2 * τ * φ x) *
          ‖-laplacian u x + q x * u x‖ ^ 2) +
      (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2) := by
    have hlap_c : Continuous (laplacian u) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 u)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu
    have hW2_c : Continuous (fun x => r x ^ 2 * Real.exp (2 * τ * φ x)) :=
      ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous))
    have hi_lhs : IntegrableOn (fun x => r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2)
        (boxSetND e3 L) volume :=
      integrableOn_box3_R_ksu (hW2_c.mul (hlap_c.neg.norm.pow 2))
    have hi_p : IntegrableOn (fun x => 2 * (r x ^ 2 * Real.exp (2 * τ * φ x) *
        ‖-laplacian u x + q x * u x‖ ^ 2)) (boxSetND e3 L) volume :=
      integrableOn_box3_R_ksu (continuous_const.mul
        (hW2_c.mul ((hlap_c.neg.add (hq_cont.mul hu.continuous)).norm.pow 2)))
    have hi_q : IntegrableOn (fun x => (c₀ / 2) * τ ^ 2 *
        (Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 / r x ^ 2)) (boxSetND e3 L) volume :=
      integrableOn_box3_R_ksu (continuous_const.mul
        (((Real.continuous_exp.comp (continuous_const.mul
          (contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous)).mul
            (hu.continuous.norm.pow 2)).div
            ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2)
            fun x => pow_ne_zero 2 (ksuR_pos hm hma x).ne'))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi_p hi_q]
    refine setIntegral_mono_on hi_lhs (hi_p.add hi_q) (measurableSet_boxSetND e3 L) fun x hx => ?_
    have htri : ‖-laplacian u x‖ ^ 2 ≤ 2 * ‖-laplacian u x + q x * u x‖ ^ 2 +
        2 * ‖q x * u x‖ ^ 2 := by
      have h1 : ‖-laplacian u x‖ ≤ ‖-laplacian u x + q x * u x‖ + ‖q x * u x‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (-laplacian u x + q x * u x) (q x * u x)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖-laplacian u x + q x * u x‖ - ‖q x * u x‖)]
    have hqx : ‖q x * u x‖ ^ 2 ≤ M_q ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hx) 2) (sq_nonneg _)
    have hr4 : r x ^ 4 ≤ R_max ^ 4 :=
      pow_le_pow_left₀ (ksuR_pos hm hma x).le (hR_le x (boxSetND_subset_closedBox3 L hx)) 4
    have hrx : 0 < r x := ksuR_pos hm hma x
    have hq_abs : 2 * r x ^ 2 * M_q ^ 2 ≤ (c₀ / 2) * τ ^ 2 / r x ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrx)]
      have h1 : 2 * r x ^ 2 * M_q ^ 2 * r x ^ 2 = 2 * M_q ^ 2 * r x ^ 4 := by ring
      rw [h1]
      have h2 : 2 * M_q ^ 2 * r x ^ 4 ≤ 2 * M_q ^ 2 * R_max ^ 4 :=
        mul_le_mul_of_nonneg_left hr4 (by positivity)
      linarith only [h2, hτ_q]
    have henn : 0 ≤ Real.exp (2 * τ * φ x) := (Real.exp_pos _).le
    calc r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2
        ≤ r x ^ 2 * Real.exp (2 * τ * φ x) *
            (2 * ‖-laplacian u x + q x * u x‖ ^ 2 + 2 * (M_q ^ 2 * ‖u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [htri, hqx]) (by positivity)
      _ = 2 * (r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
            (2 * r x ^ 2 * M_q ^ 2) * (Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2) := by ring
      _ ≤ 2 * (r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
            ((c₀ / 2) * τ ^ 2 / r x ^ 2) * (Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  -- Combine all nonneg bulk terms from hid_re + hid_im!
  have hS1 := hnn_int (fun x => ksuSymOpR hm hma (-1) α τ w_re x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hS2 := hnn_int (fun x => ksuSymOpR hm hma (-1) α τ w_im x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hA1 := hnn_int (fun x => ksuAntiOpR hm hma (-1) α τ w_re x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hA2 := hnn_int (fun x => ksuAntiOpR hm hma (-1) α τ w_im x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hD1 := hnn_int (fun x => (∑ k : Fin 3, ksuDisp a x k * dR3 k w_re x) ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hD2 := hnn_int (fun x => (∑ k : Fin 3, ksuDisp a x k * dR3 k w_im x) ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have h4D1 : 0 ≤ 4 * α * τ * ∫ x in boxSetND e3 L,
      (∑ k : Fin 3, ksuDisp a x k * dR3 k w_re x) ^ 2 / r x ^ 3 :=
    mul_nonneg (by positivity) hD1
  have h4D2 : 0 ≤ 4 * α * τ * ∫ x in boxSetND e3 L,
      (∑ k : Fin 3, ksuDisp a x k * dR3 k w_im x) ^ 2 / r x ^ 3 :=
    mul_nonneg (by positivity) hD2
  linarith only [hid_re, hid_im, hlhs_eq, hbulk_ge, h5_bd, hrhs_split,
    hS1, hS2, hA1, hA2, h4D1, h4D2]

/-- Open cube `(-L/2, L/2)³` inside `R3`. -/
def openBox3 (L : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}

/-- **Zero-Boundary Compact-Support KSU Carleman Estimate for BOTH Signs `σ ∈ {-1, 1}`:**
For ANY `σ : ℝ`, `α = c₀ / τ` (`c₀ > 0`), and ANY `C²` complex function `v` with
`tsupport v ⊆ openBox3 L'` (so BOTH `v = 0` and `∇v = 0` on all 6 faces of `∂Q_{L'}`!),
whenever `φ'_σ(x)² ≥ 1 / 4` on `Q_{L'}` and `4 M_q² R_max⁴ ≤ c₀ τ²`:
`∫_{Q_{L'}} ‖v‖² ≤ (4 R_max⁴ / (c₀ τ²)) ∫_{Q_{L'}} ‖e^{+τ φ_σ} (-Δ + q)(e^{-τ φ_σ} v)‖²`.
This single theorem yields the adjoint `O(1/τ)` Carleman estimates for BOTH `u₁` (`σ = -1`) and
`u₂` (`σ = +1`)! -/
theorem ksu_carleman_compact_support_estimate_3D_complex {L' a m σ c₀ M_q R_max τ : ℝ}
    (hL' : 0 < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ : 0 < τ)
    (hRmax : 0 < R_max)
    (hR_le : ∀ x ∈ closedBox3 L', ksuR hm hma x ≤ R_max)
    (hφ_bd : ∀ x ∈ closedBox3 L',
      (1 / 4 : ℝ) ≤ ksuPhiDeriv hm hma σ (c₀ / τ) x ^ 2)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    {q : R3 → ℂ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L', ‖q x‖ ≤ M_q)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ openBox3 L') :
    ∫ x in boxSetND e3 L', ‖v x‖ ^ 2 ≤
      (4 * R_max ^ 4 / (c₀ * τ ^ 2)) *
        ∫ x in boxSetND e3 L',
          ‖((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) *
            (-laplacian (fun z =>
                ((Real.exp (-τ * ksuPhi hm hma σ (c₀ / τ) z) : ℝ) : ℂ) * v z) x +
              q x * (((Real.exp (-τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * v x))‖ ^ 2 := by
  set α := c₀ / τ
  set φ := ksuPhi hm hma σ α
  set r := ksuR hm hma
  set φ' := ksuPhiDeriv hm hma σ α
  let u : R3 → ℂ := fun z => ((Real.exp (-τ * φ z) : ℝ) : ℂ) * v z
  let W : R3 → ℝ := fun z => Real.sqrt (r z) * Real.exp (τ * φ z)
  let w_re : R3 → ℝ := fun z => W z * (u z).re
  let w_im : R3 → ℝ := fun z => W z * (u z).im
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_ksuPhi hm hma σ α
  have hu_cd : ContDiff ℝ 2 u :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul hφ_cd))).mul hv
  have hW_cd : ContDiff ℝ 2 W := by
    refine ContDiff.mul ?_ (Real.contDiff_exp.comp (contDiff_const.mul hφ_cd))
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma z).ne'
  have hwre_cd : ContDiff ℝ 2 w_re := hW_cd.mul (Complex.reCLM.contDiff.comp hu_cd)
  have hwim_cd : ContDiff ℝ 2 w_im := hW_cd.mul (Complex.imCLM.contDiff.comp hu_cd)
  have hnot_open : ∀ (j : Fin 3) (s : ℝ), (s = L' / 2 ∨ s = -L' / 2) → ∀ y : Fin 2 → ℝ,
      boxPoint e3 j s y ∉ tsupport v := fun j s hs y hmem => by
    have h0 := hsupp hmem j
    rw [boxPoint_e3_apply_same] at h0
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)] at h0; linarith
    · rw [neg_div, abs_neg, abs_of_pos (by linarith)] at h0; linarith
  have hev_zero_face : ∀ (j : Fin 3) (s : ℝ), (s = L' / 2 ∨ s = -L' / 2) → ∀ y : Fin 2 → ℝ,
      w_re =ᶠ[𝓝 (boxPoint e3 j s y)] 0 ∧ w_im =ᶠ[𝓝 (boxPoint e3 j s y)] 0 := fun j s hs y => by
    have hopen : IsOpen (tsupport v)ᶜ := isClosed_tsupport v |>.isOpen_compl
    have hev_v : v =ᶠ[𝓝 (boxPoint e3 j s y)] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds (hnot_open j s hs y)) fun z hz =>
        image_eq_zero_of_notMem_tsupport hz
    refine ⟨hev_v.mono fun z hz => ?_, hev_v.mono fun z hz => ?_⟩
    · dsimp only [w_re, u, Pi.zero_apply] at hz ⊢; rw [hz]; simp
    · dsimp only [w_im, u, Pi.zero_apply] at hz ⊢; rw [hz]; simp
  have hbd_re : VanishesOnBoxBdry3DR L' w_re := fun j y _ =>
    ⟨(hev_zero_face j (L' / 2) (Or.inl rfl) y).1.eq_of_nhds,
     (hev_zero_face j (-L' / 2) (Or.inr rfl) y).1.eq_of_nhds⟩
  have hbd_im : VanishesOnBoxBdry3DR L' w_im := fun j y _ =>
    ⟨(hev_zero_face j (L' / 2) (Or.inl rfl) y).2.eq_of_nhds,
     (hev_zero_face j (-L' / 2) (Or.inr rfl) y).2.eq_of_nhds⟩
  have hd_zero_re : ∀ (j : Fin 3) (s : ℝ), (s = L' / 2 ∨ s = -L' / 2) → ∀ y : Fin 2 → ℝ,
      dR3 j w_re (boxPoint e3 j s y) = 0 := fun j s hs y => by
    unfold dR3; rw [(hev_zero_face j s hs y).1.fderiv_eq]; simp
  have hd_zero_im : ∀ (j : Fin 3) (s : ℝ), (s = L' / 2 ∨ s = -L' / 2) → ∀ y : Fin 2 → ℝ,
      dR3 j w_im (boxPoint e3 j s y) = 0 := fun j s hs y => by
    unfold dR3; rw [(hev_zero_face j s hs y).2.fderiv_eq]; simp
  have hid_re := ksu_carleman_identity_3D_real hL' hm hmL' hma σ α τ hwre_cd hbd_re
  have hid_im := ksu_carleman_identity_3D_real hL' hm hmL' hma σ α τ hwim_cd hbd_im
  -- Every boundary integral vanishes identically!
  have hbd_sum_re : (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L', (-φ' (boxPoint e3 j (L' / 2) y)) *
            ksuDisp a (boxPoint e3 j (L' / 2) y) j *
            dR3 j w_re (boxPoint e3 j (L' / 2) y) ^ 2 / r (boxPoint e3 j (L' / 2) y)) -
         (∫ y in boxCube 2 L', (-φ' (boxPoint e3 j (-L' / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L' / 2) y) j *
            dR3 j w_re (boxPoint e3 j (-L' / 2) y) ^ 2 / r (boxPoint e3 j (-L' / 2) y)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ∀ y : Fin 2 → ℝ, dR3 j w_re (boxPoint e3 j (L' / 2) y) = 0 :=
      hd_zero_re j (L' / 2) (Or.inl rfl)
    have h2 : ∀ y : Fin 2 → ℝ, dR3 j w_re (boxPoint e3 j (-L' / 2) y) = 0 :=
      hd_zero_re j (-L' / 2) (Or.inr rfl)
    simp [h1, h2]
  have hbd_sum_im : (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L', (-φ' (boxPoint e3 j (L' / 2) y)) *
            ksuDisp a (boxPoint e3 j (L' / 2) y) j *
            dR3 j w_im (boxPoint e3 j (L' / 2) y) ^ 2 / r (boxPoint e3 j (L' / 2) y)) -
         (∫ y in boxCube 2 L', (-φ' (boxPoint e3 j (-L' / 2) y)) *
            ksuDisp a (boxPoint e3 j (-L' / 2) y) j *
            dR3 j w_im (boxPoint e3 j (-L' / 2) y) ^ 2 / r (boxPoint e3 j (-L' / 2) y)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ∀ y : Fin 2 → ℝ, dR3 j w_im (boxPoint e3 j (L' / 2) y) = 0 :=
      hd_zero_im j (L' / 2) (Or.inl rfl)
    have h2 : ∀ y : Fin 2 → ℝ, dR3 j w_im (boxPoint e3 j (-L' / 2) y) = 0 :=
      hd_zero_im j (-L' / 2) (Or.inr rfl)
    simp [h1, h2]
  rw [hbd_sum_re, add_zero] at hid_re
  rw [hbd_sum_im, add_zero] at hid_im
  have hα_pos : 0 < α := div_pos hc₀ hτ
  have hατ3 : α * τ ^ 3 = c₀ * τ ^ 2 := by dsimp only [α]; field_simp [hτ.ne']
  have hnn_int : ∀ (g : R3 → ℝ), (∀ x, 0 ≤ g x) → 0 ≤ ∫ x in boxSetND e3 L', g x :=
    fun g hg => setIntegral_nonneg (measurableSet_boxSetND e3 L') fun x _ => hg x
  -- Notice W * u = √r * v since e^{τ φ} * e^{-τ φ} = 1!
  have hWu_eq : ∀ z : R3, ((W z : ℝ) : ℂ) * u z = ((Real.sqrt (r z) : ℝ) : ℂ) * v z := fun z => by
    dsimp only [W, u]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    exact_mod_cast (show Real.sqrt (r z) * Real.exp (τ * φ z) * Real.exp (-τ * φ z) =
        Real.sqrt (r z) by rw [mul_assoc, ← Real.exp_add]; simp)
  -- LHS sum = ∫ r² e^{2 τ φ} ‖-Δ u‖²
  have hlhs_eq :
      (∫ x in boxSetND e3 L', ksuConjOpR hm hma σ α τ w_re x ^ 2 / r x ^ 3) +
      (∫ x in boxSetND e3 L', ksuConjOpR hm hma σ α τ w_im x ^ 2 / r x ^ 3) =
      ∫ x in boxSetND e3 L', r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2 := by
    have hcont_w : ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w →
        Continuous (fun x => ksuConjOpR hm hma σ α τ w x ^ 2 / r x ^ 3) := fun {w} hw => by
      have hc : Continuous (ksuConjOpR hm hma σ α τ w) := by
        unfold ksuConjOpR ksuSymOpR ksuAntiOpR lapR3
        refine ((((contDiff_ksuR hm hma (n := 1)).continuous.pow 2).neg.mul
          (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_2_ksu j j hw)).add
          (continuous_finsetSum_ksu _ fun k _ =>
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
              (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
          ((continuous_const.sub (continuous_const.mul
            ((contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous.pow 2))).mul
              hw.continuous) |>.add
          (((continuous_const.mul (contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous).mul
            (continuous_finsetSum_ksu _ fun k _ =>
              (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
                (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
            (continuous_const.mul hw.continuous))
      exact (hc.pow 2).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    rw [← integral_add (integrableOn_box3_R_ksu (hcont_w hwre_cd))
        (integrableOn_box3_R_ksu (hcont_w hwim_cd))]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun x hx => ?_
    have hx0 : |x 0| < m := by
      have h0 := hx 0
      rw [inner_e3_apply] at h0
      exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hWu_cd : ContDiff ℝ 2 (fun z => (W z : ℂ) * u z) :=
      (Complex.ofRealCLM.contDiff.comp hW_cd).mul hu_cd
    have hsp := ksuConjOpC_split hm hma σ α τ hWu_cd x
    have hcj := ksuConjOpC_exp_mul hm hma σ α τ hu_cd hx0
    have hre_w : (fun z => ((W z : ℂ) * u z).re) = w_re := funext fun z => by simp [w_re]
    have him_w : (fun z => ((W z : ℂ) * u z).im) = w_im := funext fun z => by simp [w_im]
    rw [hre_w, him_w] at hsp
    have hnsq : ‖ksuConjOpC hm hma σ α τ (fun z => (W z : ℂ) * u z) x‖ ^ 2 =
        ksuConjOpR hm hma σ α τ w_re x ^ 2 + ksuConjOpR hm hma σ α τ w_im x ^ 2 := by
      rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hnsq2 : ‖ksuConjOpC hm hma σ α τ (fun z => (W z : ℂ) * u z) x‖ ^ 2 =
        (r x ^ 2 * W x) ^ 2 * ‖-laplacian u x‖ ^ 2 := by
      rw [hcj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hWsq : (r x ^ 2 * W x) ^ 2 / r x ^ 3 = r x ^ 2 * Real.exp (2 * τ * φ x) := by
      dsimp only [W]
      rw [mul_pow, mul_pow, Real.sq_sqrt (ksuR_pos hm hma x).le, ← Real.exp_nat_mul]
      have hex : (2 : ℕ) * (τ * φ x) = 2 * τ * φ x := by push_cast; ring
      rw [hex]; field_simp [(ksuR_pos hm hma x).ne']; ring
    calc ksuConjOpR hm hma σ α τ w_re x ^ 2 / r x ^ 3 +
            ksuConjOpR hm hma σ α τ w_im x ^ 2 / r x ^ 3
        = (ksuConjOpR hm hma σ α τ w_re x ^ 2 +
            ksuConjOpR hm hma σ α τ w_im x ^ 2) / r x ^ 3 := by ring
      _ = ((r x ^ 2 * W x) ^ 2 / r x ^ 3) * ‖-laplacian u x‖ ^ 2 := by
          rw [← hnsq, hnsq2]; ring
      _ = _ := by rw [hWsq]
  -- Bulk lower bound: c₀ τ² ∫ ‖v‖² / r² ≤ 4 α τ³ ∫ φ'² (w_re² + w_im²) / r³
  have hbulk_ge :
      c₀ * τ ^ 2 * (∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2) ≤
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L', φ' x ^ 2 * w_re x ^ 2 / r x ^ 3) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L', φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) := by
    rw [← mul_add, mul_assoc 4 α (τ ^ 3), hατ3]
    have hc_r : Continuous (fun x => φ' x ^ 2 * w_re x ^ 2 / r x ^ 3) :=
      (((contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous.pow 2).mul
        (hwre_cd.continuous.pow 2)).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    have hc_i : Continuous (fun x => φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) :=
      (((contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous.pow 2).mul
        (hwim_cd.continuous.pow 2)).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma x).ne'
    have hc_l : Continuous (fun x => ‖v x‖ ^ 2 / r x ^ 2) :=
      (hv.continuous.norm.pow 2).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2)
        fun x => pow_ne_zero 2 (ksuR_pos hm hma x).ne'
    rw [← integral_add (integrableOn_box3_R_ksu hc_r) (integrableOn_box3_R_ksu hc_i),
        show 4 * (c₀ * τ ^ 2) * (∫ x in boxSetND e3 L', _) =
          c₀ * τ ^ 2 * ∫ x in boxSetND e3 L',
            4 * (φ' x ^ 2 * w_re x ^ 2 / r x ^ 3 + φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) by
          rw [integral_const_mul]; ring]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (integrableOn_box3_R_ksu hc_l)
        ((integrableOn_box3_R_ksu hc_r).add (integrableOn_box3_R_ksu hc_i) |>.const_mul 4)
        (measurableSet_boxSetND e3 L') fun x hx => ?_) (by positivity)
    have hφ2 := hφ_bd x (boxSetND_subset_closedBox3 L' hx)
    have hW2 : (w_re x ^ 2 + w_im x ^ 2) / r x ^ 3 = ‖v x‖ ^ 2 / r x ^ 2 := by
      have hns : w_re x ^ 2 + w_im x ^ 2 = ‖((W x : ℝ) : ℂ) * u x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w_re, w_im]; ring
      rw [hns, hWu_eq x, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (ksuR_pos hm hma x).le]
      dsimp only [r]
      field_simp [(ksuR_pos hm hma x).ne']
    have hnn : 0 ≤ ‖v x‖ ^ 2 / r x ^ 2 := by positivity
    calc ‖v x‖ ^ 2 / r x ^ 2
        ≤ (4 * φ' x ^ 2) * (‖v x‖ ^ 2 / r x ^ 2) := by nlinarith
      _ = 4 * (φ' x ^ 2 * w_re x ^ 2 / r x ^ 3 + φ' x ^ 2 * w_im x ^ 2 / r x ^ 3) := by
          rw [← hW2]; ring
  -- Absorb q * u on the RHS!
  have hrhs_split :
      ∫ x in boxSetND e3 L', r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2 ≤
      2 * R_max ^ 2 * (∫ x in boxSetND e3 L',
          ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2) +
      (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2) := by
    have hlap_c : Continuous (laplacian u) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 u)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu_cd
    have hW2_c : Continuous (fun x => r x ^ 2 * Real.exp (2 * τ * φ x)) :=
      ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul hφ_cd.continuous))
    have hi_lhs : IntegrableOn (fun x => r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2)
        (boxSetND e3 L') volume :=
      integrableOn_box3_R_ksu (hW2_c.mul (hlap_c.neg.norm.pow 2))
    have hi_p : IntegrableOn (fun x => 2 * R_max ^ 2 *
        ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2)
        (boxSetND e3 L') volume :=
      integrableOn_box3_R_ksu (continuous_const.mul
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul hφ_cd.continuous))).mul
          (hlap_c.neg.add (hq_cont.mul hu_cd.continuous))).norm.pow 2))
    have hi_q : IntegrableOn (fun x => (c₀ / 2) * τ ^ 2 * (‖v x‖ ^ 2 / r x ^ 2))
        (boxSetND e3 L') volume :=
      integrableOn_box3_R_ksu (continuous_const.mul
        ((hv.continuous.norm.pow 2).div ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2)
          fun x => pow_ne_zero 2 (ksuR_pos hm hma x).ne'))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi_p hi_q]
    refine setIntegral_mono_on hi_lhs (hi_p.add hi_q) (measurableSet_boxSetND e3 L') fun x hx => ?_
    have hrx : 0 < r x := ksuR_pos hm hma x
    have hr_le := hR_le x (boxSetND_subset_closedBox3 L' hx)
    have hr2 : r x ^ 2 ≤ R_max ^ 2 := pow_le_pow_left₀ hrx.le hr_le 2
    have hr4 : r x ^ 4 ≤ R_max ^ 4 := pow_le_pow_left₀ hrx.le hr_le 4
    have htri : ‖-laplacian u x‖ ^ 2 ≤ 2 * ‖-laplacian u x + q x * u x‖ ^ 2 +
        2 * ‖q x * u x‖ ^ 2 := by
      have h1 : ‖-laplacian u x‖ ≤ ‖-laplacian u x + q x * u x‖ + ‖q x * u x‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (-laplacian u x + q x * u x) (q x * u x)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖-laplacian u x + q x * u x‖ - ‖q x * u x‖)]
    have hnorm_u : Real.exp (2 * τ * φ x) * ‖u x‖ ^ 2 = ‖v x‖ ^ 2 := by
      dsimp only [u]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      have h0 : 2 * τ * φ x + (2 : ℕ) * (-τ * φ x) = 0 := by push_cast; ring
      rw [h0, Real.exp_zero, one_mul]
    have hnorm_e : Real.exp (2 * τ * φ x) * ‖-laplacian u x + q x * u x‖ ^ 2 =
        ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hqx : Real.exp (2 * τ * φ x) * ‖q x * u x‖ ^ 2 ≤ M_q ^ 2 * ‖v x‖ ^ 2 := by
      rw [norm_mul, mul_pow, ← mul_assoc, mul_comm (Real.exp (2 * τ * φ x)), mul_assoc, hnorm_u]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hx) 2) (sq_nonneg _)
    have hq_abs : 2 * r x ^ 2 * M_q ^ 2 ≤ (c₀ / 2) * τ ^ 2 / r x ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrx)]
      have h1 : 2 * r x ^ 2 * M_q ^ 2 * r x ^ 2 = 2 * M_q ^ 2 * r x ^ 4 := by ring
      rw [h1]
      have h2 : 2 * M_q ^ 2 * r x ^ 4 ≤ 2 * M_q ^ 2 * R_max ^ 4 :=
        mul_le_mul_of_nonneg_left hr4 (by positivity)
      linarith only [h2, hτ_q]
    calc r x ^ 2 * Real.exp (2 * τ * φ x) * ‖-laplacian u x‖ ^ 2
        ≤ r x ^ 2 * Real.exp (2 * τ * φ x) *
            (2 * ‖-laplacian u x + q x * u x‖ ^ 2 + 2 * ‖q x * u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 2 * r x ^ 2 * (Real.exp (2 * τ * φ x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
            2 * r x ^ 2 * (Real.exp (2 * τ * φ x) * ‖q x * u x‖ ^ 2) := by ring
      _ ≤ 2 * R_max ^ 2 *
            ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2 +
            2 * r x ^ 2 * (M_q ^ 2 * ‖v x‖ ^ 2) := by
          rw [hnorm_e]
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hr2]) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hqx (by positivity))
      _ ≤ 2 * R_max ^ 2 *
            ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2 +
            (c₀ / 2) * τ ^ 2 * (‖v x‖ ^ 2 / r x ^ 2) := by
          have h2 : 2 * r x ^ 2 * (M_q ^ 2 * ‖v x‖ ^ 2) = (2 * r x ^ 2 * M_q ^ 2) * ‖v x‖ ^ 2 := by
            ring
          have h3 : (c₀ / 2) * τ ^ 2 * (‖v x‖ ^ 2 / r x ^ 2) =
              ((c₀ / 2) * τ ^ 2 / r x ^ 2) * ‖v x‖ ^ 2 := by ring
          rw [h2, h3]
          gcongr
  -- Finally relate ∫ ‖v‖² ≤ R_max² ∫ ‖v‖² / r²!
  have hS1 := hnn_int (fun x => ksuSymOpR hm hma σ α τ w_re x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hS2 := hnn_int (fun x => ksuSymOpR hm hma σ α τ w_im x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hA1 := hnn_int (fun x => ksuAntiOpR hm hma σ α τ w_re x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have hA2 := hnn_int (fun x => ksuAntiOpR hm hma σ α τ w_im x ^ 2 / r x ^ 3)
    fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3)
  have h4D1 : 0 ≤ 4 * α * τ * ∫ x in boxSetND e3 L',
      (∑ k : Fin 3, ksuDisp a x k * dR3 k w_re x) ^ 2 / r x ^ 3 :=
    mul_nonneg (by positivity) (hnn_int _ fun x =>
      div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3))
  have h4D2 : 0 ≤ 4 * α * τ * ∫ x in boxSetND e3 L',
      (∑ k : Fin 3, ksuDisp a x k * dR3 k w_im x) ^ 2 / r x ^ 3 :=
    mul_nonneg (by positivity) (hnn_int _ fun x =>
      div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma x).le 3))
  have hmid : (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2) ≤
      2 * R_max ^ 2 * (∫ x in boxSetND e3 L',
        ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2) := by
    linarith only [hid_re, hid_im, hlhs_eq, hbulk_ge, hrhs_split, hS1, hS2, hA1, hA2, h4D1, h4D2]
  have hv_le_vr : ∫ x in boxSetND e3 L', ‖v x‖ ^ 2 ≤
      R_max ^ 2 * ∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_box3_R_ksu (hv.continuous.norm.pow 2))
      (integrableOn_box3_R_ksu (continuous_const.mul ((hv.continuous.norm.pow 2).div
        ((contDiff_ksuR hm hma (n := 1)).continuous.pow 2)
        fun x => pow_ne_zero 2 (ksuR_pos hm hma x).ne')))
      (measurableSet_boxSetND e3 L') fun x hx => ?_
    have hrx : 0 < r x := ksuR_pos hm hma x
    have hr2 : r x ^ 2 ≤ R_max ^ 2 :=
      pow_le_pow_left₀ hrx.le (hR_le x (boxSetND_subset_closedBox3 L' hx)) 2
    rw [show R_max ^ 2 * (‖v x‖ ^ 2 / r x ^ 2) = (R_max ^ 2 / r x ^ 2) * ‖v x‖ ^ 2 by ring]
    have h1 : 1 ≤ R_max ^ 2 / r x ^ 2 := (one_le_div (sq_pos_of_pos hrx)).mpr hr2
    nlinarith [sq_nonneg ‖v x‖]
  have hcτ_pos : 0 < c₀ * τ ^ 2 := by positivity
  calc ∫ x in boxSetND e3 L', ‖v x‖ ^ 2
      ≤ R_max ^ 2 * ∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2 := hv_le_vr
    _ = (2 * R_max ^ 2 / (c₀ * τ ^ 2)) *
          ((c₀ / 2) * τ ^ 2 * ∫ x in boxSetND e3 L', ‖v x‖ ^ 2 / r x ^ 2) := by
        field_simp [hcτ_pos.ne']
    _ ≤ (2 * R_max ^ 2 / (c₀ * τ ^ 2)) *
          (2 * R_max ^ 2 * ∫ x in boxSetND e3 L',
            ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = (4 * R_max ^ 4 / (c₀ * τ ^ 2)) *
          ∫ x in boxSetND e3 L',
            ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian u x + q x * u x)‖ ^ 2 := by
        ring

end KSUCarlemanEstimates

/-! ## Section 2: Spherical CGO Amplitudes, Distributional Remainder & Smooth Quasimodes -/

section SphericalCGOAmplitudes

private lemma ksuNegY0_eq {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m) :
    ksuNegY0 hm hma x = a - x 0 :=
  ksuNegY0_eq_of_abs_le hm hma hx.le

private lemma dR3_ksuNegY0 {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m)
    (j : Fin 3) : dR3 j (ksuNegY0 hm hma) x = if j = 0 then -1 else 0 := by
  unfold dR3
  rw [(ksuNegY0_eventuallyEq hm hma hx).fderiv_eq]
  have hp0 : DifferentiableAt ℝ (fun z : R3 => z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  change dR3 j (fun z : R3 => a - z 0) x = _
  rw [dR3_sub (differentiableAt_const a) hp0 j, dR3_const, dR3_coord 0 j x]
  split_ifs <;> ring

private lemma mem_closedBox3_iff {L : ℝ} {x : R3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  unfold closedBox3
  constructor
  · rintro ⟨c, hc, rfl⟩ j
    have h1 := hc j (Set.mem_univ j)
    have h2 : boxCoordEquiv e3 c j = c j := by
      have hi := boxCoordEquiv_inner e3 c j
      rwa [inner_e3_apply] at hi
    rwa [h2]
  · intro hx
    refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
    ext j
    have hi := boxCoordEquiv_inner e3 (fun i => x i) j
    rwa [inner_e3_apply] at hi

private lemma mem_boxSetND_e3_iff {L : ℝ} {x : R3} :
    x ∈ boxSetND e3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  constructor
  · intro hx j
    have hj := hx j
    rwa [inner_e3_apply] at hj
  · intro hx j
    rw [inner_e3_apply]
    exact hx j

private lemma boxSetND_e3_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    boxSetND e3 L₁ ⊆ boxSetND e3 L₂ := fun x hx =>
  mem_boxSetND_e3_iff.mpr fun k =>
    let hk := mem_boxSetND_e3_iff.mp hx k
    ⟨by linarith only [h, hk.1], by linarith only [h, hk.2]⟩

private lemma sq_le_two_mul_sq_add_two_mul_sq {a b c : ℝ} (hc0 : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have hsq := pow_le_pow_left₀ hc0 h 2
  nlinarith only [hsq, sq_nonneg (a - b)]

private lemma mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 :=
  mem_closedBox3_iff.mp hx j

private lemma differentiableAt_ofReal_ksu {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun z => (f z : ℂ)) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

private lemma dR3_neg {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dR3 j (fun z => -f z) x = -dR3 j f x := by
  have h := dR3_const_mul (-1) hf j
  simpa using h

private lemma dR3_div {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (j : Fin 3) :
    dR3 j (fun z => f z / g z) x = (dR3 j f x * g x - f x * dR3 j g x) / g x ^ 2 := by
  have hfun : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
  rw [hfun, dR3_mul hf (hg.fun_inv hg0) j, dR3_inv hg hg0 j]
  field_simp [hg0]
  ring

private lemma dR3_arctan {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dR3 j (fun z => Real.arctan (f z)) x = (1 + f x ^ 2)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_arctan (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.arctan ∘ f) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul]

private lemma dirDeriv_ofReal_ksu {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dirDeriv e3 j (fun z => (f z : ℂ)) x = ((dR3 j f x : ℝ) : ℂ) := by
  unfold dirDeriv dR3
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (e3 j) = _
  rw [h.fderiv]; rfl

private lemma dirDeriv2_ofReal_ksu {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin 3) (x : R3) :
    dirDeriv2 e3 j (fun z => (f z : ℂ)) x = ((dR3_2 j j f x : ℝ) : ℂ) := by
  have hfc : ContDiff ℝ 2 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  rw [← dirDeriv_dirDeriv_ksu j hfc x, ← dR3_dR3 hf j j x]
  have heq : dirDeriv e3 j (fun z => (f z : ℂ)) = fun z => ((dR3 j f z : ℝ) : ℂ) :=
    funext fun z => dirDeriv_ofReal_ksu (hf.differentiable (by norm_num) z) j
  rw [heq]
  exact dirDeriv_ofReal_ksu ((contDiff_dR3_ksu j hf).differentiable one_ne_zero x) j

private lemma dirDeriv_const_ksu (c : ℂ) (j : Fin 3) (x : R3) :
    dirDeriv e3 j (fun _ : R3 => c) x = 0 := by
  unfold dirDeriv; rw [fderiv_const_apply]; simp

private lemma dirDeriv_sub_ksu (j : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv e3 j (fun z => f z - g z) x = dirDeriv e3 j f x - dirDeriv e3 j g x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  change fderiv ℝ (f - g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dirDeriv_const_mul_ksu (c : ℂ) (j : Fin 3) {f : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) :
    dirDeriv e3 j (fun z => c * f z) x = c * dirDeriv e3 j f x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.const_mul c
  rw [h.fderiv]; simp

private lemma dirDeriv_cexp_ksu (j : Fin 3) {f : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) :
    dirDeriv e3 j (fun z => Complex.exp (f z)) x = Complex.exp (f x) * dirDeriv e3 j f x := by
  unfold dirDeriv
  have h := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  change fderiv ℝ (Complex.exp ∘ f) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm]

private lemma dirDeriv_pow_ksu (j : Fin 3) {f : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) :
    dirDeriv e3 j (fun z => f z ^ n) x = (n : ℂ) * f x ^ (n - 1) * dirDeriv e3 j f x := by
  unfold dirDeriv
  have h := ((hasDerivAt_pow n (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  change fderiv ℝ ((fun w : ℂ => w ^ n) ∘ f) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm]

/-- Rotated transverse coordinate `y_p(x) = c x₁ + s x₂` along unit direction `(c, s)`. -/
def ksuYp (c s : ℝ) (x : R3) : ℝ := c * x 1 + s * x 2

/-- Orthogonal transverse coordinate `y_q(x) = -s x₁ + c x₂` along `(-s, c)`. -/
def ksuYq (c s : ℝ) (x : R3) : ℝ := -s * x 1 + c * x 2

/-- Squared cylindrical radius `r_⊥² = y₀² + y_q²`, strictly positive everywhere on `R3`. -/
def ksuRPerpSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℝ :=
  ksuNegY0 hm hma x ^ 2 + ksuYq c s x ^ 2

/-- Cylindrical radius `r_⊥ = √(y₀² + y_q²)`, strictly positive and `C^∞` everywhere on `R3`. -/
def ksuRPerp {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℝ :=
  Real.sqrt (ksuRPerpSq hm hma c s x)

/-- Spherical polar angle `ψ(x) = π / 2 - arctan(y_p / r_⊥)`, globally `C^∞` on `R3`. -/
def ksuPsi {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℝ :=
  Real.pi / 2 - Real.arctan (ksuYp c s x / ksuRPerp hm hma c s x)

/-- Gnomonic coordinate `p(x) = y_q / y₀`, globally `C^∞` on `R3`. -/
def ksuP {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℝ :=
  ksuYq c s x / ksuNegY0 hm hma x

/-- Transport amplitude `w₀(x) = r_⊥(x)^{-1/2}`, strictly positive and `C^∞` everywhere on `R3`. -/
def ksuW0 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℝ :=
  (Real.sqrt (ksuRPerp hm hma c s x))⁻¹

/-- Complex spherical phase `z(x) = ln r(x) - i ψ(x)`, globally `C^∞` on `R3`. -/
def ksuZ {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) : ℂ :=
  (ksuLogR hm hma x : ℂ) - Complex.I * (ksuPsi hm hma c s x : ℂ)

/-- 1D harmonic profile `H₁(p) = √(1 + p²) · exp(-i ξ p)`, globally `C^∞` on `ℝ`. -/
def ksuH1D (ξ : ℝ) (p : ℝ) : ℂ :=
  ((Real.sqrt (1 + p ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (p : ℂ))

/-- Composed harmonic amplitude `h(x) = H₁(p(x))`, satisfying `∇z · ∇h = 0` on `{|x 0| < m}`. -/
def ksuH {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s ξ : ℝ) (x : R3) : ℂ :=
  ksuH1D ξ (ksuP hm hma c s x)

/-- Leading forward spherical CGO ansatz `w₀ · h · exp(τ z) · z^n`. -/
def ksuLead1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s ξ : ℝ) (n : ℕ) (τ : ℝ) (x : R3) : ℂ :=
  ((ksuW0 hm hma c s x : ℝ) : ℂ) * ksuH hm hma c s ξ x *
    (Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) * ksuZ hm hma c s x ^ n)

/-- Leading dual spherical CGO ansatz `w₀ · exp(-τ z)`. -/
def ksuLead2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s τ : ℝ) (x : R3) : ℂ :=
  ((ksuW0 hm hma c s x : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x)

lemma ksuRPerpSq_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) :
    0 < ksuRPerpSq hm hma c s x := by
  unfold ksuRPerpSq
  have h0 := ksuNegY0_pos hm hma x
  positivity

lemma ksuRPerp_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) :
    0 < ksuRPerp hm hma c s x :=
  Real.sqrt_pos.mpr (ksuRPerpSq_pos hm hma c s x)

lemma ksuRPerp_sq {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) :
    ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x :=
  Real.sq_sqrt (ksuRPerpSq_pos hm hma c s x).le

lemma ksuRPerpSq_add_yp_sq {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (x : R3) :
    ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 = ksuRSq hm hma x := by
  unfold ksuRPerpSq ksuYp ksuYq ksuRSq
  calc ksuNegY0 hm hma x ^ 2 + (-s * x 1 + c * x 2) ^ 2 + (c * x 1 + s * x 2) ^ 2
      = ksuNegY0 hm hma x ^ 2 + (c ^ 2 + s ^ 2) * (x 1 ^ 2 + x 2 ^ 2) := by ring
    _ = ksuNegY0 hm hma x ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hcs]; ring

lemma ksuW0_pos {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) (x : R3) :
    0 < ksuW0 hm hma c s x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (ksuRPerp_pos hm hma c s x))

lemma contDiff_ksuYp (c s : ℝ) {n : ℕ∞} : ContDiff ℝ n (ksuYp c s) :=
  (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

lemma contDiff_ksuYq (c s : ℝ) {n : ℕ∞} : ContDiff ℝ n (ksuYq c s) :=
  (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

lemma contDiff_ksuRPerpSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuRPerpSq hm hma c s) :=
  ((contDiff_ksuNegY0 hm hma).pow 2).add ((contDiff_ksuYq c s).pow 2)

lemma contDiff_ksuRPerp {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuRPerp hm hma c s) := by
  rw [contDiff_iff_contDiffAt]; intro x
  exact ContDiffAt.sqrt (contDiff_ksuRPerpSq hm hma c s).contDiffAt
    (ksuRPerpSq_pos hm hma c s x).ne'

lemma contDiff_ksuPsi {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuPsi hm hma c s) := by
  unfold ksuPsi
  exact contDiff_const.sub (Real.contDiff_arctan.comp
    ((contDiff_ksuYp c s).div (contDiff_ksuRPerp hm hma c s)
      fun x => (ksuRPerp_pos hm hma c s x).ne'))

lemma contDiff_ksuP {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuP hm hma c s) :=
  (contDiff_ksuYq c s).div (contDiff_ksuNegY0 hm hma) fun x => (ksuNegY0_pos hm hma x).ne'

lemma contDiff_ksuW0 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuW0 hm hma c s) := by
  unfold ksuW0
  refine ContDiff.inv ?_ fun x => (Real.sqrt_pos.mpr (ksuRPerp_pos hm hma c s x)).ne'
  rw [contDiff_iff_contDiffAt]; intro x
  exact ContDiffAt.sqrt (contDiff_ksuRPerp hm hma c s).contDiffAt (ksuRPerp_pos hm hma c s x).ne'

lemma contDiff_ksuZ {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuZ hm hma c s) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_ksuLogR hm hma)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_ksuPsi hm hma c s)))

lemma contDiff_ksuH1D (ξ : ℝ) {n : ℕ∞} : ContDiff ℝ n (ksuH1D ξ) := by
  unfold ksuH1D
  refine (Complex.ofRealCLM.contDiff.comp ?_).mul ?_
  · rw [contDiff_iff_contDiffAt]; intro p
    exact ContDiffAt.sqrt (contDiff_const.add (contDiff_id.pow 2)).contDiffAt (by positivity)
  · exact Complex.contDiff_exp.comp
      ((contDiff_const.mul contDiff_const).mul Complex.ofRealCLM.contDiff)

lemma contDiff_ksuH {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s ξ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuH hm hma c s ξ) :=
  (contDiff_ksuH1D ξ).comp (contDiff_ksuP hm hma c s)

lemma contDiff_ksuLead1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s ξ : ℝ) (k : ℕ) (τ : ℝ)
    {n : ℕ∞} : ContDiff ℝ n (ksuLead1 hm hma c s ξ k τ) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)).mul
    (contDiff_ksuH hm hma c s ξ)).mul
    ((Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_ksuZ hm hma c s))).mul
      ((contDiff_ksuZ hm hma c s).pow k))

lemma contDiff_ksuLead2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s τ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ksuLead2 hm hma c s τ) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_ksuZ hm hma c s)))

private lemma dR3_ksuYp (c s : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (ksuYp c s) x = (if j = 1 then c else 0) + (if j = 2 then s else 0) := by
  unfold ksuYp
  have h1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  rw [dR3_add (h1.const_mul c) (h2.const_mul s) j,
    dR3_const_mul c h1 j, dR3_const_mul s h2 j, dR3_coord 1 j x, dR3_coord 2 j x]
  split_ifs <;> ring

private lemma dR3_ksuYq (c s : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (ksuYq c s) x = (if j = 1 then -s else 0) + (if j = 2 then c else 0) := by
  unfold ksuYq
  have h1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  rw [dR3_add (h1.const_mul (-s)) (h2.const_mul c) j,
    dR3_const_mul (-s) h1 j, dR3_const_mul c h2 j, dR3_coord 1 j x, dR3_coord 2 j x]
  split_ifs <;> ring

private lemma dR3_ksuRPerpSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuRPerpSq hm hma c s) x =
      2 * ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
      2 * ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0)) := by
  unfold ksuRPerpSq
  have hy0 : DifferentiableAt ℝ (ksuNegY0 hm hma) x :=
    (contDiff_ksuNegY0 hm hma (n := 1)).differentiable one_ne_zero x
  have hyq : DifferentiableAt ℝ (ksuYq c s) x :=
    (contDiff_ksuYq c s (n := 1)).differentiable one_ne_zero x
  rw [dR3_add (hy0.fun_pow 2) (hyq.fun_pow 2) j, dR3_pow hy0 2 j, dR3_pow hyq 2 j,
    dR3_ksuNegY0 hm hma hx j, dR3_ksuYq c s j x]
  simp only [Nat.cast_ofNat]
  ring

private lemma dR3_ksuRPerp {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuRPerp hm hma c s) x =
      (ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
        ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0))) /
      ksuRPerp hm hma c s x := by
  unfold ksuRPerp
  have hd : DifferentiableAt ℝ (ksuRPerpSq hm hma c s) x :=
    (contDiff_ksuRPerpSq hm hma c s (n := 1)).differentiable one_ne_zero x
  rw [dR3_sqrt hd (ksuRPerpSq_pos hm hma c s x).ne' j, dR3_ksuRPerpSq hm hma c s hx j]
  have hrp : Real.sqrt (ksuRPerpSq hm hma c s x) ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  field_simp [hrp]

private lemma dR3_ksuPsi {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {x : R3} (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuPsi hm hma c s) x =
      (ksuYp c s x * (ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
          ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0))) -
        ksuRPerpSq hm hma c s x * ((if j = 1 then c else 0) + (if j = 2 then s else 0))) /
      (ksuRPerp hm hma c s x * ksuRSq hm hma x) := by
  unfold ksuPsi
  have hyp : DifferentiableAt ℝ (ksuYp c s) x :=
    (contDiff_ksuYp c s (n := 1)).differentiable one_ne_zero x
  have hrp : DifferentiableAt ℝ (ksuRPerp hm hma c s) x :=
    (contDiff_ksuRPerp hm hma c s (n := 1)).differentiable one_ne_zero x
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hq : DifferentiableAt ℝ (fun z => ksuYp c s z / ksuRPerp hm hma c s z) x :=
    ((contDiff_ksuYp c s (n := 1)).div (contDiff_ksuRPerp hm hma c s (n := 1))
      fun z => (ksuRPerp_pos hm hma c s z).ne').differentiable one_ne_zero x
  have hat : DifferentiableAt ℝ (fun z => Real.arctan (ksuYp c s z / ksuRPerp hm hma c s z)) x :=
    ((Real.hasDerivAt_arctan _).comp_hasFDerivAt x hq.hasFDerivAt).differentiableAt
  rw [dR3_sub (differentiableAt_const _) hat j,
    dR3_const, dR3_arctan hq j, dR3_div hyp hrp hrp0 j,
    dR3_ksuYp c s j x, dR3_ksuRPerp hm hma c s hx j]
  have hrp_sq : ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x := ksuRPerp_sq hm hma c s x
  have hsum : ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 = ksuRSq hm hma x :=
    ksuRPerpSq_add_yp_sq hm hma hcs x
  have hrps0 : ksuRPerpSq hm hma c s x ≠ 0 := (ksuRPerpSq_pos hm hma c s x).ne'
  have h1p : 1 + (ksuYp c s x / ksuRPerp hm hma c s x) ^ 2 =
      ksuRSq hm hma x / ksuRPerpSq hm hma c s x := by
    rw [div_pow, hrp_sq]
    field_simp [hrps0]
    linarith [hsum]
  rw [h1p, hrp_sq]
  field_simp [hrp0, hrps0, hr20]
  rw [← hrp_sq]
  ring

private lemma dR3_ksuP {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuP hm hma c s) x =
      (((if j = 1 then -s else 0) + (if j = 2 then c else 0)) * ksuNegY0 hm hma x -
        ksuYq c s x * (if j = 0 then -1 else 0)) / ksuNegY0 hm hma x ^ 2 := by
  unfold ksuP
  have hyq : DifferentiableAt ℝ (ksuYq c s) x :=
    (contDiff_ksuYq c s (n := 1)).differentiable one_ne_zero x
  have hy0 : DifferentiableAt ℝ (ksuNegY0 hm hma) x :=
    (contDiff_ksuNegY0 hm hma (n := 1)).differentiable one_ne_zero x
  rw [dR3_div hyq hy0 (ksuNegY0_pos hm hma x).ne' j, dR3_ksuYq c s j x, dR3_ksuNegY0 hm hma hx j]

private lemma dR3_ksuW0 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuW0 hm hma c s) x =
      -(ksuW0 hm hma c s x / (2 * ksuRPerpSq hm hma c s x)) *
      (ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
        ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0))) := by
  unfold ksuW0
  have hrp : DifferentiableAt ℝ (ksuRPerp hm hma c s) x :=
    (contDiff_ksuRPerp hm hma c s (n := 1)).differentiable one_ne_zero x
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hsq : DifferentiableAt ℝ (fun z => Real.sqrt (ksuRPerp hm hma c s z)) x :=
    (Real.hasDerivAt_sqrt hrp0).differentiableAt.comp x hrp
  have hsq0 : Real.sqrt (ksuRPerp hm hma c s x) ≠ 0 :=
    (Real.sqrt_pos.mpr (ksuRPerp_pos hm hma c s x)).ne'
  rw [dR3_inv hsq hsq0 j, dR3_sqrt hrp hrp0 j, dR3_ksuRPerp hm hma c s hx j]
  have hsq2 : Real.sqrt (ksuRPerp hm hma c s x) ^ 2 = ksuRPerp hm hma c s x :=
    Real.sq_sqrt (ksuRPerp_pos hm hma c s x).le
  have hrp2 : ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x := ksuRPerp_sq hm hma c s x
  have hrps0 : ksuRPerpSq hm hma c s x ≠ 0 := (ksuRPerpSq_pos hm hma c s x).ne'
  rw [hsq2]
  field_simp [hrp0, hsq0, hrps0]
  rw [← hrp2]
  ring

private lemma dR3_ksuLogR_explicit {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuLogR hm hma) x =
      (if j = 0 then -ksuNegY0 hm hma x else x j) / ksuRSq hm hma x := by
  rw [dR3_ksuLogR hm hma hx j, ksuDisp_apply, ksuNegY0_eq hm hma hx]
  by_cases hj : j = 0
  · subst hj; simp [ksuR_sq]
  · simp [hj, ksuR_sq]

private lemma ksu_eikonal_real_sq {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2 = (ksuRSq hm hma x)⁻¹) ∧
    (∑ j : Fin 3, dR3 j (ksuPsi hm hma c s) x ^ 2 = (ksuRSq hm hma x)⁻¹) := by
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hrp2 : ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x := ksuRPerp_sq hm hma c s x
  have hsum : ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 = ksuRSq hm hma x :=
    ksuRPerpSq_add_yp_sq hm hma hcs x
  constructor
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuLogR_explicit hm hma hx, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    field_simp [hr20]
    unfold ksuRSq; ring
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuPsi hm hma hcs hx, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    field_simp [hrp0, hr20]
    rw [hrp2]
    rw [← hsum]
    have hcs2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
    unfold ksuRPerpSq; ring_nf; rw [hcs2]; ring

private lemma ksu_eikonal_real_ortho {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    ∑ j : Fin 3, dR3 j (ksuLogR hm hma) x * dR3 j (ksuPsi hm hma c s) x = 0 := by
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  rw [Fin.sum_univ_three]
  simp only [dR3_ksuLogR_explicit hm hma hx, dR3_ksuPsi hm hma hcs hx, ↓reduceIte, Fin.isValue,
    Fin.reduceEq]
  field_simp [hrp0, hr20]
  unfold ksuRPerpSq ksuYp ksuYq
  ring

private lemma ksu_p_ortho_t_psi {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x * dR3 j (ksuP hm hma c s) x = 0) ∧
    (∑ j : Fin 3, dR3 j (ksuPsi hm hma c s) x * dR3 j (ksuP hm hma c s) x = 0) := by
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hy0 : ksuNegY0 hm hma x ≠ 0 := (ksuNegY0_pos hm hma x).ne'
  constructor
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuLogR_explicit hm hma hx, dR3_ksuP hm hma c s hx, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    field_simp [hr20, hy0]
    unfold ksuYq; ring
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuPsi hm hma hcs hx, dR3_ksuP hm hma c s hx, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    field_simp [hrp0, hr20, hy0]
    have hcs2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
    ring_nf; rw [hcs2]; ring

private lemma ksu_laplacian_logR {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3}
    (hx : |x 0| < m) :
    ∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x = (ksuRSq hm hma x)⁻¹ := by
  have hopen : IsOpen {z : R3 | |z 0| < m} :=
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
      continuous_const
  have hmem : {z : R3 | |z 0| < m} ∈ 𝓝 x := hopen.mem_nhds hx
  have hd_eq : ∀ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x =
      dR3 j (fun z => (if j = 0 then -ksuNegY0 hm hma z else z j) / ksuRSq hm hma z) x := by
    intro j
    rw [← dR3_dR3 (contDiff_ksuLogR hm hma) j j x]
    have hev : dR3 j (ksuLogR hm hma) =ᶠ[𝓝 x]
        fun z => (if j = 0 then -ksuNegY0 hm hma z else z j) / ksuRSq hm hma z :=
      Filter.eventually_of_mem hmem fun z hz => dR3_ksuLogR_explicit hm hma hz j
    change fderiv ℝ (dR3 j (ksuLogR hm hma)) x (e3 j) = _
    rw [hev.fderiv_eq]; rfl
  have hy0 : DifferentiableAt ℝ (ksuNegY0 hm hma) x :=
    (contDiff_ksuNegY0 hm hma (n := 1)).differentiable one_ne_zero x
  have hr2 : DifferentiableAt ℝ (ksuRSq hm hma) x :=
    (contDiff_ksuRSq hm hma (n := 1)).differentiable one_ne_zero x
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have h0 : dR3_2 0 0 (ksuLogR hm hma) x =
      (ksuRSq hm hma x - 2 * ksuNegY0 hm hma x ^ 2) / ksuRSq hm hma x ^ 2 := by
    rw [hd_eq 0]; simp only [↓reduceIte]
    rw [dR3_div hy0.fun_neg hr2 hr20 0, dR3_neg hy0 0, dR3_ksuNegY0 hm hma hx 0,
      dR3_ksuRSq hm hma hx 0, ksuDisp_apply, ksuNegY0_eq hm hma hx]
    simp only [↓reduceIte]; field_simp [hr20]; ring
  have h1 : dR3_2 1 1 (ksuLogR hm hma) x =
      (ksuRSq hm hma x - 2 * x 1 ^ 2) / ksuRSq hm hma x ^ 2 := by
    rw [hd_eq 1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hx1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
    rw [dR3_div hx1 hr2 hr20 1, dR3_coord 1 1 x, dR3_ksuRSq hm hma hx 1, ksuDisp_apply]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; field_simp [hr20]
  have h2 : dR3_2 2 2 (ksuLogR hm hma) x =
      (ksuRSq hm hma x - 2 * x 2 ^ 2) / ksuRSq hm hma x ^ 2 := by
    rw [hd_eq 2]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hx2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
    rw [dR3_div hx2 hr2 hr20 2, dR3_coord 2 2 x, dR3_ksuRSq hm hma hx 2, ksuDisp_apply]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; field_simp [hr20]
  rw [Fin.sum_univ_three, h0, h1, h2]
  field_simp [hr20]
  unfold ksuRSq; ring

private lemma ksu_laplacian_psi {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    ∑ j : Fin 3, dR3_2 j j (ksuPsi hm hma c s) x =
      ksuYp c s x / (ksuRPerp hm hma c s x * ksuRSq hm hma x) := by
  have hopen : IsOpen {z : R3 | |z 0| < m} :=
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
      continuous_const
  have hmem : {z : R3 | |z 0| < m} ∈ 𝓝 x := hopen.mem_nhds hx
  have hy0 : DifferentiableAt ℝ (ksuNegY0 hm hma) x :=
    (contDiff_ksuNegY0 hm hma (n := 1)).differentiable one_ne_zero x
  have hyp : DifferentiableAt ℝ (ksuYp c s) x :=
    (contDiff_ksuYp c s (n := 1)).differentiable one_ne_zero x
  have hyq : DifferentiableAt ℝ (ksuYq c s) x :=
    (contDiff_ksuYq c s (n := 1)).differentiable one_ne_zero x
  have hrps : DifferentiableAt ℝ (ksuRPerpSq hm hma c s) x :=
    (contDiff_ksuRPerpSq hm hma c s (n := 1)).differentiable one_ne_zero x
  have hrp : DifferentiableAt ℝ (ksuRPerp hm hma c s) x :=
    (contDiff_ksuRPerp hm hma c s (n := 1)).differentiable one_ne_zero x
  have hr2 : DifferentiableAt ℝ (ksuRSq hm hma) x :=
    (contDiff_ksuRSq hm hma (n := 1)).differentiable one_ne_zero x
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hden : DifferentiableAt ℝ (fun z => ksuRPerp hm hma c s z * ksuRSq hm hma z) x :=
    hrp.fun_mul hr2
  have hden0 : ksuRPerp hm hma c s x * ksuRSq hm hma x ≠ 0 := mul_ne_zero hrp0 hr20
  have hdd : ∀ j : Fin 3, dR3 j (fun z => ksuRPerp hm hma c s z * ksuRSq hm hma z) x =
      dR3 j (ksuRPerp hm hma c s) x * ksuRSq hm hma x +
      ksuRPerp hm hma c s x * dR3 j (ksuRSq hm hma) x :=
    fun j => dR3_mul hrp hr2 j
  have hd0 : dR3_2 0 0 (ksuPsi hm hma c s) x =
      dR3 0 (fun z => -(ksuYp c s z * ksuNegY0 hm hma z) /
        (ksuRPerp hm hma c s z * ksuRSq hm hma z)) x := by
    rw [← dR3_dR3 (contDiff_ksuPsi hm hma c s) 0 0 x]
    have hev : dR3 0 (ksuPsi hm hma c s) =ᶠ[𝓝 x]
        fun z => -(ksuYp c s z * ksuNegY0 hm hma z) /
          (ksuRPerp hm hma c s z * ksuRSq hm hma z) :=
      Filter.eventually_of_mem hmem fun z hz => by
        rw [dR3_ksuPsi hm hma hcs hz 0]; simp
    change fderiv ℝ (dR3 0 (ksuPsi hm hma c s)) x (e3 0) = _
    rw [hev.fderiv_eq]; rfl
  have hd1 : dR3_2 1 1 (ksuPsi hm hma c s) x =
      dR3 1 (fun z => (-s * (ksuYp c s z * ksuYq c s z) - c * ksuRPerpSq hm hma c s z) /
        (ksuRPerp hm hma c s z * ksuRSq hm hma z)) x := by
    rw [← dR3_dR3 (contDiff_ksuPsi hm hma c s) 1 1 x]
    have hev : dR3 1 (ksuPsi hm hma c s) =ᶠ[𝓝 x]
        fun z => (-s * (ksuYp c s z * ksuYq c s z) - c * ksuRPerpSq hm hma c s z) /
          (ksuRPerp hm hma c s z * ksuRSq hm hma z) :=
      Filter.eventually_of_mem hmem fun z hz => by
        rw [dR3_ksuPsi hm hma hcs hz 1]; simp; ring
    change fderiv ℝ (dR3 1 (ksuPsi hm hma c s)) x (e3 1) = _
    rw [hev.fderiv_eq]; rfl
  have hd2 : dR3_2 2 2 (ksuPsi hm hma c s) x =
      dR3 2 (fun z => (c * (ksuYp c s z * ksuYq c s z) - s * ksuRPerpSq hm hma c s z) /
        (ksuRPerp hm hma c s z * ksuRSq hm hma z)) x := by
    rw [← dR3_dR3 (contDiff_ksuPsi hm hma c s) 2 2 x]
    have hev : dR3 2 (ksuPsi hm hma c s) =ᶠ[𝓝 x]
        fun z => (c * (ksuYp c s z * ksuYq c s z) - s * ksuRPerpSq hm hma c s z) /
          (ksuRPerp hm hma c s z * ksuRSq hm hma z) :=
      Filter.eventually_of_mem hmem fun z hz => by
        rw [dR3_ksuPsi hm hma hcs hz 2]; simp; ring
    change fderiv ℝ (dR3 2 (ksuPsi hm hma c s)) x (e3 2) = _
    rw [hev.fderiv_eq]; rfl
  rw [Fin.sum_univ_three, hd0, hd1, hd2,
    dR3_div (hyp.fun_mul hy0).fun_neg hden hden0 0,
    dR3_div (((hyp.fun_mul hyq).const_mul (-s)).fun_sub (hrps.const_mul c)) hden hden0 1,
    dR3_div (((hyp.fun_mul hyq).const_mul c).fun_sub (hrps.const_mul s)) hden hden0 2,
    dR3_neg (hyp.fun_mul hy0) 0, dR3_mul hyp hy0 0,
    dR3_sub ((hyp.fun_mul hyq).const_mul (-s)) (hrps.const_mul c) 1,
    dR3_const_mul (-s) (hyp.fun_mul hyq) 1, dR3_mul hyp hyq 1, dR3_const_mul c hrps 1,
    dR3_sub ((hyp.fun_mul hyq).const_mul c) (hrps.const_mul s) 2,
    dR3_const_mul c (hyp.fun_mul hyq) 2, dR3_mul hyp hyq 2, dR3_const_mul s hrps 2,
    hdd 0, hdd 1, hdd 2,
    dR3_ksuYp c s 0 x, dR3_ksuYp c s 1 x, dR3_ksuYp c s 2 x,
    dR3_ksuYq c s 1 x, dR3_ksuYq c s 2 x,
    dR3_ksuNegY0 hm hma hx 0,
    dR3_ksuRPerpSq hm hma c s hx 1, dR3_ksuRPerpSq hm hma c s hx 2,
    dR3_ksuRPerp hm hma c s hx 0, dR3_ksuRPerp hm hma c s hx 1, dR3_ksuRPerp hm hma c s hx 2,
    dR3_ksuRSq hm hma hx 0, dR3_ksuRSq hm hma hx 1, dR3_ksuRSq hm hma hx 2]
  simp only [ksuDisp_apply, ksuNegY0_eq hm hma hx, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have hrp2 : ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x := ksuRPerp_sq hm hma c s x
  have hsum : ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 = ksuRSq hm hma x :=
    ksuRPerpSq_add_yp_sq hm hma hcs x
  have hx1 : x 1 = c * ksuYp c s x - s * ksuYq c s x := by
    unfold ksuYp ksuYq
    calc x 1 = (c ^ 2 + s ^ 2) * x 1 := by rw [hcs]; ring
      _ = _ := by ring
  have hx2 : x 2 = s * ksuYp c s x + c * ksuYq c s x := by
    unfold ksuYp ksuYq
    calc x 2 = (c ^ 2 + s ^ 2) * x 2 := by rw [hcs]; ring
      _ = _ := by ring
  have hrps_eq : ksuRPerpSq hm hma c s x = ksuNegY0 hm hma x ^ 2 + ksuYq c s x ^ 2 := rfl
  have hr2_eq : ksuRSq hm hma x = ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 := hsum.symm
  field_simp [hrp0, hr20]
  rw [hrp2, hx1, hx2, hr2_eq, hrps_eq, ksuNegY0_eq hm hma hx]
  have hcs2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
  ring_nf
  rw [hcs2]
  ring

private lemma ksu_transport_w0 {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    (2 * (∑ j : Fin 3, dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuLogR hm hma) x) +
      ksuW0 hm hma c s x * (∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x) = 0) ∧
    (2 * (∑ j : Fin 3, dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuPsi hm hma c s) x) +
      ksuW0 hm hma c s x * (∑ j : Fin 3, dR3_2 j j (ksuPsi hm hma c s) x) = 0) := by
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hrps0 : ksuRPerpSq hm hma c s x ≠ 0 := (ksuRPerpSq_pos hm hma c s x).ne'
  rw [ksu_laplacian_logR hm hma hx, ksu_laplacian_psi hm hma hcs hx]
  constructor
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuW0 hm hma c s hx, dR3_ksuLogR_explicit hm hma hx, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    field_simp [hr20, hrps0]
    unfold ksuRPerpSq ksuYq; ring
  · rw [Fin.sum_univ_three]
    simp only [dR3_ksuW0 hm hma c s hx, dR3_ksuPsi hm hma hcs hx, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    field_simp [hrp0, hr20, hrps0]
    have hcs2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
    unfold ksuRPerpSq; ring_nf; rw [hcs2]; ring

/-- Complex lift of the eikonal & transport identities for `z = ln r - i ψ` on `{|x 0| < m}`:
`∇z · ∇z = 0` and `2 ∇w₀ · ∇z + w₀ Δz = 0`. -/
lemma ksu_complex_eikonal_and_transport {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {x : R3} (hx : |x 0| < m) :
    (∑ j : Fin 3, dirDeriv e3 j (ksuZ hm hma c s) x ^ 2 = 0) ∧
    (2 * (∑ j : Fin 3, ((dR3 j (ksuW0 hm hma c s) x : ℝ) : ℂ) *
        dirDeriv e3 j (ksuZ hm hma c s) x) +
      ((ksuW0 hm hma c s x : ℝ) : ℂ) * laplacian (ksuZ hm hma c s) x = 0) := by
  have ht_cd : ContDiff ℝ 2 (ksuLogR hm hma) := contDiff_ksuLogR hm hma
  have hψ_cd : ContDiff ℝ 2 (ksuPsi hm hma c s) := contDiff_ksuPsi hm hma c s
  have hdz : ∀ j : Fin 3, dirDeriv e3 j (ksuZ hm hma c s) x =
      ((dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) - Complex.I * ((dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) :=
    fun j => by
      unfold ksuZ
      have ht_d := differentiableAt_ofReal_ksu (ht_cd.differentiable (by norm_num) x)
      have hψ_d := differentiableAt_ofReal_ksu (hψ_cd.differentiable (by norm_num) x)
      rw [dirDeriv_sub_ksu j ht_d (hψ_d.const_mul Complex.I),
        dirDeriv_const_mul_ksu Complex.I j hψ_d,
        dirDeriv_ofReal_ksu (ht_cd.differentiable (by norm_num) x) j,
        dirDeriv_ofReal_ksu (hψ_cd.differentiable (by norm_num) x) j]
  have hlapz : laplacian (ksuZ hm hma c s) x =
      ((∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x : ℝ) : ℂ) -
      Complex.I * ((∑ j : Fin 3, dR3_2 j j (ksuPsi hm hma c s) x : ℝ) : ℂ) := by
    rw [laplacian_eq_sum_dirDeriv2 e3]
    have hterm : ∀ j : Fin 3, dirDeriv2 e3 j (ksuZ hm hma c s) x =
        ((dR3_2 j j (ksuLogR hm hma) x : ℝ) : ℂ) -
        Complex.I * ((dR3_2 j j (ksuPsi hm hma c s) x : ℝ) : ℂ) := fun j => by
      rw [← dirDeriv_dirDeriv_ksu j (contDiff_ksuZ hm hma c s) x]
      have hfun : dirDeriv e3 j (ksuZ hm hma c s) = fun y =>
          ((dR3 j (ksuLogR hm hma) y : ℝ) : ℂ) -
            Complex.I * ((dR3 j (ksuPsi hm hma c s) y : ℝ) : ℂ) := funext fun y => by
        unfold ksuZ
        have ht_d := differentiableAt_ofReal_ksu (ht_cd.differentiable (by norm_num) y)
        have hψ_d := differentiableAt_ofReal_ksu (hψ_cd.differentiable (by norm_num) y)
        rw [dirDeriv_sub_ksu j ht_d (hψ_d.const_mul Complex.I),
          dirDeriv_const_mul_ksu Complex.I j hψ_d,
          dirDeriv_ofReal_ksu (ht_cd.differentiable (by norm_num) y) j,
          dirDeriv_ofReal_ksu (hψ_cd.differentiable (by norm_num) y) j]
      rw [hfun]
      have h1 := differentiableAt_ofReal_ksu
        ((contDiff_dR3_ksu j ht_cd).differentiable one_ne_zero x)
      have h2 := differentiableAt_ofReal_ksu
        ((contDiff_dR3_ksu j hψ_cd).differentiable one_ne_zero x)
      rw [dirDeriv_sub_ksu j h1 (h2.const_mul Complex.I),
        dirDeriv_const_mul_ksu Complex.I j h2,
        dirDeriv_ofReal_ksu ((contDiff_dR3_ksu j ht_cd).differentiable one_ne_zero x) j,
        dirDeriv_ofReal_ksu ((contDiff_dR3_ksu j hψ_cd).differentiable one_ne_zero x) j,
        dR3_dR3 ht_cd j j x, dR3_dR3 hψ_cd j j x]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast; rfl
  obtain ⟨hsq1, hsq2⟩ := ksu_eikonal_real_sq hm hma hcs hx
  have horth := ksu_eikonal_real_ortho hm hma hcs hx
  obtain ⟨htr1, htr2⟩ := ksu_transport_w0 hm hma hcs hx
  constructor
  · simp_rw [hdz]
    have hexp : ∀ j : Fin 3,
        (((dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) -
          Complex.I * ((dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ)) ^ 2 =
        (((dR3 j (ksuLogR hm hma) x ^ 2 - dR3 j (ksuPsi hm hma c s) x ^ 2 : ℝ) : ℂ)) -
        2 * Complex.I * ((dR3 j (ksuLogR hm hma) x * dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) := by
      intro j; push_cast; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hre : ∑ j : Fin 3,
        ((dR3 j (ksuLogR hm hma) x ^ 2 - dR3 j (ksuPsi hm hma c s) x ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, hsq1, hsq2, sub_self, Complex.ofReal_zero]
    have him : ∑ j : Fin 3,
        ((dR3 j (ksuLogR hm hma) x * dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, horth, Complex.ofReal_zero]
    rw [hre, him]; ring
  · simp_rw [hdz]
    rw [hlapz]
    have hexp : ∀ j : Fin 3,
        ((dR3 j (ksuW0 hm hma c s) x : ℝ) : ℂ) *
          (((dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) -
            Complex.I * ((dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ)) =
        ((dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) -
        Complex.I * ((dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) := by
      intro j; push_cast; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (2 : ℂ) * ∑ j : Fin 3,
        ((dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) +
        ((ksuW0 hm hma c s x : ℝ) : ℂ) * ((∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x : ℝ) : ℂ) =
        0 := by
      rw [← Complex.ofReal_sum]
      exact_mod_cast htr1
    have h2 : (2 : ℂ) * ∑ j : Fin 3,
        ((dR3 j (ksuW0 hm hma c s) x * dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) +
        ((ksuW0 hm hma c s x : ℝ) : ℂ) * ((∑ j : Fin 3, dR3_2 j j (ksuPsi hm hma c s) x : ℝ) : ℂ) =
        0 := by
      rw [← Complex.ofReal_sum]
      exact_mod_cast htr2
    linear_combination h1 - Complex.I * h2

/-- Unified holomorphic spherical-CGO Laplacian cancellation on `{|x 0| < m}`:
for ANY complex frequency `s_τ`, polynomial degree `n`, and `C²` amplitude `h` with
`∇z · ∇h = 0` at `x`:
`Δ(w₀ · h · e^{s_τ z} z^n)(x) = e^{s_τ z(x)} z(x)^n · Δ(w₀ · h)(x)`. -/
theorem laplacian_ksuLead_general_eq {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (s_τ : ℂ) (n : ℕ) {h : R3 → ℂ} (hh : ContDiff ℝ 2 h)
    {x : R3} (hx : |x 0| < m)
    (hh_ortho : ∑ j : Fin 3, dirDeriv e3 j h x * dirDeriv e3 j (ksuZ hm hma c s) x = 0) :
    laplacian (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) * h y *
        (Complex.exp (s_τ * ksuZ hm hma c s y) * ksuZ hm hma c s y ^ n)) x =
      Complex.exp (s_τ * ksuZ hm hma c s x) * ksuZ hm hma c s x ^ n *
        laplacian (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) * h y) x := by
  set z := ksuZ hm hma c s
  set w0 := ksuW0 hm hma c s
  set A : R3 → ℂ := fun y => ((w0 y : ℝ) : ℂ) * h y
  set E : R3 → ℂ := fun y => Complex.exp (s_τ * z y) * z y ^ n
  have hz_cd : ContDiff ℝ 2 z := contDiff_ksuZ hm hma c s
  have hw0_cd : ContDiff ℝ 2 w0 := contDiff_ksuW0 hm hma c s
  have hA_cd : ContDiff ℝ 2 A := (Complex.ofRealCLM.contDiff.comp hw0_cd).mul hh
  have hE_cd : ContDiff ℝ 2 E :=
    (Complex.contDiff_exp.comp (contDiff_const.mul hz_cd)).mul (hz_cd.pow n)
  -- Express `dirDeriv E` and `dirDeriv2 E` via holomorphic derivatives `g1(z), g2(z)`!
  let g1 : ℂ → ℂ := fun ζ =>
    s_τ * Complex.exp (s_τ * ζ) * ζ ^ n + Complex.exp (s_τ * ζ) * ((n : ℂ) * ζ ^ (n - 1))
  let g2 : ℂ → ℂ := fun ζ =>
    s_τ ^ 2 * Complex.exp (s_τ * ζ) * ζ ^ n +
    2 * s_τ * Complex.exp (s_τ * ζ) * ((n : ℂ) * ζ ^ (n - 1)) +
    Complex.exp (s_τ * ζ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * ζ ^ (n - 1 - 1))
  have hdE : ∀ (j : Fin 3) (y : R3), dirDeriv e3 j E y = g1 (z y) * dirDeriv e3 j z y :=
    fun j y => by
      have hz_d := hz_cd.differentiable (by norm_num) y
      have he_d : DifferentiableAt ℝ (fun w => Complex.exp (s_τ * z w)) y :=
        ((Complex.hasDerivAt_exp (s_τ * z y)).hasFDerivAt.restrictScalars ℝ |>.comp y
          (hz_d.const_mul s_τ).hasFDerivAt).differentiableAt
      have hp_d : DifferentiableAt ℝ (fun w => z w ^ n) y := hz_d.fun_pow n
      dsimp only [E, g1]
      rw [dirDeriv_mul_ksu j he_d hp_d, dirDeriv_cexp_ksu j (hz_d.const_mul s_τ),
        dirDeriv_const_mul_ksu s_τ j hz_d, dirDeriv_pow_ksu j hz_d n]
      ring
  have hd_g1 : ∀ (j : Fin 3) (y : R3),
      dirDeriv e3 j (fun w => g1 (z w)) y = g2 (z y) * dirDeriv e3 j z y := fun j y => by
    have hz_d := hz_cd.differentiable (by norm_num) y
    have he_d : DifferentiableAt ℝ (fun w => Complex.exp (s_τ * z w)) y :=
      ((Complex.hasDerivAt_exp (s_τ * z y)).hasFDerivAt.restrictScalars ℝ |>.comp y
        (hz_d.const_mul s_τ).hasFDerivAt).differentiableAt
    have hp_d : DifferentiableAt ℝ (fun w => z w ^ n) y := hz_d.fun_pow n
    have hp1_d : DifferentiableAt ℝ (fun w => z w ^ (n - 1)) y := hz_d.fun_pow (n - 1)
    dsimp only [g1, g2]
    rw [dirDeriv_add_ksu j ((he_d.const_mul s_τ).fun_mul hp_d)
        (he_d.fun_mul (hp1_d.const_mul (n : ℂ))),
      dirDeriv_mul_ksu j (he_d.const_mul s_τ) hp_d,
      dirDeriv_const_mul_ksu s_τ j he_d,
      dirDeriv_mul_ksu j he_d (hp1_d.const_mul (n : ℂ)),
      dirDeriv_const_mul_ksu (n : ℂ) j hp1_d,
      dirDeriv_cexp_ksu j (hz_d.const_mul s_τ),
      dirDeriv_const_mul_ksu s_τ j hz_d,
      dirDeriv_pow_ksu j hz_d n,
      dirDeriv_pow_ksu j hz_d (n - 1)]
    ring
  have hd2E : ∀ j : Fin 3, dirDeriv2 e3 j E x =
      g2 (z x) * dirDeriv e3 j z x ^ 2 + g1 (z x) * dirDeriv2 e3 j z x := fun j => by
    rw [← dirDeriv_dirDeriv_ksu j hE_cd x]
    have hfun : dirDeriv e3 j E = fun y => g1 (z y) * dirDeriv e3 j z y := funext (hdE j)
    rw [hfun]
    have hg1_cd : ContDiff ℝ 1 (fun y => g1 (z y)) := by
      have h1 : ContDiff ℝ 1 (fun y => Complex.exp (s_τ * z y)) :=
        Complex.contDiff_exp.comp (contDiff_const.mul (hz_cd.of_le (by norm_num)))
      have h2 : ContDiff ℝ 1 (fun y => z y ^ n) := (hz_cd.of_le (by norm_num)).pow n
      have h3 : ContDiff ℝ 1 (fun y => z y ^ (n - 1)) := (hz_cd.of_le (by norm_num)).pow (n - 1)
      exact ((contDiff_const.mul h1).mul h2).add (h1.mul (contDiff_const.mul h3))
    have hdz_cd : ContDiff ℝ 1 (dirDeriv e3 j z) := contDiff_dirDeriv_ksu j hz_cd
    rw [dirDeriv_mul_ksu j (hg1_cd.differentiable one_ne_zero x)
        (hdz_cd.differentiable one_ne_zero x),
      hd_g1 j x, dirDeriv_dirDeriv_ksu j hz_cd x]
    ring
  have hprod : ∀ j : Fin 3, dirDeriv2 e3 j (fun y => A y * E y) x =
      dirDeriv2 e3 j A x * E x + 2 * dirDeriv e3 j A x * dirDeriv e3 j E x +
      A x * dirDeriv2 e3 j E x := fun j => by
    rw [← dirDeriv_dirDeriv_ksu j (hA_cd.mul hE_cd) x]
    have hfun : dirDeriv e3 j (fun y => A y * E y) =
        fun y => dirDeriv e3 j A y * E y + A y * dirDeriv e3 j E y := funext fun y =>
      dirDeriv_mul_ksu j (hA_cd.differentiable (by norm_num) y)
        (hE_cd.differentiable (by norm_num) y)
    rw [hfun]
    have hdA := (contDiff_dirDeriv_ksu j hA_cd).differentiable one_ne_zero x
    have hdE_d := (contDiff_dirDeriv_ksu j hE_cd).differentiable one_ne_zero x
    have hA_d := hA_cd.differentiable (by norm_num) x
    have hE_d := hE_cd.differentiable (by norm_num) x
    rw [dirDeriv_add_ksu j (hdA.fun_mul hE_d) (hA_d.fun_mul hdE_d),
      dirDeriv_mul_ksu j hdA hE_d, dirDeriv_mul_ksu j hA_d hdE_d,
      dirDeriv_dirDeriv_ksu j hA_cd x, dirDeriv_dirDeriv_ksu j hE_cd x]
    ring
  have hdA_eq : ∀ j : Fin 3, dirDeriv e3 j A x =
      ((dR3 j w0 x : ℝ) : ℂ) * h x + ((w0 x : ℝ) : ℂ) * dirDeriv e3 j h x := fun j => by
    dsimp only [A]
    rw [dirDeriv_mul_ksu j (differentiableAt_ofReal_ksu (hw0_cd.differentiable (by norm_num) x))
        (hh.differentiable (by norm_num) x),
      dirDeriv_ofReal_ksu (hw0_cd.differentiable (by norm_num) x) j]
  obtain ⟨heik, htr⟩ := ksu_complex_eikonal_and_transport hm hma hcs hx
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
  change ∑ j : Fin 3, dirDeriv2 e3 j (fun z => A z * E z) x = _
  simp_rw [hprod, hdE, hd2E, hdA_eq, Finset.sum_add_distrib]
  have hlapz_eq : ∑ j : Fin 3, dirDeriv2 e3 j z x = laplacian z x :=
    (laplacian_eq_sum_dirDeriv2 e3 z x).symm
  have hrem1 : ∑ j : Fin 3, A x * (g2 (z x) * dirDeriv e3 j z x ^ 2) = 0 := by
    have hpull : ∑ j : Fin 3, A x * (g2 (z x) * dirDeriv e3 j z x ^ 2) =
        (A x * g2 (z x)) * ∑ j : Fin 3, dirDeriv e3 j z x ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, heik, mul_zero]
  have hrem2 : ∑ j : Fin 3,
      (2 * (((dR3 j w0 x : ℝ) : ℂ) * h x + ((w0 x : ℝ) : ℂ) * dirDeriv e3 j h x) *
        (g1 (z x) * dirDeriv e3 j z x)) +
      ∑ j : Fin 3, A x * (g1 (z x) * dirDeriv2 e3 j z x) = 0 := by
    have hsplit : ∀ j : Fin 3,
        2 * (((dR3 j w0 x : ℝ) : ℂ) * h x + ((w0 x : ℝ) : ℂ) * dirDeriv e3 j h x) *
          (g1 (z x) * dirDeriv e3 j z x) =
        (g1 (z x) * h x) * (2 * (((dR3 j w0 x : ℝ) : ℂ) * dirDeriv e3 j z x)) +
        (2 * ((w0 x : ℝ) : ℂ) * g1 (z x)) * (dirDeriv e3 j h x * dirDeriv e3 j z x) :=
      fun j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpull2 : A x * (g1 (z x) * ∑ j : Fin 3, dirDeriv2 e3 j z x) =
        (g1 (z x) * h x) * (((w0 x : ℝ) : ℂ) * ∑ j : Fin 3, dirDeriv2 e3 j z x) := by
      dsimp only [A]; ring
    rw [hpull2, hlapz_eq, hh_ortho]
    have hcomb : (g1 (z x) * h x) * (2 * ∑ j : Fin 3, ((dR3 j w0 x : ℝ) : ℂ) * dirDeriv e3 j z x) +
        (2 * ((w0 x : ℝ) : ℂ) * g1 (z x)) * 0 +
        (g1 (z x) * h x) * (((w0 x : ℝ) : ℂ) * laplacian z x) =
        g1 (z x) * h x * (2 * ∑ j : Fin 3, ((dR3 j w0 x : ℝ) : ℂ) * dirDeriv e3 j z x +
          ((w0 x : ℝ) : ℂ) * laplacian z x) := by ring
    rw [hcomb, htr]; ring
  have h1 : ∑ j : Fin 3, dirDeriv2 e3 j A x * E x = E x * ∑ j : Fin 3, dirDeriv2 e3 j A x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j : Fin 3, A x * (g2 (z x) * dirDeriv e3 j z x ^ 2 + g1 (z x) * dirDeriv2 e3 j z x) =
      ∑ j : Fin 3, A x * (g2 (z x) * dirDeriv e3 j z x ^ 2) +
      ∑ j : Fin 3, A x * (g1 (z x) * dirDeriv2 e3 j z x) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  linear_combination hrem1 + hrem2

lemma ksuH_ortho_z {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (ξ : ℝ) {x : R3} (hx : |x 0| < m) :
    ∑ j : Fin 3, dirDeriv e3 j (ksuH hm hma c s ξ) x * dirDeriv e3 j (ksuZ hm hma c s) x = 0 := by
  have hp_cd : ContDiff ℝ 1 (ksuP hm hma c s) := contDiff_ksuP hm hma c s
  have hH1_cd : ContDiff ℝ 1 (ksuH1D ξ) := contDiff_ksuH1D ξ
  have hdH : ∀ j : Fin 3, dirDeriv e3 j (ksuH hm hma c s ξ) x =
      deriv (ksuH1D ξ) (ksuP hm hma c s x) * ((dR3 j (ksuP hm hma c s) x : ℝ) : ℂ) := fun j => by
    unfold ksuH dirDeriv dR3
    have h1 :=
      (hH1_cd.differentiable one_ne_zero (ksuP hm hma c s x)).hasDerivAt.hasFDerivAt.comp x
        (hp_cd.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (ksuH1D ξ ∘ ksuP hm hma c s) x (e3 j) = _
    rw [h1.fderiv]
    simp [Complex.real_smul, mul_comm]
  have ht_cd : ContDiff ℝ 1 (ksuLogR hm hma) := contDiff_ksuLogR hm hma
  have hψ_cd : ContDiff ℝ 1 (ksuPsi hm hma c s) := contDiff_ksuPsi hm hma c s
  have hdz : ∀ j : Fin 3, dirDeriv e3 j (ksuZ hm hma c s) x =
      ((dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) - Complex.I * ((dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ) :=
    fun j => by
      unfold ksuZ
      have ht_d := differentiableAt_ofReal_ksu (ht_cd.differentiable one_ne_zero x)
      have hψ_d := differentiableAt_ofReal_ksu (hψ_cd.differentiable one_ne_zero x)
      rw [dirDeriv_sub_ksu j ht_d (hψ_d.const_mul Complex.I),
        dirDeriv_const_mul_ksu Complex.I j hψ_d,
        dirDeriv_ofReal_ksu (ht_cd.differentiable one_ne_zero x) j,
        dirDeriv_ofReal_ksu (hψ_cd.differentiable one_ne_zero x) j]
  obtain ⟨hpt, hpψ⟩ := ksu_p_ortho_t_psi hm hma hcs hx
  simp_rw [hdH, hdz]
  have hsplit : ∀ j : Fin 3,
      deriv (ksuH1D ξ) (ksuP hm hma c s x) * ((dR3 j (ksuP hm hma c s) x : ℝ) : ℂ) *
        (((dR3 j (ksuLogR hm hma) x : ℝ) : ℂ) -
          Complex.I * ((dR3 j (ksuPsi hm hma c s) x : ℝ) : ℂ)) =
      deriv (ksuH1D ξ) (ksuP hm hma c s x) *
        ((dR3 j (ksuLogR hm hma) x * dR3 j (ksuP hm hma c s) x : ℝ) : ℂ) -
      (Complex.I * deriv (ksuH1D ξ) (ksuP hm hma c s x)) *
        ((dR3 j (ksuPsi hm hma c s) x * dR3 j (ksuP hm hma c s) x : ℝ) : ℂ) := fun j => by
    push_cast; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hpt, hpψ]
  simp

/-- Exact Laplacian cancellation for the forward spherical CGO leading term `ksuLead1`. -/
theorem laplacian_ksuLead1_eq {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (ξ : ℝ) (n : ℕ) (τ : ℝ) {x : R3} (hx : |x 0| < m) :
    laplacian (ksuLead1 hm hma c s ξ n τ) x =
      Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) * ksuZ hm hma c s x ^ n *
        laplacian (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) * ksuH hm hma c s ξ y) x :=
  laplacian_ksuLead_general_eq hm hma hcs (τ : ℂ) n (contDiff_ksuH hm hma c s ξ) hx
    (ksuH_ortho_z hm hma hcs ξ hx)

/-- Exact Laplacian cancellation for the dual spherical CGO leading term `ksuLead2`. -/
theorem laplacian_ksuLead2_eq {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (τ : ℝ) {x : R3} (hx : |x 0| < m) :
    laplacian (ksuLead2 hm hma c s τ) x =
      Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x) *
        laplacian (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ)) x := by
  have h1 := laplacian_ksuLead_general_eq hm hma hcs (-(τ : ℂ)) 0 (h := fun _ => (1 : ℂ))
    contDiff_const hx (by simp [dirDeriv_const_ksu])
  have hfun1 : (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) * (1 : ℂ) *
      (Complex.exp (-(τ : ℂ) * ksuZ hm hma c s y) * ksuZ hm hma c s y ^ 0)) =
      ksuLead2 hm hma c s τ := funext fun y => by unfold ksuLead2; simp
  have hfun2 : (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) * (1 : ℂ)) =
      fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ) := funext fun y => mul_one _
  rw [hfun1, hfun2, pow_zero, mul_one] at h1
  exact h1

/-- Exact phase-cancelling product of leading spherical CGO terms on `{|x 0| < m}`:
`u_{1,lead} · u_{2,lead} = (a - x₀)⁻¹ · z^n · exp(-i ξ p)`. -/
theorem ksuLead1_mul_ksuLead2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s ξ : ℝ) (n : ℕ) (τ : ℝ)
    {x : R3} (hx : |x 0| < m) :
    ksuLead1 hm hma c s ξ n τ x * ksuLead2 hm hma c s τ x =
      (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)) := by
  unfold ksuLead1 ksuLead2 ksuH ksuH1D
  have hexp : Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) *
      Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x) = 1 := by
    rw [← Complex.exp_add]; simp
  have hw0_sq : ksuW0 hm hma c s x * ksuW0 hm hma c s x *
      Real.sqrt (1 + ksuP hm hma c s x ^ 2) = (a - x 0)⁻¹ := by
    unfold ksuW0 ksuP
    have hy0_pos : 0 < ksuNegY0 hm hma x := ksuNegY0_pos hm hma x
    have hrp_pos : 0 < ksuRPerp hm hma c s x := ksuRPerp_pos hm hma c s x
    have hsq_rp : Real.sqrt (ksuRPerp hm hma c s x) * Real.sqrt (ksuRPerp hm hma c s x) =
        ksuRPerp hm hma c s x := Real.mul_self_sqrt hrp_pos.le
    have h1p : 1 + (ksuYq c s x / ksuNegY0 hm hma x) ^ 2 =
        ksuRPerpSq hm hma c s x / ksuNegY0 hm hma x ^ 2 := by
      unfold ksuRPerpSq; field_simp [hy0_pos.ne']
    have hsqrt : Real.sqrt (1 + (ksuYq c s x / ksuNegY0 hm hma x) ^ 2) =
        ksuRPerp hm hma c s x / ksuNegY0 hm hma x := by
      rw [h1p, Real.sqrt_div (ksuRPerpSq_pos hm hma c s x).le, Real.sqrt_sq hy0_pos.le]
      rfl
    rw [← mul_inv, hsq_rp, hsqrt, ksuNegY0_eq hm hma hx]
    have ha0 : a - x 0 ≠ 0 := by rw [← ksuNegY0_eq hm hma hx]; exact hy0_pos.ne'
    field_simp [hrp_pos.ne', ha0]
  calc ((ksuW0 hm hma c s x : ℝ) : ℂ) *
        (((Real.sqrt (1 + ksuP hm hma c s x ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) *
        (Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) * ksuZ hm hma c s x ^ n) *
        (((ksuW0 hm hma c s x : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x))
      = ((ksuW0 hm hma c s x * ksuW0 hm hma c s x *
            Real.sqrt (1 + ksuP hm hma c s x ^ 2) : ℝ) : ℂ) *
          (Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) *
            Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x)) *
          ksuZ hm hma c s x ^ n *
          Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)) := by push_cast; ring
    _ = _ := by rw [hw0_sq, hexp, mul_one]

end SphericalCGOAmplitudes

section DistributionalRemAndMollify

open scoped Convolution

private lemma L2_norm_sq_eq_setIntegral_box3 {L' : ℝ} (f : Lp ℂ 2 (μBox3 L')) :
    ‖f‖ ^ 2 = ∫ x in boxSetND e3 L', ‖(f : R3 → ℂ) x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← h1, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp

private lemma L2_inner_eq_setIntegral_box3 {L' : ℝ} (f g : Lp ℂ 2 (μBox3 L')) :
    inner ℂ f g = ∫ x in boxSetND e3 L', (g : R3 → ℂ) x * starRingEnd ℂ ((f : R3 → ℂ) x) := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [RCLike.inner_apply]

private lemma integrable_mul_box3_of_continuous {L' : ℝ} {f g : R3 → ℂ} (hf : Continuous f)
    (hg : Continuous g) : IntegrableOn (fun x => f x * g x) (boxSetND e3 L') volume :=
  ((hf.mul hg).continuousOn.integrableOn_compact (isCompact_closedBox3 L')).mono_set
    (boxSetND_subset_closedBox3 L')

private lemma norm_setIntegral_mul_le_box3 {L' : ℝ} {f g : R3 → ℂ} (hf : Continuous f)
    (hg : Continuous g) :
    ‖∫ x in boxSetND e3 L', f x * g x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L', ‖f x‖ ^ 2) *
      Real.sqrt (∫ x in boxSetND e3 L', ‖g x‖ ^ 2) := by
  let fC : R3 → ℂ := fun x => starRingEnd ℂ (f x)
  have hfC_cont : Continuous fC := Complex.continuous_conj.comp hf
  let fLp : Lp ℂ 2 (μBox3 L') := (memLp_two_μBox3_of_continuous L' hfC_cont).toLp fC
  let gLp : Lp ℂ 2 (μBox3 L') := (memLp_two_μBox3_of_continuous L' hg).toLp g
  have hf_ae : (fLp : R3 → ℂ) =ᵐ[μBox3 L'] fC := MemLp.coeFn_toLp _
  have hg_ae : (gLp : R3 → ℂ) =ᵐ[μBox3 L'] g := MemLp.coeFn_toLp _
  have hinner : inner ℂ fLp gLp = ∫ x in boxSetND e3 L', f x * g x := by
    rw [L2_inner_eq_setIntegral_box3]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hg_ae] with x hfx hgx
    rw [hfx, hgx]
    dsimp only [fC]
    rw [starRingEnd_self_apply, mul_comm]
  have hf_norm : ‖fLp‖ = Real.sqrt (∫ x in boxSetND e3 L', ‖f x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg fLp), L2_norm_sq_eq_setIntegral_box3]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hfx
    rw [hfx]; dsimp only [fC]; rw [Complex.norm_conj]
  have hg_norm : ‖gLp‖ = Real.sqrt (∫ x in boxSetND e3 L', ‖g x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg gLp), L2_norm_sq_eq_setIntegral_box3]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hgx
    rw [hgx]
  rw [← hinner, ← hf_norm, ← hg_norm]
  exact norm_inner_le_norm fLp gLp

/-- **Hahn–Banach + Riesz Distributional Remainder Solver for KSU CGOs (Both Signs `σ ∈ {-1, 1}`):**
Given any `Continuous F` on `Q_{L'}` and `q` with `‖q‖ ≤ M_q`, there exists `r ∈ L²(Q_{L'})`
satisfying `‖r‖_{L²(Q_{L'})}² ≤ (4 R_max⁴ / (c₀ τ²)) ‖F‖_{L²(Q_{L'})}²` such that
`U := e^{+τ φ_σ} r` solves `(-Δ + q) U = e^{+τ φ_σ} F` distributionally on `openBox3 L'`. -/
theorem ksu_cgo_distributional_rem_exists {L' a m σ c₀ M_q R_max τ : ℝ}
    (hL' : 0 < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ : 0 < τ)
    (hRmax : 0 < R_max)
    (hR_le : ∀ x ∈ closedBox3 L', ksuR hm hma x ≤ R_max)
    (hφ_bd : ∀ x ∈ closedBox3 L', (1 / 4 : ℝ) ≤ ksuPhiDeriv hm hma σ (c₀ / τ) x ^ 2)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    {q F : R3 → ℂ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L', ‖q x‖ ≤ M_q)
    (hF_cont : Continuous F) :
    ∃ r : R3 → ℂ,
      MemLp r 2 (μBox3 L') ∧
      (∫ x in boxSetND e3 L', ‖r x‖ ^ 2) ≤
        (4 * R_max ^ 4 / (c₀ * τ ^ 2)) * (∫ x in boxSetND e3 L', ‖F x‖ ^ 2) ∧
      ∀ ψ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ openBox3 L' →
        ∫ x in boxSetND e3 L',
            (((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * r x) *
              (-laplacian ψ x + q x * ψ x) =
          ∫ x in boxSetND e3 L',
            (((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * F x) * ψ x := by
  set α := c₀ / τ
  set φ := ksuPhi hm hma σ α
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_ksuPhi hm hma σ α
  have he_cont : Continuous (fun x : R3 => ((Real.exp (τ * φ x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul hφ_cd.continuous))
  have he_cd : ContDiff ℝ 2 (fun x : R3 => ((Real.exp (τ * φ x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hφ_cd))
  let op : (R3 → ℂ) → (R3 → ℂ) := fun ψ x =>
    ((Real.exp (τ * φ x) : ℝ) : ℂ) * (-laplacian ψ x + q x * ψ x)
  have hop_cont : ∀ {ψ : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) ψ → Continuous (op ψ) := fun {ψ} hψ => by
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
    have hlap : Continuous (laplacian ψ) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 ψ)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hψ2
    exact he_cont.mul (hlap.neg.add (hq_cont.mul hψ2.continuous))
  let opLp : ∀ (ψ : R3 → ℂ), ContDiff ℝ (⊤ : ℕ∞) ψ → Lp ℂ 2 (μBox3 L') := fun ψ hψ =>
    (memLp_two_μBox3_of_continuous L' (hop_cont hψ)).toLp (op ψ)
  have hcarl_ψ : ∀ {ψ : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ openBox3 L' →
      ∫ x in boxSetND e3 L', ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x‖ ^ 2 ≤
        (4 * R_max ^ 4 / (c₀ * τ ^ 2)) * ∫ x in boxSetND e3 L', ‖op ψ x‖ ^ 2 := by
    intro ψ hψ hsupp
    let v : R3 → ℂ := fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x
    have hv_cd : ContDiff ℝ 2 v := he_cd.mul (hψ.of_le (by simp))
    have hv_supp : tsupport v ⊆ openBox3 L' :=
      (tsupport_mul_subset_right (f := fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ)) (g := ψ)).trans
        hsupp
    have hcancel : (fun z => ((Real.exp (-τ * φ z) : ℝ) : ℂ) * v z) = ψ := funext fun z => by
      dsimp only [v]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -τ * φ z + τ * φ z = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    have hc := ksu_carleman_compact_support_estimate_3D_complex hL' hm hmL' hma hc₀ hτ hRmax
      hR_le hφ_bd hτ_q hq_cont hq_bd hv_cd hv_supp
    have hcancel_apply : ∀ z, ((Real.exp (-τ * φ z) : ℝ) : ℂ) * v z = ψ z := congrFun hcancel
    have hrhs_eq : ∫ x in boxSetND e3 L',
        ‖((Real.exp (τ * φ x) : ℝ) : ℂ) *
          (-laplacian (fun z => ((Real.exp (-τ * φ z) : ℝ) : ℂ) * v z) x +
            q x * (((Real.exp (-τ * φ x) : ℝ) : ℂ) * v x))‖ ^ 2 =
        ∫ x in boxSetND e3 L', ‖op ψ x‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun x _ => ?_
      rw [hcancel, hcancel_apply]
    dsimp only [v] at hc
    rwa [hrhs_eq] at hc
  have hopLp_norm_sq : ∀ {ψ : R3 → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ),
      ‖opLp ψ hψ‖ ^ 2 = ∫ x in boxSetND e3 L', ‖op ψ x‖ ^ 2 := fun {ψ} hψ => by
    rw [L2_norm_sq_eq_setIntegral_box3]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont hψ))] with x hx
    rw [hx]
  have hop_add : ∀ {ψ₁ ψ₂ : R3 → ℂ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) ψ₂),
      opLp (fun x => ψ₁ x + ψ₂ x) (h₁.add h₂) = opLp ψ₁ h₁ + opLp ψ₂ h₂ := fun {ψ₁ ψ₂} h₁ h₂ => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont (h₁.add h₂))),
      Lp.coeFn_add (opLp ψ₁ h₁) (opLp ψ₂ h₂),
      MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont h₁)),
      MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont h₂))] with x hx hadd hx1 hx2
    rw [hx, hadd, Pi.add_apply, hx1, hx2]
    dsimp only [op]
    have hlap : laplacian (fun z => ψ₁ z + ψ₂ z) x = laplacian ψ₁ x + laplacian ψ₂ x := by
      rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
        laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1_2 : ContDiff ℝ 2 ψ₁ := h₁.of_le (by simp)
      have h2_2 : ContDiff ℝ 2 ψ₂ := h₂.of_le (by simp)
      rw [← dirDeriv_dirDeriv_ksu j (h1_2.add h2_2) x, ← dirDeriv_dirDeriv_ksu j h1_2 x,
        ← dirDeriv_dirDeriv_ksu j h2_2 x]
      have hfun : dirDeriv e3 j (fun z => ψ₁ z + ψ₂ z) =
          fun z => dirDeriv e3 j ψ₁ z + dirDeriv e3 j ψ₂ z := funext fun z =>
        dirDeriv_add_ksu j (h1_2.differentiable (by norm_num) z)
          (h2_2.differentiable (by norm_num) z)
      rw [hfun]
      exact dirDeriv_add_ksu j ((contDiff_dirDeriv_ksu j h1_2).differentiable one_ne_zero x)
        ((contDiff_dirDeriv_ksu j h2_2).differentiable one_ne_zero x)
    rw [hlap]; ring
  have hop_smul : ∀ (c : ℂ) {ψ : R3 → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ),
      opLp (fun x => c * ψ x) (contDiff_const.mul hψ) = c • opLp ψ hψ := fun c {ψ} hψ => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        (memLp_two_μBox3_of_continuous L' (hop_cont (contDiff_const.mul hψ))),
      Lp.coeFn_smul c (opLp ψ hψ),
      MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont hψ))] with x hx hsm hx1
    rw [hx, hsm, Pi.smul_apply, smul_eq_mul, hx1]
    dsimp only [op]
    have hlap : laplacian (fun z => c * ψ z) x = c * laplacian ψ x := by
      rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
      rw [← dirDeriv_dirDeriv_ksu j (contDiff_const.mul hψ2) x, ← dirDeriv_dirDeriv_ksu j hψ2 x]
      have hfun : dirDeriv e3 j (fun z => c * ψ z) = fun z => c * dirDeriv e3 j ψ z :=
        funext fun z => dirDeriv_const_mul_ksu c j (hψ2.differentiable (by norm_num) z)
      rw [hfun]
      exact dirDeriv_const_mul_ksu c j ((contDiff_dirDeriv_ksu j hψ2).differentiable one_ne_zero x)
    rw [hlap]; ring
  let W : Submodule ℂ (Lp ℂ 2 (μBox3 L')) :=
    { carrier := {w | ∃ (ψ : R3 → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ),
        HasCompactSupport ψ ∧ tsupport ψ ⊆ openBox3 L' ∧ w = opLp ψ hψ}
      zero_mem' := by
        refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℂ 2 (μBox3 L'),
          MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont (ψ := 0) contDiff_const))]
          with x h0 hx
        rw [h0, hx]; dsimp only [op]; simp [laplacian_eq_sum_dirDeriv2 e3, dirDeriv2]
      add_mem' := by
        rintro _ _ ⟨ψ₁, h₁, hc₁, hs₁, rfl⟩ ⟨ψ₂, h₂, hc₂, hs₂, rfl⟩
        refine ⟨fun x => ψ₁ x + ψ₂ x, h₁.add h₂, hc₁.add hc₂,
          (tsupport_add (f := ψ₁) (g := ψ₂)).trans (Set.union_subset hs₁ hs₂),
          (hop_add h₁ h₂).symm⟩
      smul_mem' := by
        rintro c _ ⟨ψ, hψ, hc, hs, rfl⟩
        refine ⟨fun x => c * ψ x, contDiff_const.mul hψ, hc.mul_left,
          (tsupport_mul_subset_right (f := fun _ => c) (g := ψ)).trans hs,
          (hop_smul c hψ).symm⟩ }
  set C_bd : ℝ := (2 * R_max ^ 2 / (Real.sqrt c₀ * τ)) *
    Real.sqrt (∫ x in boxSetND e3 L', ‖F x‖ ^ 2)
  have hC_nn : 0 ≤ C_bd := by positivity
  have hpair_bd : ∀ {ψ : R3 → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ), tsupport ψ ⊆ openBox3 L' →
      ‖∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x)‖ ≤
        C_bd * ‖opLp ψ hψ‖ := by
    intro ψ hψ hsupp
    have hcs := norm_setIntegral_mul_le_box3 (L' := L') hF_cont (he_cont.mul hψ.continuous)
    have hc := hcarl_ψ hψ hsupp
    rw [← hopLp_norm_sq hψ] at hc
    have hsq : Real.sqrt (∫ x in boxSetND e3 L', ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x‖ ^ 2) ≤
        (2 * R_max ^ 2 / (Real.sqrt c₀ * τ)) * ‖opLp ψ hψ‖ := by
      have h1 := Real.sqrt_le_sqrt hc
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
      have hfac : Real.sqrt (4 * R_max ^ 4 / (c₀ * τ ^ 2)) =
          2 * R_max ^ 2 / (Real.sqrt c₀ * τ) := by
        rw [Real.sqrt_div (by positivity),
          show (4 * R_max ^ 4 : ℝ) = (2 * R_max ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity), Real.sqrt_mul hc₀.le, Real.sqrt_sq hτ.le]
      rw [hfac] at h1
      exact h1
    calc ‖∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x)‖
        ≤ Real.sqrt (∫ x in boxSetND e3 L', ‖F x‖ ^ 2) *
            Real.sqrt (∫ x in boxSetND e3 L', ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∫ x in boxSetND e3 L', ‖F x‖ ^ 2) *
            ((2 * R_max ^ 2 / (Real.sqrt c₀ * τ)) * ‖opLp ψ hψ‖) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = C_bd * ‖opLp ψ hψ‖ := by dsimp only [C_bd]; ring
  have hwell : ∀ {ψ₁ ψ₂ : R3 → ℂ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) ψ₂),
      tsupport ψ₁ ⊆ openBox3 L' → tsupport ψ₂ ⊆ openBox3 L' →
      opLp ψ₁ h₁ = opLp ψ₂ h₂ →
      ∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₁ x) =
        ∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₂ x) := by
    intro ψ₁ ψ₂ h₁ h₂ hs₁ hs₂ heq
    let ψd : R3 → ℂ := fun x => ψ₁ x + (-1 : ℂ) * ψ₂ x
    have hd : ContDiff ℝ (⊤ : ℕ∞) ψd := h₁.add (contDiff_const.mul h₂)
    have hsd : tsupport ψd ⊆ openBox3 L' :=
      (tsupport_add (f := ψ₁) (g := fun x => (-1 : ℂ) * ψ₂ x)).trans
        (Set.union_subset hs₁ ((tsupport_mul_subset_right (f := fun _ => (-1 : ℂ)) (g := ψ₂)).trans
          hs₂))
    have hop_d : opLp ψd hd = 0 := by
      rw [hop_add h₁ (contDiff_const.mul h₂), hop_smul (-1 : ℂ) h₂, heq]; simp
    have h0 := hpair_bd hd hsd
    rw [hop_d, norm_zero, mul_zero, norm_le_zero_iff] at h0
    have hsplit : (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψd x)) =
        fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₁ x) -
          F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₂ x) := funext fun x => by
      dsimp only [ψd]; ring
    have hi1 : IntegrableOn (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₁ x))
        (boxSetND e3 L') volume :=
      integrable_mul_box3_of_continuous hF_cont (he_cont.mul h₁.continuous)
    have hi2 : IntegrableOn (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₂ x))
        (boxSetND e3 L') volume :=
      integrable_mul_box3_of_continuous hF_cont (he_cont.mul h₂.continuous)
    rw [hsplit, integral_sub hi1 hi2] at h0
    exact sub_eq_zero.mp h0
  let evalW : W → ℂ := fun w =>
    let ψ := Classical.choose w.2
    ∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x)
  have hevalW_eq : ∀ (w : W) (ψ : R3 → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ),
      tsupport ψ ⊆ openBox3 L' → w.1 = opLp ψ hψ →
      evalW w = ∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x) := by
    intro w ψ hψ hs hw
    dsimp only [evalW]
    have hspec := Classical.choose_spec w.2
    obtain ⟨hψ0, _, hs0, hw0⟩ := hspec
    exact hwell hψ0 hψ hs0 hs (hw0.symm.trans hw)
  let Λ₀ : W →ₗ[ℂ] ℂ :=
    { toFun := evalW
      map_add' := fun w₁ w₂ => by
        obtain ⟨ψ₁, h₁, _, hs₁, hw₁⟩ := w₁.2
        obtain ⟨ψ₂, h₂, _, hs₂, hw₂⟩ := w₂.2
        rw [hevalW_eq w₁ ψ₁ h₁ hs₁ hw₁, hevalW_eq w₂ ψ₂ h₂ hs₂ hw₂,
          hevalW_eq (w₁ + w₂) (fun x => ψ₁ x + ψ₂ x) (h₁.add h₂)
            ((tsupport_add (f := ψ₁) (g := ψ₂)).trans (Set.union_subset hs₁ hs₂))
            (by change w₁.1 + w₂.1 = _; rw [hw₁, hw₂, hop_add h₁ h₂])]
        have hfun : (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * (ψ₁ x + ψ₂ x))) =
            fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₁ x) +
              F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₂ x) := funext fun x => by ring
        have hi1 : IntegrableOn (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₁ x))
            (boxSetND e3 L') volume :=
          integrable_mul_box3_of_continuous hF_cont (he_cont.mul h₁.continuous)
        have hi2 : IntegrableOn (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ₂ x))
            (boxSetND e3 L') volume :=
          integrable_mul_box3_of_continuous hF_cont (he_cont.mul h₂.continuous)
        rw [hfun, integral_add hi1 hi2]
      map_smul' := fun c w => by
        obtain ⟨ψ, hψ, _, hs, hw⟩ := w.2
        rw [RingHom.id_apply, smul_eq_mul, hevalW_eq w ψ hψ hs hw,
          hevalW_eq (c • w) (fun x => c * ψ x) (contDiff_const.mul hψ)
            ((tsupport_mul_subset_right (f := fun _ => c) (g := ψ)).trans hs)
            (by change c • w.1 = _; rw [hw, hop_smul c hψ])]
        have hfun : (fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * (c * ψ x))) =
            fun x => c * (F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x)) :=
          funext fun x => by ring
        rw [hfun, integral_const_mul] }
  have hΛ₀_bd : ∀ w : W, ‖Λ₀ w‖ ≤ C_bd * ‖w‖ := fun w => by
    obtain ⟨ψ, hψ, _, hs, hw⟩ := w.2
    change ‖evalW w‖ ≤ C_bd * ‖w.1‖
    rw [hevalW_eq w ψ hψ hs hw, hw]
    exact hpair_bd hψ hs
  let Λ₁ : StrongDual ℂ W := Λ₀.mkContinuous C_bd hΛ₀_bd
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq W Λ₁
  let rLp : Lp ℂ 2 (μBox3 L') := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (μBox3 L'))).symm Λ
  let r : R3 → ℂ := fun x => starRingEnd ℂ ((rLp : R3 → ℂ) x)
  have hr_mem : MemLp r 2 (μBox3 L') := by
    have hm_r : MemLp (rLp : R3 → ℂ) 2 (μBox3 L') := Lp.memLp rLp
    exact hm_r.norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable hm_r.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by rw [Complex.norm_conj])
  refine ⟨r, hr_mem, ?_, ?_⟩
  · have hnorm_r : ∫ x in boxSetND e3 L', ‖r x‖ ^ 2 = ‖rLp‖ ^ 2 := by
      rw [L2_norm_sq_eq_setIntegral_box3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [r]; rw [Complex.norm_conj]
    have hr_le : ‖rLp‖ ≤ C_bd := by
      have h1 : ‖rLp‖ = ‖Λ‖ := LinearIsometryEquiv.norm_map _ Λ
      rw [h1, hΛ_norm]
      exact Λ₀.mkContinuous_norm_le hC_nn hΛ₀_bd
    rw [hnorm_r]
    calc ‖rLp‖ ^ 2 ≤ C_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      _ = (4 * R_max ^ 4 / (c₀ * τ ^ 2)) * (∫ x in boxSetND e3 L', ‖F x‖ ^ 2) := by
          dsimp only [C_bd]
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hc₀.le,
            Real.sq_sqrt (setIntegral_nonneg (measurableSet_boxSetND e3 L') fun _ _ => sq_nonneg _)]
          ring
  · intro ψ hψ hcs hsupp
    have hmemW : opLp ψ hψ ∈ W := ⟨ψ, hψ, hcs, hsupp, rfl⟩
    have hpair1 : Λ (opLp ψ hψ) =
        ∫ x in boxSetND e3 L', F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x) := by
      have h1 := hΛ_ext ⟨opLp ψ hψ, hmemW⟩
      change Λ (opLp ψ hψ) = evalW ⟨opLp ψ hψ, hmemW⟩ at h1
      rw [h1, hevalW_eq ⟨opLp ψ hψ, hmemW⟩ ψ hψ hsupp rfl]
    have hpair2 : Λ (opLp ψ hψ) = ∫ x in boxSetND e3 L', r x * op ψ x := by
      have h1 : inner ℂ rLp (opLp ψ hψ) = Λ (opLp ψ hψ) := InnerProductSpace.toDual_symm_apply
      rw [← h1, L2_inner_eq_setIntegral_box3]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_two_μBox3_of_continuous L' (hop_cont hψ))] with x hx
      rw [hx]; dsimp only [r]; ring
    have heq := hpair2.symm.trans hpair1
    have hL : (fun x => (((Real.exp (τ * φ x) : ℝ) : ℂ) * r x) *
        (-laplacian ψ x + q x * ψ x)) = fun x => r x * op ψ x := funext fun x => by
      dsimp only [op]; ring
    have hR : (fun x => (((Real.exp (τ * φ x) : ℝ) : ℂ) * F x) * ψ x) =
        fun x => F x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * ψ x) := funext fun x => by ring
    rw [hL, hR, heq]

/-- **Pointwise Laplacian of Mollification for Any `LocallyIntegrable` Function:**
`Δ(ρ ⋆ w)(x) = ∫ y, w(y) · Δ(mollifyTest φ x)(y)` — requires ZERO regularity on `w`! -/
theorem laplacian_mollify_eq_integral_laplacian_mollifyTest (φ : ContDiffBump (0 : R3))
    {w : R3 → ℂ} (hw : LocallyIntegrable w volume) (x : R3) :
    laplacian (mollify φ w) x = ∫ y, w y * laplacian (mollifyTest φ x) y := by
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ.normed volume) := φ.contDiff_normed
  have hρ_cs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hm_cd : ContDiff ℝ 2 (mollify φ w) := contDiff_mollify φ hw
  have ht_cd : ContDiff ℝ 2 (mollifyTest φ x) := (contDiff_mollifyTest φ x).of_le (by simp)
  rw [_root_.InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (mollify φ w) e3]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (mollify φ w) x ![e3 i, e3 i] =
        ∫ y, w y * iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i] := by
    intro i
    let g : R3 → ℝ := fun t => fderiv ℝ (φ.normed volume) t (e3 i)
    have hg_cd : ContDiff ℝ 2 g :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 i)).contDiff.comp
        (contDiff_succ_iff_fderiv.mp (hρ_cd.of_le (by simp : (2 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))).2.2
    have hg_cs : HasCompactSupport g := hasCompactSupport_fderiv_apply hρ_cs (e3 i)
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_apply hm_cd]
    have hfun1 : (fun y => fderiv ℝ (mollify φ w) y (e3 i)) = g ⋆[lsmul ℝ ℝ, volume] w :=
      funext fun y => fderiv_mollify_apply φ hw y (e3 i)
    rw [hfun1]
    have hfd := hg_cs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hg_cd.of_le (by norm_num)) hw x
    rw [hfd.fderiv]
    have hex := (hg_cs.fderiv ℝ).convolutionExists_left
      ((lsmul ℝ ℝ).precompL R3) ((hg_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero) hw x
    rw [convolution_def, ContinuousLinearMap.integral_apply hex]
    change ((fun t => fderiv ℝ g t (e3 i)) ⋆[lsmul ℝ ℝ, volume] w) x = _
    rw [convolution_eq_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hmt : iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i] =
        ((fderiv ℝ g (x - y) (e3 i) : ℝ) : ℂ) := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [fderiv_fderiv_apply ht_cd]
      have hfun2 : (fun z => fderiv ℝ (mollifyTest φ x) z (e3 i)) =
          fun z => -((g (x - z) : ℝ) : ℂ) := funext fun z => fderiv_mollifyTest_apply φ x z (e3 i)
      rw [hfun2]
      have hhd : HasFDerivAt (fun z => -((g (x - z) : ℝ) : ℂ))
          (-(-(Complex.ofRealCLM.comp (fderiv ℝ g (x - y))))) y := by
        have h1 := ((hg_cd.differentiable (by norm_num) (x - y)).hasFDerivAt).comp y
          ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp y h1).neg
        refine h2.congr_fderiv ?_
        ext1 v; simp
      rw [hhd.fderiv]; simp
    dsimp only; rw [hmt, lsmul_apply, Complex.real_smul, mul_comm]
  simp_rw [hterm]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [_root_.InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (mollifyTest φ x) e3, Finset.mul_sum]
  · intro i _
    have hcs_i : HasCompactSupport (fun y =>
        iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i]) := by
      have h0 : HasCompactSupport (iteratedFDeriv ℝ 2 (mollifyTest φ x)) :=
        (hasCompactSupport_mollifyTest φ x).iteratedFDeriv 2
      exact h0.mono fun y hy hval => hy (by simp [hval])
    have hc_i : Continuous (fun y => iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℂ ![e3 i, e3 i]).continuous.comp
        (ht_cd.continuous_iteratedFDeriv le_rfl)
    obtain ⟨C, hC⟩ := hcs_i.exists_bound_of_continuous hc_i
    have hint_on : IntegrableOn w (tsupport (fun y =>
        iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i])) volume :=
      hw.integrableOn_isCompact hcs_i
    refine (IntegrableOn.integrable_indicator (hint_on.norm.const_mul C)
      (isClosed_tsupport _).measurableSet).mono' ?_ ?_
    · exact hw.aestronglyMeasurable.mul hc_i.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ tsupport (fun z => iteratedFDeriv ℝ 2 (mollifyTest φ x) z ![e3 i, e3 i])
      · rw [Set.indicator_of_mem hy, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
      · have hz : iteratedFDeriv ℝ 2 (mollifyTest φ x) y ![e3 i, e3 i] = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun z => iteratedFDeriv ℝ 2 (mollifyTest φ x) z ![e3 i, e3 i]) hy
        rw [Set.indicator_of_notMem hy, hz, mul_zero, norm_zero]

/-- **Young's `L²` Inequality for Smooth Mollification on `ℝ³`:**
`∫ ‖mollify φ g‖² ≤ ∫ ‖g‖²` for every `g ∈ L²(ℝ³; ℂ)`. -/
theorem mollify_L2_le_L2 (φ : ContDiffBump (0 : R3)) {g : R3 → ℂ} (hg : MemLp g 2 volume) :
    Integrable (fun x => ‖mollify φ g x‖ ^ 2) volume ∧
      (∫ x, ‖mollify φ g x‖ ^ 2) ≤ ∫ x, ‖g x‖ ^ 2 := by
  set ρ : R3 → ℝ := φ.normed volume
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t => φ.nonneg_normed t
  have hρ_int1 : ∫ t, ρ t = 1 := φ.integral_normed
  have hρ_cont : Continuous ρ := φ.continuous_normed
  have hρ_cs : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_cs
  have hg_sq_int : Integrable (fun x => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hg_loc : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hm_cont : Continuous (mollify φ g) := (contDiff_mollify φ hg_loc (n := 1)).continuous
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (x t : R3) => ENNReal.ofReal (ρ t * ‖g (x - t)‖ ^ 2))
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : R3 × R3 => ρ p.2) (volume.prod volume) :=
      (hρ_cont.comp continuous_snd).aemeasurable
    have h2 : AEMeasurable (fun p : R3 × R3 => ‖g (p.1 - p.2)‖ ^ 2) (volume.prod volume) := by
      have hsub : MeasurePreserving (fun p : R3 × R3 => (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have hg_m : AEMeasurable (fun z : R3 => ‖g z‖ ^ 2) volume :=
        (hg.aestronglyMeasurable.norm.pow 2).aemeasurable
      exact (hg_m.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hsub.quasiMeasurePreserving
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.mul h2)
  have htonelli : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ρ t * ‖g (x - t)‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
    rw [lintegral_lintegral_swap hmeas_prod]
    have hinner : ∀ t : R3, ∫⁻ x, ENNReal.ofReal (ρ t * ‖g (x - t)‖ ^ 2) =
        ENNReal.ofReal (ρ t) * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := fun t => by
      simp_rw [ENNReal.ofReal_mul (hρ_nn t)]
      have hm_t : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖g (x - t)‖ ^ 2)) volume :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((hg.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume t).quasiMeasurePreserving)
      rw [lintegral_const_mul'' _ hm_t]
      congr 1
      exact lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (‖g z‖ ^ 2)) t
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ (show AEMeasurable (fun t => ENNReal.ofReal (ρ t)) volume from
      (ENNReal.measurable_ofReal.comp hρ_cont.measurable).aemeasurable)]
    have hρ_li : ∫⁻ t, ENNReal.ofReal (ρ t) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Filter.Eventually.of_forall hρ_nn),
        hρ_int1, ENNReal.ofReal_one]
    rw [hρ_li, one_mul]
  have hfin : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
      hg_sq_int.hasFiniteIntegral
  have hae_fin : ∀ᵐ x ∂volume, ∫⁻ t, ENNReal.ofReal (ρ t * ‖g (x - t)‖ ^ 2) < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas_prod) (htonelli.trans_lt hfin).ne
  have hae_pt : ∀ᵐ x ∂volume,
      ENNReal.ofReal (‖mollify φ g x‖ ^ 2) ≤ ∫⁻ t, ENNReal.ofReal (ρ t * ‖g (x - t)‖ ^ 2) := by
    filter_upwards [hae_fin] with x hx_fin
    have hgm_x : AEStronglyMeasurable (fun t => g (x - t)) volume :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (volume.measurePreserving_sub_left x).quasiMeasurePreserving
    have hsq_int_x : Integrable (fun t => ρ t * ‖g (x - t)‖ ^ 2) volume := by
      refine ⟨(hρ_cont.aestronglyMeasurable.mul (hgm_x.norm.pow 2)), ?_⟩
      exact (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun t => mul_nonneg (hρ_nn t) (sq_nonneg _))).mpr hx_fin
    have h1_int_x : Integrable (fun t => ρ t * ‖g (x - t)‖) volume := by
      refine (hρ_int.add hsq_int_x).mono' (hρ_cont.aestronglyMeasurable.mul hgm_x.norm) ?_
      refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn t) (norm_nonneg _))]
      dsimp only [Pi.add_apply]
      have hle : ‖g (x - t)‖ ≤ 1 + ‖g (x - t)‖ ^ 2 := by nlinarith [sq_nonneg (‖g (x - t)‖ - 1)]
      nlinarith [hρ_nn t, hle]
    have hnorm_le : ‖mollify φ g x‖ ≤ ∫ t, ρ t * ‖g (x - t)‖ := by
      unfold mollify; rw [convolution_def]
      calc ‖∫ t, lsmul ℝ ℝ (ρ t) (g (x - t))‖
          ≤ ∫ t, ‖lsmul ℝ ℝ (ρ t) (g (x - t))‖ := norm_integral_le_integral_norm _
        _ = ∫ t, ρ t * ‖g (x - t)‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            simp [Real.norm_of_nonneg (hρ_nn t)]
    have hcs_x : (∫ t, ρ t * ‖g (x - t)‖) ^ 2 ≤ ∫ t, ρ t * ‖g (x - t)‖ ^ 2 := by
      set a0 : ℝ := -(∫ t, ρ t * ‖g (x - t)‖)
      have hquad : 0 ≤ ∫ t, ρ t * (a0 + ‖g (x - t)‖) ^ 2 :=
        integral_nonneg fun t => mul_nonneg (hρ_nn t) (sq_nonneg _)
      have hexp : (fun t => ρ t * (a0 + ‖g (x - t)‖) ^ 2) =
          fun t => a0 ^ 2 * ρ t + (2 * a0) * (ρ t * ‖g (x - t)‖) + ρ t * ‖g (x - t)‖ ^ 2 :=
        funext fun t => by ring
      have hi_a : Integrable (fun t => a0 ^ 2 * ρ t) volume := hρ_int.const_mul _
      have hi_b : Integrable (fun t => (2 * a0) * (ρ t * ‖g (x - t)‖)) volume :=
        h1_int_x.const_mul _
      have hi_ab : Integrable (fun t => a0 ^ 2 * ρ t + (2 * a0) * (ρ t * ‖g (x - t)‖)) volume :=
        hi_a.add hi_b
      rw [hexp, integral_add hi_ab hsq_int_x, integral_add hi_a hi_b,
        integral_const_mul, integral_const_mul, hρ_int1] at hquad
      dsimp only [a0] at hquad; linarith
    have hsq_le : ‖mollify φ g x‖ ^ 2 ≤ ∫ t, ρ t * ‖g (x - t)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs_x
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int_x
      (Filter.Eventually.of_forall fun t => mul_nonneg (hρ_nn t) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have hli_le : ∫⁻ x, ENNReal.ofReal (‖mollify φ g x‖ ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) :=
    (lintegral_mono_ae hae_pt).trans_eq htonelli
  have hm_int : Integrable (fun x => ‖mollify φ g x‖ ^ 2) volume := by
    refine ⟨(hm_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
      (hli_le.trans_lt hfin)
  refine ⟨hm_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hm_cont.norm.pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hg.aestronglyMeasurable.norm.pow 2)]
  exact ENNReal.toReal_mono hfin.ne hli_le

/-- **`L²` Approximate Identity for Smooth Mollification on `ℝ³`:**
For any `f ∈ L²(ℝ³; ℂ)` and `ε > 0`, there exists `δ₀ > 0` such that EVERY `ContDiffBump (0 : R3)`
with `φ.rOut ≤ δ₀` satisfies `∫ ‖mollify φ f - f‖² ≤ ε`. -/
theorem exists_mollify_L2_sub_le {f : R3 → ℂ} (hf : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (φ : ContDiffBump (0 : R3)), φ.rOut ≤ δ₀ →
      ∫ x, ‖mollify φ f x - f x‖ ^ 2 ≤ ε := by
  have hf2 : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  obtain ⟨h, hh_cs, hh_int, hh_cont, hh_mem'⟩ :=
    hf2.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) (by norm_num)
      (show 0 < ε / 16 by positivity)
  have hh_mem : MemLp h 2 volume := by simpa using hh_mem'
  have hh_int2 : ∫ x, ‖f x - h x‖ ^ 2 ≤ ε / 16 := by
    simpa [Real.rpow_two] using hh_int
  obtain ⟨R_h, hR_sub⟩ := (hh_cs.isBounded).subset_closedBall (0 : R3)
  set R1 : ℝ := max R_h 0 + 1
  have hR_sub1 : tsupport h ⊆ Metric.closedBall 0 (max R_h 0) :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set V : ℝ := (volume (Metric.closedBall (0 : R3) R1)).toReal
  have hV_fin : volume (Metric.closedBall (0 : R3) R1) ≠ ⊤ :=
    (isCompact_closedBall (0 : R3) R1).measure_lt_top.ne
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set δ₁ : ℝ := Real.sqrt (ε / (16 * (V + 1)))
  have hδ₁_pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  have hh_uc : UniformContinuous h := hh_cs.uniformContinuous_of_continuous hh_cont
  obtain ⟨δ₀', hδ₀'_pos, huc⟩ := Metric.uniformContinuous_iff.mp hh_uc δ₁ hδ₁_pos
  refine ⟨min δ₀' 1, lt_min hδ₀'_pos zero_lt_one, fun φ hφ => ?_⟩
  have hφ_le1 : φ.rOut ≤ 1 := hφ.trans (min_le_right _ _)
  have hφ_leδ : φ.rOut ≤ δ₀' := hφ.trans (min_le_left _ _)
  have hh_zero_out : ∀ x, x ∉ Metric.closedBall (0 : R3) R1 → mollify φ h x - h x = 0 := by
    intro x hx
    have hx_gt : max R_h 0 + 1 < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, R1] using hx
    have hxh0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hle := hR_sub1 hm
      rw [Metric.mem_closedBall, dist_zero_right] at hle
      linarith
    have hmh0 : mollify φ h x = 0 := by
      unfold mollify; rw [convolution_def]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : ‖t‖ < φ.rOut
      · have hxt : max R_h 0 < ‖x - t‖ := by
          have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
          linarith
        have h0 : h (x - t) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have hle := hR_sub1 hm
          rw [Metric.mem_closedBall, dist_zero_right] at hle
          linarith
        simp [h0]
      · have h0 : φ.normed volume t = 0 := by
          by_contra hne
          have hmem : t ∈ Function.support (φ.normed volume) := hne
          rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
          exact ht hmem
        simp [h0]
    rw [hmh0, hxh0, sub_self]
  have hh_pt : ∀ x, ‖mollify φ h x - h x‖ ^ 2 ≤
      Set.indicator (Metric.closedBall (0 : R3) R1) (fun _ => δ₁ ^ 2) x := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R1
    · rw [Set.indicator_of_mem hx]
      have hd : dist (mollify φ h x) (h x) ≤ δ₁ := by
        refine φ.dist_normed_convolution_le hh_cont.aestronglyMeasurable fun y hy => ?_
        rw [Metric.mem_ball] at hy
        exact (huc (hy.trans_le hφ_leδ)).le
      rw [dist_eq_norm] at hd
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    · rw [Set.indicator_of_notMem hx, hh_zero_out x hx, norm_zero, zero_pow two_ne_zero]
  have hm_h_cont : Continuous (fun x => ‖mollify φ h x - h x‖ ^ 2) :=
    (((contDiff_mollify φ hh_cont.locallyIntegrable (n := 1)).continuous.sub hh_cont).norm.pow 2)
  have hind_int : Integrable
      (Set.indicator (Metric.closedBall (0 : R3) R1) (fun _ => δ₁ ^ 2)) volume :=
    (integrableOn_const hV_fin).integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hm_h_int : Integrable (fun x => ‖mollify φ h x - h x‖ ^ 2) volume :=
    hind_int.mono' hm_h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh_pt x)
  have hm_h_le : ∫ x, ‖mollify φ h x - h x‖ ^ 2 ≤ ε / 16 := by
    calc ∫ x, ‖mollify φ h x - h x‖ ^ 2
        ≤ ∫ x, Set.indicator (Metric.closedBall (0 : R3) R1) (fun _ => δ₁ ^ 2) x :=
          integral_mono hm_h_int hind_int hh_pt
      _ = V * δ₁ ^ 2 := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
            smul_eq_mul, Measure.real_def]
      _ ≤ ε / 16 := by
          dsimp only [δ₁]
          rw [Real.sq_sqrt (by positivity)]
          have h1 : V / (V + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc V * (ε / (16 * (V + 1))) = (V / (V + 1)) * (ε / 16) := by field_simp
            _ ≤ 1 * (ε / 16) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ε / 16 := one_mul _
  have hfh_mem : MemLp (fun x => f x - h x) 2 volume := hf.sub hh_mem
  have hfh_sq_int : Integrable (fun x => ‖f x - h x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfh_mem.aestronglyMeasurable).mp hfh_mem
  obtain ⟨hmfh_int, hmfh_le⟩ := mollify_L2_le_L2 φ hfh_mem
  have hlin : ∀ x, mollify φ f x - f x =
      mollify φ (fun y => f y - h y) x + (mollify φ h x - h x) - (f x - h x) := fun x => by
    have hm_sub : mollify φ (fun y => f y - h y) x = mollify φ f x - mollify φ h x := by
      unfold mollify; rw [convolution_def, convolution_def, convolution_def]
      have hconv_f := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) (hf.locallyIntegrable (by norm_num)) x
      have hconv_h := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) (hh_mem.locallyIntegrable (by norm_num)) x
      rw [← integral_sub hconv_f hconv_h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [lsmul_apply, smul_sub]
    rw [hm_sub]; ring
  have hpt3 : ∀ x, ‖mollify φ f x - f x‖ ^ 2 ≤
      3 * ‖mollify φ (fun y => f y - h y) x‖ ^ 2 +
      3 * ‖mollify φ h x - h x‖ ^ 2 + 3 * ‖f x - h x‖ ^ 2 := fun x => by
    rw [hlin x]
    have htri : ‖mollify φ (fun y => f y - h y) x + (mollify φ h x - h x) - (f x - h x)‖ ≤
        ‖mollify φ (fun y => f y - h y) x‖ + ‖mollify φ h x - h x‖ + ‖f x - h x‖ := by
      calc ‖mollify φ (fun y => f y - h y) x + (mollify φ h x - h x) - (f x - h x)‖
          ≤ ‖mollify φ (fun y => f y - h y) x + (mollify φ h x - h x)‖ + ‖f x - h x‖ :=
            norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq3 _ _ _)
  have hlhs_int : Integrable (fun x => ‖mollify φ f x - f x‖ ^ 2) volume := by
    have hm_f_cont : Continuous (mollify φ f) :=
      (contDiff_mollify φ (hf.locallyIntegrable (by norm_num)) (n := 1)).continuous
    refine (((hmfh_int.const_mul 3).add (hm_h_int.const_mul 3)).add
      (hfh_sq_int.const_mul 3)).mono'
      ((hm_f_cont.aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt3 x
  calc ∫ x, ‖mollify φ f x - f x‖ ^ 2
      ≤ ∫ x, (3 * ‖mollify φ (fun y => f y - h y) x‖ ^ 2 +
          3 * ‖mollify φ h x - h x‖ ^ 2 + 3 * ‖f x - h x‖ ^ 2) :=
        integral_mono hlhs_int
          (((hmfh_int.const_mul 3).add (hm_h_int.const_mul 3)).add (hfh_sq_int.const_mul 3)) hpt3
    _ = 3 * (∫ x, ‖mollify φ (fun y => f y - h y) x‖ ^ 2) +
        3 * (∫ x, ‖mollify φ h x - h x‖ ^ 2) + 3 * (∫ x, ‖f x - h x‖ ^ 2) := by
        have hi1 : Integrable (fun x => 3 * ‖mollify φ (fun y => f y - h y) x‖ ^ 2) volume :=
          hmfh_int.const_mul 3
        have hi2 : Integrable (fun x => 3 * ‖mollify φ h x - h x‖ ^ 2) volume :=
          hm_h_int.const_mul 3
        have hi3 : Integrable (fun x => 3 * ‖f x - h x‖ ^ 2) volume :=
          hfh_sq_int.const_mul 3
        have hi12 : Integrable (fun x =>
            3 * ‖mollify φ (fun y => f y - h y) x‖ ^ 2 +
              3 * ‖mollify φ h x - h x‖ ^ 2) volume := hi1.add hi2
        rw [integral_add hi12 hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (ε / 16) + 3 * (ε / 16) + 3 * (ε / 16) := by
        linarith [hmfh_le, hm_h_le, hh_int2]
    _ ≤ ε := by linarith

/-- **1D Front-Face (`+L/2`) Trace Inequality on `Q_L`:**
Companion to `face_trace_L2_le_3D`, proved by reflecting coordinate `j`. -/
theorem face_trace_pos_L2_le_3D {L : ℝ} (hL : 0 < L) (j : Fin 3) {f : R3 → ℂ}
    (hf : ContDiff ℝ 1 f) :
    ∫ y in boxCube 2 L, ‖f (boxPoint e3 j (L / 2) y)‖ ^ 2 ≤
      (2 / L) * (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
        2 * L * (∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2) := by
  let T : R3 →L[ℝ] R3 := ContinuousLinearMap.id ℝ R3 -
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e3 j))
  have hT_apply : ∀ x : R3, T x = x - (2 * x j) • e3 j := fun x => by
    simp [T, mul_smul]
  have hT_bp : ∀ (t : ℝ) (y : Fin 2 → ℝ), T (boxPoint e3 j t y) = boxPoint e3 j (-t) y := by
    intro t y; ext k
    rw [hT_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_apply, boxPoint_e3_apply_same]
    by_cases hk : k = j
    · subst hk; rw [boxPoint_e3_apply_same, boxPoint_e3_apply_same]; simp; ring
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
      simp [Fin.succAbove_ne j r]
  have hT_ej : T (e3 j) = -(e3 j) := by
    rw [hT_apply, e3_apply]
    simp only [EuclideanSpace.basisFun_apply, ↓reduceIte, mul_one]
    rw [two_smul]; abel
  let fT : R3 → ℂ := fun x => f (T x)
  have hfT : ContDiff ℝ 1 fT := hf.comp T.contDiff
  have hd_fT : ∀ x : R3, dirDeriv e3 j fT x = -dirDeriv e3 j f (T x) := fun x => by
    unfold dirDeriv fT
    have h := (hf.differentiable one_ne_zero (T x)).hasFDerivAt.comp x T.hasFDerivAt
    change fderiv ℝ (f ∘ T) x (e3 j) = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply, hT_ej, map_neg]
  have hint_T : ∀ {g : R3 → ℝ}, Continuous g →
      ∫ x in boxSetND e3 L, g (T x) = ∫ x in boxSetND e3 L, g x := fun {g} hg => by
    apply Complex.ofReal_injective
    have hcT : Continuous (fun x => (g (T x) : ℂ)) :=
      Complex.continuous_ofReal.comp (hg.comp T.continuous)
    have hcG : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg
    rw [← integral_complex_ofReal, ← integral_complex_ofReal,
      integral_boxSetND_eq_iterated e3 hL j hcT,
      integral_boxSetND_eq_iterated e3 hL j hcG]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    simp_rw [hT_bp]
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun s : ℝ => (g (boxPoint e3 j s y) : ℂ)) (a := -L / 2) (b := L / 2)
    have h1 : -(-L / 2) = L / 2 := by ring
    have h2 : -(L / 2) = -L / 2 := by ring
    rw [h1, h2] at hneg
    exact hneg
  have hbase := face_trace_L2_le_3D hL j hfT
  have hface_eq : ∀ y : Fin 2 → ℝ, ‖fT (boxPoint e3 j (-L / 2) y)‖ ^ 2 =
      ‖f (boxPoint e3 j (L / 2) y)‖ ^ 2 := fun y => by
    dsimp only [fT]; rw [hT_bp, show -(-L / 2) = L / 2 by ring]
  simp_rw [hface_eq] at hbase
  have h1 : ∫ x in boxSetND e3 L, ‖fT x‖ ^ 2 = ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 :=
    hint_T (hf.continuous.norm.pow 2)
  have h2 : ∫ x in boxSetND e3 L, ‖dirDeriv e3 j fT x‖ ^ 2 =
      ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 := by
    have hfun : (fun x => ‖dirDeriv e3 j fT x‖ ^ 2) = fun x => ‖dirDeriv e3 j f (T x)‖ ^ 2 :=
      funext fun x => by rw [hd_fT, norm_neg]
    rw [hfun]
    exact hint_T (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)
  rw [h1, h2] at hbase
  exact hbase

/-- Smooth product-of-bumps cutoff `η ∈ C^∞_c(openBox3 L'')` with `0 ≤ η ≤ 1`,
`η ≡ 1` on `closedBox3 L`, and `η = 0` on all 6 faces of `∂Q_{L''}`. -/
lemma exists_box_smooth_cutoff {L L'' : ℝ} (hL : 0 < L) (hLL : L < L'') :
    ∃ η : R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ closedBox3 L, η x = 1) ∧
      VanishesOnBoxBdry3DR L'' η := by
  let b1 : ContDiffBump (0 : ℝ) := ⟨L / 2, (L + L'') / 4, by linarith, by linarith⟩
  let η : R3 → ℝ := fun x => b1 (x 0) * b1 (x 1) * b1 (x 2)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    ((b1.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (b1.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (b1.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  refine ⟨η, hη_cd, ?_, ?_, ?_⟩
  · intro x
    have h0 := b1.nonneg' (x 0); have h0' := b1.le_one (x := x 0)
    have h1 := b1.nonneg' (x 1); have h1' := b1.le_one (x := x 1)
    have h2 := b1.nonneg' (x 2); have h2' := b1.le_one (x := x 2)
    refine ⟨by positivity, ?_⟩
    have h01 : b1 (x 0) * b1 (x 1) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg h0 h1]
  · intro x hx
    have hcoord : ∀ j : Fin 3, b1 (x j) = 1 := fun j => by
      apply b1.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      dsimp only [b1]
      have hc := mem_closedBox3_coord hx j
      exact abs_le.mpr ⟨by linarith only [hc.1], hc.2⟩
    dsimp only [η]; rw [hcoord 0, hcoord 1, hcoord 2]; ring
  · intro j y _
    have hzero : ∀ s : ℝ, (s = L'' / 2 ∨ s = -L'' / 2) → b1 s = 0 := fun s hs => by
      apply b1.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith)]; dsimp only [b1]; linarith
      · rw [neg_div, abs_neg, abs_of_pos (by linarith)]; dsimp only [b1]; linarith
    have hbp0 : ∀ (s : ℝ), (s = L'' / 2 ∨ s = -L'' / 2) → η (boxPoint e3 j s y) = 0 :=
      fun s hs => by
      dsimp only [η]
      fin_cases j
      · change b1 (boxPoint e3 0 s y 0) * _ * _ = 0
        rw [boxPoint_e3_apply_same, hzero s hs]; ring
      · change _ * b1 (boxPoint e3 1 s y 1) * _ = 0
        rw [boxPoint_e3_apply_same, hzero s hs]; ring
      · change _ * _ * b1 (boxPoint e3 2 s y 2) = 0
        rw [boxPoint_e3_apply_same, hzero s hs]; ring
    exact ⟨hbp0 (L'' / 2) (Or.inl rfl), hbp0 (-L'' / 2) (Or.inr rfl)⟩

/-- **Smooth Weighted Caccioppoli Gradient Estimate on `Q_L ⊂ Q_{L''}`:**
For ANY `C²` complex function `U`, smooth weight `φ`, continuous potential `q`, `τ ≥ 1`, and
`V(x) = e^{-τ φ(x)} U(x)`, the `L²(Q_L)` gradient energy of `V` is controlled by
`C_η τ² ∫_{Q_{L''}} ‖V‖² + ∫_{Q_{L''}} ‖e^{-τ φ} (-Δ U + q U)‖²`, with `C_η` depending ONLY on
`L, L''` and uniform `L^∞(Q_{L''})` bounds on `q, ∇φ, Δφ` (independent of `τ ≥ 1` and `U`). -/
theorem ksu_caccioppoli_grad_bound_3D {L L'' M_q M_g M_lap : ℝ} (hL : 0 < L) (hLL : L < L'')
    (hMq : 0 ≤ M_q) (hMg : 0 ≤ M_g) (hMlap : 0 ≤ M_lap) :
    ∃ C_η > 0, ∀ {τ : ℝ}, 1 ≤ τ →
      ∀ {φ : R3 → ℝ}, ContDiff ℝ 2 φ →
        (∀ x ∈ closedBox3 L'', ∀ j : Fin 3, |dR3 j φ x| ≤ M_g) →
        (∀ x ∈ closedBox3 L'', |∑ j : Fin 3, dR3_2 j j φ x| ≤ M_lap) →
      ∀ {q : R3 → ℂ}, Continuous q → (∀ x ∈ closedBox3 L'', ‖q x‖ ≤ M_q) →
      ∀ {U : R3 → ℂ}, ContDiff ℝ 2 U →
        let V : R3 → ℂ := fun x => ((Real.exp (-τ * φ x) : ℝ) : ℂ) * U x
        ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V x‖ ^ 2 ≤
          C_η * τ ^ 2 * (∫ x in boxSetND e3 L'', ‖V x‖ ^ 2) +
          ∫ x in boxSetND e3 L'',
            ‖((Real.exp (-τ * φ x) : ℝ) : ℂ) * (-laplacian U x + q x * U x)‖ ^ 2 := by
  obtain ⟨η, hη_cd, hη_01, hη_one, hη_bdry⟩ := exists_box_smooth_cutoff hL hLL
  have hη2 : ContDiff ℝ 2 η := hη_cd.of_le (by simp)
  have hgrad_bd : ∃ M_η ≥ (0 : ℝ), ∀ x ∈ closedBox3 L'', ∀ j : Fin 3, |dR3 j η x| ≤ M_η := by
    have hcont : Continuous (fun x => ∑ j : Fin 3, |dR3 j η x|) :=
      continuous_finsetSum_ksu _ fun j _ => (continuous_dR3_ksu j (hη2.of_le (by norm_num))).abs
    obtain ⟨M_η, hM_η⟩ := (isCompact_closedBox3 L'').exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M_η 0, le_max_right _ _, fun x hx j => ?_⟩
    have hle : |dR3 j η x| ≤ ∑ k : Fin 3, |dR3 k η x| :=
      Finset.single_le_sum (f := fun k : Fin 3 => |dR3 k η x|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hnorm := hM_η x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)] at hnorm
    linarith [le_max_left M_η 0]
  obtain ⟨M_η, hMη_nn, hMη⟩ := hgrad_bd
  set C_η : ℝ := 1 + 30 * M_g ^ 2 + 2 * M_lap + 2 * M_q + 24 * M_η ^ 2
  refine ⟨C_η, by positivity, fun {τ} hτ {φ} hφ hφg hφlap {q} hq hq_bd {U} hU => ?_⟩
  dsimp only
  set V : R3 → ℂ := fun x => ((Real.exp (-τ * φ x) : ℝ) : ℂ) * U x
  set R_eff : R3 → ℂ := fun x =>
    ((Real.exp (-τ * φ x) : ℝ) : ℂ) * (-laplacian U x + q x * U x)
  have hL'' : 0 < L'' := hL.trans hLL
  have he_neg_cd : ContDiff ℝ 2 (fun x => ((Real.exp (-τ * φ x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hφ))
  have he_pos_cd : ContDiff ℝ 2 (fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hφ))
  have hV_cd : ContDiff ℝ 2 V := he_neg_cd.mul hU
  have hU_eq : U = fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ) * V x := funext fun x => by
    dsimp only [V]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : τ * φ x + -τ * φ x = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hReff_eq : ∀ x : R3, R_eff x =
      -laplacian V x -
      2 * (τ : ℂ) * (∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x) -
      (((τ * (∑ j : Fin 3, dR3_2 j j φ x) +
        τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) : ℝ) : ℂ)) * V x +
      q x * V x := fun x => by
    have hde : ∀ (j : Fin 3) (y : R3),
        dirDeriv e3 j (fun z => ((Real.exp (τ * φ z) : ℝ) : ℂ)) y =
          ((Real.exp (τ * φ y) : ℝ) : ℂ) * ((τ * dR3 j φ y : ℝ) : ℂ) := fun j y => by
      have he_d : DifferentiableAt ℝ (fun z => Real.exp (τ * φ z)) y :=
        Real.differentiableAt_exp.comp y ((hφ.differentiable (by norm_num) y).const_mul τ)
      rw [dirDeriv_ofReal_ksu he_d j]
      have h1 : dR3 j (fun z => Real.exp (τ * φ z)) y =
          Real.exp (τ * φ y) * (τ * dR3 j φ y) := by
        unfold dR3
        have hfd := (Real.hasDerivAt_exp (τ * φ y)).comp_hasFDerivAt y
          ((hφ.differentiable (by norm_num) y).hasFDerivAt.const_mul τ)
        change fderiv ℝ (Real.exp ∘ fun z => τ * φ z) y (e3 j) = _
        rw [hfd.fderiv]; simp [smul_eq_mul]
      rw [h1]; push_cast; ring
    have hd2U : ∀ j : Fin 3, dirDeriv2 e3 j U x =
        ((Real.exp (τ * φ x) : ℝ) : ℂ) *
          (dirDeriv2 e3 j V x + 2 * (τ : ℂ) * ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x +
            (((τ * dR3_2 j j φ x + τ ^ 2 * dR3 j φ x ^ 2 : ℝ) : ℂ)) * V x) := fun j => by
      rw [← dirDeriv_dirDeriv_ksu j hU x]
      have hfun : dirDeriv e3 j U = fun y => ((Real.exp (τ * φ y) : ℝ) : ℂ) *
          (dirDeriv e3 j V y + ((τ * dR3 j φ y : ℝ) : ℂ) * V y) := funext fun y => by
        rw [hU_eq, dirDeriv_mul_ksu j (he_pos_cd.differentiable (by norm_num) y)
          (hV_cd.differentiable (by norm_num) y), hde j y]
        ring
      rw [hfun]
      have hV1 : ContDiff ℝ 1 (dirDeriv e3 j V) := contDiff_dirDeriv_ksu j hV_cd
      have hφ1 : ContDiff ℝ 1 (dR3 j φ) := contDiff_dR3_ksu j hφ
      have hterm1 : DifferentiableAt ℝ (fun y => ((τ * dR3 j φ y : ℝ) : ℂ)) x :=
        differentiableAt_ofReal_ksu ((hφ1.differentiable one_ne_zero x).const_mul τ)
      have he_pos_x : DifferentiableAt ℝ (fun y => ((Real.exp (τ * φ y) : ℝ) : ℂ)) x :=
        he_pos_cd.differentiable (by norm_num) x
      have hV_x : DifferentiableAt ℝ V x := hV_cd.differentiable (by norm_num) x
      have hV1_x : DifferentiableAt ℝ (dirDeriv e3 j V) x := hV1.differentiable one_ne_zero x
      rw [dirDeriv_mul_ksu j he_pos_x (hV1_x.fun_add (hterm1.fun_mul hV_x)),
        hde j x,
        dirDeriv_add_ksu j hV1_x (hterm1.fun_mul hV_x),
        dirDeriv_dirDeriv_ksu j hV_cd x,
        dirDeriv_mul_ksu j hterm1 hV_x,
        dirDeriv_ofReal_ksu ((hφ1.differentiable one_ne_zero x).const_mul τ) j,
        dR3_const_mul τ (hφ1.differentiable one_ne_zero x) j, dR3_dR3 hφ j j x]
      push_cast; ring
    have hlapU : laplacian U x = ((Real.exp (τ * φ x) : ℝ) : ℂ) *
        (laplacian V x + 2 * (τ : ℂ) *
          (∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x) +
          (((τ * (∑ j : Fin 3, dR3_2 j j φ x) +
            τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) : ℝ) : ℂ)) * V x) := by
      rw [laplacian_eq_sum_dirDeriv2 e3 U, laplacian_eq_sum_dirDeriv2 e3 V]
      simp_rw [hd2U, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      have h1 : ∑ j : Fin 3, 2 * (τ : ℂ) * ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x =
          2 * (τ : ℂ) * ∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin 3, ((τ * dR3_2 j j φ x + τ ^ 2 * dR3 j φ x ^ 2 : ℝ) : ℂ) * V x =
          (((τ * (∑ j : Fin 3, dR3_2 j j φ x) +
            τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) : ℝ) : ℂ)) * V x := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [h1, h2]
    dsimp only [R_eff]
    rw [hlapU]
    have hc : ((Real.exp (-τ * φ x) : ℝ) : ℂ) * ((Real.exp (τ * φ x) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -τ * φ x + τ * φ x = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    have hqV : ((Real.exp (-τ * φ x) : ℝ) : ℂ) * (q x * U x) = q x * V x := by
      dsimp only [V]; ring
    rw [mul_add, hqV, mul_neg, ← mul_assoc, hc, one_mul]
    ring
  let u : R3 → ℝ := fun x => (V x).re
  let v : R3 → ℝ := fun x => (V x).im
  have hu_cd : ContDiff ℝ 2 u := Complex.reCLM.contDiff.comp hV_cd
  have hv_cd : ContDiff ℝ 2 v := Complex.imCLM.contDiff.comp hV_cd
  have hre_dV : ∀ (j : Fin 3) (x : R3), (dirDeriv e3 j V x).re = dR3 j u x := fun j x => by
    unfold dirDeriv dR3 u
    have h := Complex.reCLM.hasFDerivAt.comp x (hV_cd.differentiable (by norm_num) x).hasFDerivAt
    change _ = fderiv ℝ (Complex.reCLM ∘ V) x (e3 j)
    rw [h.fderiv]; rfl
  have him_dV : ∀ (j : Fin 3) (x : R3), (dirDeriv e3 j V x).im = dR3 j v x := fun j x => by
    unfold dirDeriv dR3 v
    have h := Complex.imCLM.hasFDerivAt.comp x (hV_cd.differentiable (by norm_num) x).hasFDerivAt
    change _ = fderiv ℝ (Complex.imCLM ∘ V) x (e3 j)
    rw [h.fderiv]; rfl
  have hre_d2V : ∀ (j : Fin 3) (x : R3), (dirDeriv2 e3 j V x).re = dR3_2 j j u x := fun j x => by
    rw [← dirDeriv_dirDeriv_ksu j hV_cd x, ← dR3_dR3 hu_cd j j x]
    have hfun : dR3 j u = Complex.reCLM ∘ dirDeriv e3 j V := funext fun y => (hre_dV j y).symm
    rw [hfun]
    change (fderiv ℝ (dirDeriv e3 j V) x (e3 j)).re =
      fderiv ℝ (Complex.reCLM ∘ dirDeriv e3 j V) x (e3 j)
    have h := Complex.reCLM.hasFDerivAt.comp x
      ((contDiff_dirDeriv_ksu j hV_cd).differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]; rfl
  have him_d2V : ∀ (j : Fin 3) (x : R3), (dirDeriv2 e3 j V x).im = dR3_2 j j v x := fun j x => by
    rw [← dirDeriv_dirDeriv_ksu j hV_cd x, ← dR3_dR3 hv_cd j j x]
    have hfun : dR3 j v = Complex.imCLM ∘ dirDeriv e3 j V := funext fun y => (him_dV j y).symm
    rw [hfun]
    change (fderiv ℝ (dirDeriv e3 j V) x (e3 j)).im =
      fderiv ℝ (Complex.imCLM ∘ dirDeriv e3 j V) x (e3 j)
    have h := Complex.imCLM.hasFDerivAt.comp x
      ((contDiff_dirDeriv_ksu j hV_cd).differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]; rfl
  have hibp_j : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L'',
        (η x ^ 2 * ‖dirDeriv e3 j V x‖ ^ 2 +
          2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re +
          η x ^ 2 * (dirDeriv2 e3 j V x * starRingEnd ℂ (V x)).re) = 0 := by
    intro j
    let F_j : R3 → ℝ := fun x => η x ^ 2 * (u x * dR3 j u x + v x * dR3 j v x)
    have hFj_cd : ContDiff ℝ 1 F_j :=
      ((hη2.of_le (by norm_num)).pow 2).mul
        (((hu_cd.of_le (by norm_num)).mul (contDiff_dR3_ksu j hu_cd)).add
          ((hv_cd.of_le (by norm_num)).mul (contDiff_dR3_ksu j hv_cd)))
    have hdiv := integral_boxSet3DR_dR3_eq_face_sub_ksu hL'' j hFj_cd
    have hface0 : ∫ y in boxCube 2 L'',
        (F_j (boxPoint e3 j (L'' / 2) y) - F_j (boxPoint e3 j (-L'' / 2) y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hyIcc : ∀ i : Fin 2, y i ∈ Set.Icc (-L'' / 2) (L'' / 2) := fun i =>
        ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
      have h1 := (hη_bdry j y hyIcc).1
      have h2 := (hη_bdry j y hyIcc).2
      dsimp only [F_j]; rw [h1, h2]; ring
    rw [hface0] at hdiv
    rw [← hdiv]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L'') fun x _ => ?_
    have hη_d := (hη2.of_le (by norm_num)).differentiable one_ne_zero x
    have hu_d := (hu_cd.of_le (by norm_num)).differentiable one_ne_zero x
    have hv_d := (hv_cd.of_le (by norm_num)).differentiable one_ne_zero x
    have hdu_d := (contDiff_dR3_ksu j hu_cd).differentiable one_ne_zero x
    have hdv_d := (contDiff_dR3_ksu j hv_cd).differentiable one_ne_zero x
    dsimp only [F_j]
    rw [dR3_mul (hη_d.fun_pow 2) ((hu_d.fun_mul hdu_d).fun_add (hv_d.fun_mul hdv_d)) j,
      dR3_pow hη_d 2 j, dR3_add (hu_d.fun_mul hdu_d) (hv_d.fun_mul hdv_d) j,
      dR3_mul hu_d hdu_d j, dR3_mul hv_d hdv_d j,
      dR3_dR3 hu_cd j j x, dR3_dR3 hv_cd j j x]
    simp only [Nat.cast_ofNat, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, hre_dV, him_dV, hre_d2V, him_d2V]
    dsimp only [u, v]; ring
  have hsum_ibp : ∫ x in boxSetND e3 L'',
      (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
        (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
        η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) = 0 := by
    have hfun : (fun x => η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
        (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
        η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) =
        fun x => ∑ j : Fin 3, (η x ^ 2 * ‖dirDeriv e3 j V x‖ ^ 2 +
          2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re +
          η x ^ 2 * (dirDeriv2 e3 j V x * starRingEnd ℂ (V x)).re) := funext fun x => by
      rw [laplacian_eq_sum_dirDeriv2 e3 V x, Finset.sum_mul, Complex.re_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hfun, integral_finsetSum]
    · exact Finset.sum_eq_zero fun j _ => hibp_j j
    · intro j _
      have hdV_c := continuous_dirDeriv e3 j (hV_cd.of_le (by norm_num))
      have hdη_c := continuous_dR3_ksu j (hη2.of_le (by norm_num))
      exact integrableOn_box3_R_ksu
        ((((hη2.continuous.pow 2).mul (hdV_c.norm.pow 2)).add
          (((continuous_const.mul hη2.continuous).mul hdη_c).mul
            (Complex.continuous_re.comp
              (hdV_c.mul (Complex.continuous_conj.comp hV_cd.continuous))))).add
          ((hη2.continuous.pow 2).mul (Complex.continuous_re.comp
            ((continuous_dirDeriv2 e3 j hV_cd).mul
              (Complex.continuous_conj.comp hV_cd.continuous)))))
  have hpt_cacc : ∀ x ∈ boxSetND e3 L'',
      η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) ≤
        2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) +
        C_η * τ ^ 2 * ‖V x‖ ^ 2 + ‖R_eff x‖ ^ 2 := by
    intro x hx
    have hxC : x ∈ closedBox3 L'' := boxSetND_subset_closedBox3 L'' hx
    have hη_ge := (hη_01 x).1
    have hη_le := (hη_01 x).2
    have hη2_le : η x ^ 2 ≤ 1 := by nlinarith
    have hτ2_ge : 1 ≤ τ ^ 2 := by nlinarith
    have hτ_le_τ2 : τ ≤ τ ^ 2 := by nlinarith
    have hη_cross : -(∑ j : Fin 3, 2 * η x * dR3 j η x *
        (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) ≤
        (1 / 4 : ℝ) * η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
        12 * M_η ^ 2 * ‖V x‖ ^ 2 := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      have h12 : (12 * M_η ^ 2 * ‖V x‖ ^ 2 : ℝ) = ∑ _j : Fin 3, 4 * M_η ^ 2 * ‖V x‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring
      rw [h12, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hre_le : |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| ≤
          ‖dirDeriv e3 j V x‖ * ‖V x‖ := by
        calc |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re|
            ≤ ‖dirDeriv e3 j V x * starRingEnd ℂ (V x)‖ := Complex.abs_re_le_norm _
          _ = ‖dirDeriv e3 j V x‖ * ‖V x‖ := by rw [norm_mul, Complex.norm_conj]
      have hdj : |dR3 j η x| ≤ M_η := hMη x hxC j
      have hprod_le : -(2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) ≤
          2 * (η x * ‖dirDeriv e3 j V x‖) * (M_η * ‖V x‖) := by
        have h1 : -(2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) ≤
            |2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| :=
          neg_le_abs _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hη_ge] at h1
        have h2 : 2 * η x * |dR3 j η x| * |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| ≤
            2 * η x * M_η * (‖dirDeriv e3 j V x‖ * ‖V x‖) := by gcongr
        linarith
      nlinarith [sq_nonneg (η x * ‖dirDeriv e3 j V x‖ / 2 - 2 * M_η * ‖V x‖)]
    have hlap_term : -(η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) ≤
        (1 / 4 : ℝ) * η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
        (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 +
        (1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2 := by
      have hnegV : -laplacian V x = R_eff x +
          2 * (τ : ℂ) * (∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x) +
          (((τ * (∑ j : Fin 3, dR3_2 j j φ x) +
            τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) : ℝ) : ℂ)) * V x - q x * V x := by
        linear_combination -(hReff_eq x)
      have hre_neg : -(laplacian V x * starRingEnd ℂ (V x)).re =
          ((-laplacian V x) * starRingEnd ℂ (V x)).re := by
        rw [neg_mul, Complex.neg_re]
      rw [← mul_neg, hre_neg, hnegV]
      have hsplit_re : ((R_eff x +
            2 * (τ : ℂ) * (∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x) +
            (((τ * (∑ j : Fin 3, dR3_2 j j φ x) +
              τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) : ℝ) : ℂ)) * V x - q x * V x) *
            starRingEnd ℂ (V x)).re =
          (R_eff x * starRingEnd ℂ (V x)).re +
          (∑ j : Fin 3, 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          (τ * (∑ j : Fin 3, dR3_2 j j φ x) + τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2)) * ‖V x‖ ^ 2 -
          (q x * V x * starRingEnd ℂ (V x)).re := by
        have hVconj : V x * starRingEnd ℂ (V x) = ((‖V x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        rw [sub_mul, add_mul, add_mul, Complex.sub_re, Complex.add_re, Complex.add_re,
          mul_assoc _ (V x), hVconj, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hmid : (2 * (τ : ℂ) * (∑ j : Fin 3, ((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x) *
              starRingEnd ℂ (V x)).re =
            ∑ j : Fin 3, 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcast : 2 * (τ : ℂ) *
              (((dR3 j φ x : ℝ) : ℂ) * dirDeriv e3 j V x * starRingEnd ℂ (V x)) =
              ((2 * τ * dR3 j φ x : ℝ) : ℂ) * (dirDeriv e3 j V x * starRingEnd ℂ (V x)) := by
            push_cast; ring
          rw [hcast, Complex.re_ofReal_mul]
        rw [hmid]
      rw [hsplit_re]
      have ht1 : (R_eff x * starRingEnd ℂ (V x)).re ≤
          (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 + (1 / 2 : ℝ) * ‖V x‖ ^ 2 := by
        have h1 : (R_eff x * starRingEnd ℂ (V x)).re ≤ ‖R_eff x‖ * ‖V x‖ := by
          calc (R_eff x * starRingEnd ℂ (V x)).re
              ≤ ‖R_eff x * starRingEnd ℂ (V x)‖ := Complex.re_le_norm _
            _ = ‖R_eff x‖ * ‖V x‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith only [h1, sq_nonneg (‖R_eff x‖ - ‖V x‖)]
      have ht2 : ∑ j : Fin 3, 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re ≤
          (1 / 4 : ℝ) * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          12 * M_g ^ 2 * τ ^ 2 * ‖V x‖ ^ 2 := by
        rw [Finset.mul_sum]
        have h12 : (12 * M_g ^ 2 * τ ^ 2 * ‖V x‖ ^ 2 : ℝ) =
            ∑ _j : Fin 3, 4 * M_g ^ 2 * τ ^ 2 * ‖V x‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
        rw [h12, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hre_le : |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| ≤
            ‖dirDeriv e3 j V x‖ * ‖V x‖ := by
          calc |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re|
              ≤ ‖dirDeriv e3 j V x * starRingEnd ℂ (V x)‖ := Complex.abs_re_le_norm _
            _ = ‖dirDeriv e3 j V x‖ * ‖V x‖ := by rw [norm_mul, Complex.norm_conj]
        have hgj : |dR3 j φ x| ≤ M_g := hφg x hxC j
        have h1 : 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re ≤
            2 * ‖dirDeriv e3 j V x‖ * (τ * M_g * ‖V x‖) := by
          have ha : 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re ≤
              |2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| := le_abs_self _
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith only [hτ])] at ha
          have hb : 2 * τ * |dR3 j φ x| * |(dirDeriv e3 j V x * starRingEnd ℂ (V x)).re| ≤
              2 * τ * M_g * (‖dirDeriv e3 j V x‖ * ‖V x‖) := by gcongr
          linarith only [ha, hb]
        nlinarith only [h1, sq_nonneg (‖dirDeriv e3 j V x‖ / 2 - 2 * τ * M_g * ‖V x‖)]
      have ht3 : (τ * (∑ j : Fin 3, dR3_2 j j φ x) + τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2)) *
          ‖V x‖ ^ 2 ≤ (M_lap + 3 * M_g ^ 2) * τ ^ 2 * ‖V x‖ ^ 2 := by
        have hlap1 : ∑ j : Fin 3, dR3_2 j j φ x ≤ M_lap :=
          (le_abs_self _).trans (hφlap x hxC)
        have hgrad2 : ∑ j : Fin 3, dR3 j φ x ^ 2 ≤ 3 * M_g ^ 2 := by
          have h3 : (3 * M_g ^ 2 : ℝ) = ∑ _j : Fin 3, M_g ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
          rw [h3]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφg x hxC j) 2
        have hcomb : τ * (∑ j : Fin 3, dR3_2 j j φ x) + τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) ≤
            (M_lap + 3 * M_g ^ 2) * τ ^ 2 := by
          have ha : τ * (∑ j : Fin 3, dR3_2 j j φ x) ≤ M_lap * τ ^ 2 := by
            nlinarith only [hlap1, hMlap, hτ, hτ_le_τ2]
          have hb : τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2) ≤ 3 * M_g ^ 2 * τ ^ 2 :=
            mul_le_mul_of_nonneg_left hgrad2 (sq_nonneg τ) |>.trans_eq (by ring)
          linarith only [ha, hb]
        exact mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
      have ht4 : -(q x * V x * starRingEnd ℂ (V x)).re ≤ M_q * ‖V x‖ ^ 2 := by
        have h1 : -(q x * V x * starRingEnd ℂ (V x)).re ≤
            ‖q x * V x * starRingEnd ℂ (V x)‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        rw [norm_mul, norm_mul, Complex.norm_conj] at h1
        have hqle : ‖q x‖ ≤ M_q := hq_bd x hxC
        have h2 : ‖q x‖ * ‖V x‖ * ‖V x‖ ≤ M_q * ‖V x‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hqle (sq_nonneg _)
        linarith only [h1, h2]
      have htot : (R_eff x * starRingEnd ℂ (V x)).re +
          (∑ j : Fin 3, 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          (τ * (∑ j : Fin 3, dR3_2 j j φ x) + τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2)) * ‖V x‖ ^ 2 -
          (q x * V x * starRingEnd ℂ (V x)).re ≤
          (1 / 4 : ℝ) * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 +
          (1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2 := by
        have h12 : (1 / 2 : ℝ) * ‖V x‖ ^ 2 ≤ (1 / 2 : ℝ) * τ ^ 2 * ‖V x‖ ^ 2 := by
          nlinarith only [hτ2_ge, sq_nonneg ‖V x‖]
        have hmq : M_q * ‖V x‖ ^ 2 ≤ M_q * τ ^ 2 * ‖V x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hτ2_ge, hMq]) (sq_nonneg _)
        calc _ ≤ ((1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 + (1 / 2 : ℝ) * ‖V x‖ ^ 2) +
                ((1 / 4 : ℝ) * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
                  12 * M_g ^ 2 * τ ^ 2 * ‖V x‖ ^ 2) +
                (M_lap + 3 * M_g ^ 2) * τ ^ 2 * ‖V x‖ ^ 2 + M_q * ‖V x‖ ^ 2 := by
              linarith only [ht1, ht2, ht3, ht4]
          _ ≤ ((1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 + (1 / 2 : ℝ) * τ ^ 2 * ‖V x‖ ^ 2) +
                ((1 / 4 : ℝ) * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
                  12 * M_g ^ 2 * τ ^ 2 * ‖V x‖ ^ 2) +
                (M_lap + 3 * M_g ^ 2) * τ ^ 2 * ‖V x‖ ^ 2 + M_q * τ ^ 2 * ‖V x‖ ^ 2 := by
              linarith only [h12, hmq]
          _ = _ := by ring
      calc η x ^ 2 * ((R_eff x * starRingEnd ℂ (V x)).re +
            (∑ j : Fin 3, 2 * τ * dR3 j φ x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
            (τ * (∑ j : Fin 3, dR3_2 j j φ x) + τ ^ 2 * (∑ j : Fin 3, dR3 j φ x ^ 2)) *
              ‖V x‖ ^ 2 -
            (q x * V x * starRingEnd ℂ (V x)).re)
          ≤ η x ^ 2 * ((1 / 4 : ℝ) * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
              (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 +
              (1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htot (sq_nonneg _)
        _ ≤ (1 / 4 : ℝ) * η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
            (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 +
            (1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2 := by
            have ha : η x ^ 2 * ((1 / 2 : ℝ) * ‖R_eff x‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖R_eff x‖ ^ 2 :=
              mul_le_of_le_one_left (by positivity) hη2_le
            have hb : η x ^ 2 * ((1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2) ≤
                (1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2 :=
              mul_le_of_le_one_left (by positivity) hη2_le
            linarith only [ha, hb]
    have h12τ : 12 * M_η ^ 2 * ‖V x‖ ^ 2 ≤ 12 * M_η ^ 2 * τ ^ 2 * ‖V x‖ ^ 2 := by
      have hnn : 0 ≤ 12 * M_η ^ 2 * ‖V x‖ ^ 2 := by positivity
      calc 12 * M_η ^ 2 * ‖V x‖ ^ 2 = 1 * (12 * M_η ^ 2 * ‖V x‖ ^ 2) := (one_mul _).symm
        _ ≤ τ ^ 2 * (12 * M_η ^ 2 * ‖V x‖ ^ 2) := mul_le_mul_of_nonneg_right hτ2_ge hnn
        _ = 12 * M_η ^ 2 * τ ^ 2 * ‖V x‖ ^ 2 := by ring
    have hC_eq : 2 * ((1 / 2 + 15 * M_g ^ 2 + M_lap + M_q) * τ ^ 2 * ‖V x‖ ^ 2) +
        2 * (12 * M_η ^ 2 * τ ^ 2 * ‖V x‖ ^ 2) = C_η * τ ^ 2 * ‖V x‖ ^ 2 := by
      dsimp only [C_η]; ring
    linarith only [hη_cross, hlap_term, h12τ, hC_eq]
  have hsub : boxSetND e3 L ⊆ boxSetND e3 L'' := boxSetND_e3_mono hLL.le
  have hcont_grad : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) :=
    continuous_finsetSum_ksu _ fun j _ =>
      (continuous_dirDeriv e3 j (hV_cd.of_le (by norm_num))).norm.pow 2
  have hcont_Reff : Continuous R_eff := by
    have hlapU_c : Continuous (laplacian U) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 U)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hU
    exact he_neg_cd.continuous.mul (hlapU_c.neg.add (hq.mul hU.continuous))
  have hcont_ibp : Continuous (fun x =>
      η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
        (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
        η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) := by
    have hlapV_c : Continuous (laplacian V) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 V)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hV_cd
    exact (((hη2.continuous.pow 2).mul hcont_grad).add
      (continuous_finsetSum_ksu _ fun j _ =>
        (((continuous_const.mul hη2.continuous).mul
          (continuous_dR3_ksu j (hη2.of_le (by norm_num)))).mul
          (Complex.continuous_re.comp ((continuous_dirDeriv e3 j (hV_cd.of_le (by norm_num))).mul
            (Complex.continuous_conj.comp hV_cd.continuous)))))).add
      ((hη2.continuous.pow 2).mul
        (Complex.continuous_re.comp (hlapV_c.mul (Complex.continuous_conj.comp hV_cd.continuous))))
  have hL_le_L'' : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V x‖ ^ 2 ≤
      ∫ x in boxSetND e3 L'', η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) := by
    have hsum_eq : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V x‖ ^ 2 =
        ∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2 :=
      (integral_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
        integrableOn_box3_R_ksu (L := L) (g := fun x => ‖dirDeriv e3 j V x‖ ^ 2)
          ((continuous_dirDeriv e3 j (hV_cd.of_le (by norm_num))).norm.pow 2)).symm
    rw [hsum_eq]
    have heq_L : ∫ x in boxSetND e3 L, (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) =
        ∫ x in boxSetND e3 L, η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) :=
      setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => by
        rw [hη_one x (boxSetND_subset_closedBox3 L hx), one_pow, one_mul]
    rw [heq_L]
    exact setIntegral_mono_set
      (integrableOn_box3_R_ksu (L := L'')
        (g := fun x => η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2))
        ((hη2.continuous.pow 2).mul hcont_grad))
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have hi1 : IntegrableOn (fun x =>
      2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re)) (boxSetND e3 L'') volume :=
    (integrableOn_box3_R_ksu (L := L'') hcont_ibp).const_mul 2
  have hi2 : IntegrableOn (fun x => C_η * τ ^ 2 * ‖V x‖ ^ 2) (boxSetND e3 L'') volume :=
    (integrableOn_box3_R_ksu (L := L'') (g := fun x => ‖V x‖ ^ 2)
      (hV_cd.continuous.norm.pow 2)).const_mul (C_η * τ ^ 2)
  have hi3 : IntegrableOn (fun x => ‖R_eff x‖ ^ 2) (boxSetND e3 L'') volume :=
    integrableOn_box3_R_ksu (L := L'') (g := fun x => ‖R_eff x‖ ^ 2) (hcont_Reff.norm.pow 2)
  have hi12 : IntegrableOn (fun x =>
      2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) +
        C_η * τ ^ 2 * ‖V x‖ ^ 2) (boxSetND e3 L'') volume := hi1.add hi2
  have hi123 : IntegrableOn (fun x =>
      2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) +
        C_η * τ ^ 2 * ‖V x‖ ^ 2 + ‖R_eff x‖ ^ 2) (boxSetND e3 L'') volume := hi12.add hi3
  have hint_rhs : ∫ x in boxSetND e3 L'',
      (2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
          (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
          η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) +
        C_η * τ ^ 2 * ‖V x‖ ^ 2 + ‖R_eff x‖ ^ 2) =
      C_η * τ ^ 2 * (∫ x in boxSetND e3 L'', ‖V x‖ ^ 2) +
      ∫ x in boxSetND e3 L'', ‖R_eff x‖ ^ 2 := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, hsum_ibp, mul_zero, zero_add]
  calc ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V x‖ ^ 2
      ≤ ∫ x in boxSetND e3 L'', η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) := hL_le_L''
    _ ≤ ∫ x in boxSetND e3 L'',
          (2 * (η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2) +
              (∑ j : Fin 3, 2 * η x * dR3 j η x * (dirDeriv e3 j V x * starRingEnd ℂ (V x)).re) +
              η x ^ 2 * (laplacian V x * starRingEnd ℂ (V x)).re) +
            C_η * τ ^ 2 * ‖V x‖ ^ 2 + ‖R_eff x‖ ^ 2) :=
        setIntegral_mono_on
          (integrableOn_box3_R_ksu (L := L'')
            (g := fun x => η x ^ 2 * (∑ j : Fin 3, ‖dirDeriv e3 j V x‖ ^ 2))
            ((hη2.continuous.pow 2).mul hcont_grad))
          hi123 (measurableSet_boxSetND e3 L'') hpt_cacc
    _ = _ := hint_rhs

end DistributionalRemAndMollify

section KSUCGOQuasimodes

/-- Helper: mollifying a distributional remainder `U = e^{τ φ_σ} r` of `(-Δ + q) U = e^{τ φ_σ} F`
on `openBox3 L'` gives a globally `C^∞` function `U_sm` with arbitrarily small `L²(Q_{L''})`
residual `(-Δ + q) U_sm - e^{τ φ_σ} F` AND arbitrarily small `L²(Q_{L''})` error `U_sm - U`. -/
private theorem ksu_mollified_rem_exists {L'' L' a m σ c₀ τ : ℝ} (hL'' : 0 < L'')
    (hLL' : L'' < L') (hm : 0 < m) (hma : m < a) (_hc₀ : 0 < c₀) (_hτ : 0 < τ)
    {q F r : R3 → ℂ} (hq : Continuous q) (hF : Continuous F) (hr : MemLp r 2 (μBox3 L'))
    (hdist : ∀ ψ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ openBox3 L' →
      ∫ x in boxSetND e3 L',
          (((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * r x) *
            (-laplacian ψ x + q x * ψ x) =
        ∫ x in boxSetND e3 L',
          (((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * F x) * ψ x)
    {ε_res ε_err : ℝ} (hε_res : 0 < ε_res) (hε_err : 0 < ε_err) :
    ∃ U_sm : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U_sm ∧
      (∫ x in boxSetND e3 L'',
        ‖-laplacian U_sm x + q x * U_sm x -
          ((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * F x‖ ^ 2) ≤ ε_res ∧
      (∫ x in boxSetND e3 L'',
        ‖U_sm x - ((Real.exp (τ * ksuPhi hm hma σ (c₀ / τ) x) : ℝ) : ℂ) * r x‖ ^ 2) ≤ ε_err := by
  set φ := ksuPhi hm hma σ (c₀ / τ)
  have hL' : 0 < L' := hL''.trans hLL'
  have hφ_cont : Continuous φ := (contDiff_ksuPhi hm hma σ (c₀ / τ) (n := 1)).continuous
  have he_cont : Continuous (fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hφ_cont))
  let U0 : R3 → ℂ := Set.indicator (boxSetND e3 L') fun x =>
    ((Real.exp (τ * φ x) : ℝ) : ℂ) * r x
  let qU0 : R3 → ℂ := Set.indicator (boxSetND e3 L') fun x =>
    q x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * r x)
  let eF0 : R3 → ℂ := Set.indicator (boxSetND e3 L') fun x =>
    ((Real.exp (τ * φ x) : ℝ) : ℂ) * F x
  have hmem_ind : ∀ {g : R3 → ℂ}, MemLp g 2 (μBox3 L') →
      MemLp (Set.indicator (boxSetND e3 L') g) 2 volume := fun {g} hg => by
    have hsm : AEStronglyMeasurable (Set.indicator (boxSetND e3 L') g) volume :=
      (aestronglyMeasurable_indicator_iff (measurableSet_boxSetND e3 L')).mpr
        hg.aestronglyMeasurable
    have hsq : IntegrableOn (fun x => ‖g x‖ ^ 2) (boxSetND e3 L') volume :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hind_sq : Integrable (fun x => ‖Set.indicator (boxSetND e3 L') g x‖ ^ 2) volume := by
      have heq : (fun x => ‖Set.indicator (boxSetND e3 L') g x‖ ^ 2) =
          Set.indicator (boxSetND e3 L') (fun x => ‖g x‖ ^ 2) := funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L' <;> simp [hx]
      rw [heq]
      exact hsq.integrable_indicator (measurableSet_boxSetND e3 L')
    exact (memLp_two_iff_integrable_sq_norm hsm).mpr hind_sq
  obtain ⟨M_e, hMe⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn he_cont.continuousOn
  obtain ⟨M_q, hMq⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn hq.continuousOn
  have hU_mem_box : MemLp (fun x => ((Real.exp (τ * φ x) : ℝ) : ℂ) * r x) 2 (μBox3 L') := by
    have hsm := he_cont.aestronglyMeasurable.mul hr.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
    have hr2 := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
    refine (hr2.const_mul (M_e ^ 2)).mono' (hsm.norm.pow 2) ?_
    refine (ae_restrict_mem (measurableSet_boxSetND e3 L')).mono fun x hx => ?_
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hMe x (boxSetND_subset_closedBox3 L' hx)) 2) (sq_nonneg _)
  have hqU_mem_box : MemLp
      (fun x => q x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * r x)) 2 (μBox3 L') := by
    have hsm := hq.aestronglyMeasurable.mul hU_mem_box.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
    have hU2 := (memLp_two_iff_integrable_sq_norm hU_mem_box.aestronglyMeasurable).mp hU_mem_box
    refine (hU2.const_mul (M_q ^ 2)).mono' (hsm.norm.pow 2) ?_
    refine (ae_restrict_mem (measurableSet_boxSetND e3 L')).mono fun x hx => ?_
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnm : ‖q x * (((Real.exp (τ * φ x) : ℝ) : ℂ) * r x)‖ ^ 2 =
        ‖q x‖ ^ 2 * ‖((Real.exp (τ * φ x) : ℝ) : ℂ) * r x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    rw [hnm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hMq x (boxSetND_subset_closedBox3 L' hx)) 2) (sq_nonneg _)
  have hU0_mem : MemLp U0 2 volume := hmem_ind hU_mem_box
  have hqU0_mem : MemLp qU0 2 volume := hmem_ind hqU_mem_box
  have heF0_mem : MemLp eF0 2 volume := hmem_ind (memLp_two_μBox3_of_continuous L' (he_cont.mul hF))
  set ε_U : ℝ := min ε_err (ε_res / (9 * (M_q ^ 2 + 1)))
  have hεU_pos : 0 < ε_U := lt_min hε_err (by positivity)
  obtain ⟨δ₁, hδ₁, happrox_U⟩ := exists_mollify_L2_sub_le hU0_mem hεU_pos
  obtain ⟨δ₂, hδ₂, happrox_qU⟩ :=
    exists_mollify_L2_sub_le hqU0_mem (show 0 < ε_res / 9 by positivity)
  obtain ⟨δ₃, hδ₃, happrox_eF⟩ :=
    exists_mollify_L2_sub_le heF0_mem (show 0 < ε_res / 9 by positivity)
  set δ_geom : ℝ := (L' - L'') / 4
  have hδg_pos : 0 < δ_geom := by dsimp only [δ_geom]; linarith
  set r_out : ℝ := min (min δ₁ δ₂) (min δ₃ δ_geom)
  have hr_out_pos : 0 < r_out := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδg_pos)
  let φ_b : ContDiffBump (0 : R3) := ⟨r_out / 2, r_out, by positivity, by linarith⟩
  let U_sm : R3 → ℂ := mollify φ_b U0
  have hU_sm_cd : ContDiff ℝ (⊤ : ℕ∞) U_sm :=
    contDiff_mollify φ_b (hU0_mem.locallyIntegrable (by norm_num))
  have hsub : boxSetND e3 L'' ⊆ boxSetND e3 L' := boxSetND_e3_mono hLL'.le
  have hlap_pt : ∀ x ∈ boxSetND e3 L'',
      -laplacian U_sm x = mollify φ_b eF0 x - mollify φ_b qU0 x := by
    intro x hx
    have hsupp_mt : tsupport (mollifyTest φ_b x) ⊆ openBox3 L' := by
      intro y hy
      have hball := tsupport_mollifyTest_subset φ_b x hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hball
      intro k
      have hk_x := mem_boxSetND_e3_iff.mp hx k
      have hcoord : |y k - x k| ≤ φ_b.rOut :=
        (PiLp.norm_apply_le (y - x) k).trans hball
      have hr_le : φ_b.rOut ≤ δ_geom := (min_le_right _ _).trans (min_le_right _ _)
      have hxk_abs : |x k| ≤ L'' / 2 := abs_le.mpr ⟨by linarith only [hk_x.1], hk_x.2⟩
      have htri : |y k| ≤ |y k - x k| + |x k| := by
        simpa [sub_add_cancel] using abs_add_le (y k - x k) (x k)
      dsimp only [δ_geom] at hr_le
      linarith
    have hdist_mt := hdist (mollifyTest φ_b x) (contDiff_mollifyTest φ_b x)
      (hasCompactSupport_mollifyTest φ_b x) hsupp_mt
    have h1 : -laplacian U_sm x = ∫ y in boxSetND e3 L',
        (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y) * (-laplacian (mollifyTest φ_b x) y) := by
      rw [laplacian_mollify_eq_integral_laplacian_mollifyTest φ_b
        (hU0_mem.locallyIntegrable (by norm_num)) x, ← integral_neg]
      have heq_ind : (fun y => -(U0 y * laplacian (mollifyTest φ_b x) y)) =
          Set.indicator (boxSetND e3 L') (fun y =>
            (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y) * (-laplacian (mollifyTest φ_b x) y)) :=
        funext fun y => by by_cases hy : y ∈ boxSetND e3 L' <;> simp [U0, hy]
      rw [heq_ind, integral_indicator (measurableSet_boxSetND e3 L')]
    have hmoll_eq : ∀ {g : R3 → ℂ},
        mollify φ_b (Set.indicator (boxSetND e3 L') g) x =
          ∫ y in boxSetND e3 L', g y * mollifyTest φ_b x y := fun {g} => by
      unfold mollify; rw [convolution_eq_swap]
      have heq_ind : (fun y => lsmul ℝ ℝ (φ_b.normed volume (x - y))
            (Set.indicator (boxSetND e3 L') g y)) =
          Set.indicator (boxSetND e3 L') (fun y => g y * mollifyTest φ_b x y) := funext fun y => by
        by_cases hy : y ∈ boxSetND e3 L'
        · simp [mollifyTest, hy, Complex.real_smul, mul_comm]
        · simp [hy]
      rw [heq_ind, integral_indicator (measurableSet_boxSetND e3 L')]
    rw [h1, hmoll_eq, hmoll_eq]
    have hint_lap : IntegrableOn (fun y =>
        (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y) * (-laplacian (mollifyTest φ_b x) y))
        (boxSetND e3 L') volume := by
      have hlap_c : Continuous (laplacian (mollifyTest φ_b x)) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 _)]
        exact continuous_finsetSum_ksu _ fun j _ =>
          continuous_dirDeriv2 e3 j ((contDiff_mollifyTest φ_b x).of_le (by simp))
      obtain ⟨C, hC⟩ :=
        (isCompact_closedBox3 L').exists_bound_of_continuousOn hlap_c.neg.continuousOn
      have hU_int : IntegrableOn (fun y => ((Real.exp (τ * φ y) : ℝ) : ℂ) * r y)
          (boxSetND e3 L') volume := hU_mem_box.integrable one_le_two
      refine (hU_int.norm.const_mul C).mono'
        (hU_mem_box.aestronglyMeasurable.mul hlap_c.neg.aestronglyMeasurable) ?_
      refine (ae_restrict_mem (measurableSet_boxSetND e3 L')).mono fun y hy => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC y (boxSetND_subset_closedBox3 L' hy)) (norm_nonneg _)
    have hint_q : IntegrableOn (fun y =>
        (q y * (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y)) * mollifyTest φ_b x y)
        (boxSetND e3 L') volume := by
      have hmt_c : Continuous (mollifyTest φ_b x) := (contDiff_mollifyTest φ_b x).continuous
      obtain ⟨C, hC⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn hmt_c.continuousOn
      have hqU_int : IntegrableOn (fun y => q y * (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y))
          (boxSetND e3 L') volume := hqU_mem_box.integrable one_le_two
      refine (hqU_int.norm.const_mul C).mono'
        (hqU_mem_box.aestronglyMeasurable.mul hmt_c.aestronglyMeasurable) ?_
      refine (ae_restrict_mem (measurableSet_boxSetND e3 L')).mono fun y hy => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC y (boxSetND_subset_closedBox3 L' hy)) (norm_nonneg _)
    have hcomb : (∫ y in boxSetND e3 L',
        (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y) * (-laplacian (mollifyTest φ_b x) y)) +
      (∫ y in boxSetND e3 L',
        (q y * (((Real.exp (τ * φ y) : ℝ) : ℂ) * r y)) * mollifyTest φ_b x y) =
      ∫ y in boxSetND e3 L',
        (((Real.exp (τ * φ y) : ℝ) : ℂ) * F y) * mollifyTest φ_b x y := by
      rw [← integral_add hint_lap hint_q]
      convert hdist_mt using 2
      funext y; ring
    exact eq_sub_of_add_eq hcomb
  have h1_full := happrox_U φ_b ((min_le_left _ _).trans (min_le_left _ _))
  have h2_full := happrox_qU φ_b ((min_le_left _ _).trans (min_le_right _ _))
  have h3_full := happrox_eF φ_b ((min_le_right _ _).trans (min_le_left _ _))
  have hset_le : ∀ {g : R3 → ℂ}, MemLp g 2 volume →
      ∫ x in boxSetND e3 L'', ‖mollify φ_b g x - g x‖ ^ 2 ≤
        ∫ x, ‖mollify φ_b g x - g x‖ ^ 2 := fun {g} hg => by
    have hm_int := (mollify_L2_le_L2 φ_b hg).1
    have hg_int := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hdiff_int : Integrable (fun x => ‖mollify φ_b g x - g x‖ ^ 2) volume := by
      have hm_c : Continuous (mollify φ_b g) :=
        (contDiff_mollify φ_b (hg.locallyIntegrable (by norm_num)) (n := 1)).continuous
      refine ((hm_int.const_mul 2).add (hg_int.const_mul 2)).mono'
        ((hm_c.aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2)
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) (norm_sub_le _ _)
    exact setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hU_err_box : ∫ x in boxSetND e3 L'',
      ‖U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * r x‖ ^ 2 ≤ ε_U := by
    have heq : ∫ x in boxSetND e3 L'', ‖U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * r x‖ ^ 2 =
        ∫ x in boxSetND e3 L'', ‖mollify φ_b U0 x - U0 x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND e3 L'') fun x hx => by
        simp [U_sm, U0, hsub hx]
    rw [heq]
    exact (hset_le hU0_mem).trans h1_full
  refine ⟨U_sm, hU_sm_cd, ?_, hU_err_box.trans (min_le_left _ _)⟩
  have hpt_res : ∀ x ∈ boxSetND e3 L'',
      ‖-laplacian U_sm x + q x * U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * F x‖ ^ 2 ≤
        3 * ‖mollify φ_b eF0 x - eF0 x‖ ^ 2 +
        3 * ‖mollify φ_b qU0 x - qU0 x‖ ^ 2 +
        3 * M_q ^ 2 * ‖mollify φ_b U0 x - U0 x‖ ^ 2 := by
    intro x hx
    have hx' : x ∈ boxSetND e3 L' := hsub hx
    have hsplit : -laplacian U_sm x + q x * U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * F x =
        (mollify φ_b eF0 x - eF0 x) - (mollify φ_b qU0 x - qU0 x) +
        q x * (mollify φ_b U0 x - U0 x) := by
      rw [hlap_pt x hx]
      simp only [eF0, qU0, U0, U_sm, Set.indicator_of_mem hx']
      ring
    rw [hsplit]
    have hqle : ‖q x‖ ≤ M_q := hMq x (boxSetND_subset_closedBox3 L' hx')
    have htri : ‖(mollify φ_b eF0 x - eF0 x) - (mollify φ_b qU0 x - qU0 x) +
        q x * (mollify φ_b U0 x - U0 x)‖ ≤
        ‖mollify φ_b eF0 x - eF0 x‖ + ‖mollify φ_b qU0 x - qU0 x‖ +
        M_q * ‖mollify φ_b U0 x - U0 x‖ := by
      calc ‖(mollify φ_b eF0 x - eF0 x) - (mollify φ_b qU0 x - qU0 x) +
              q x * (mollify φ_b U0 x - U0 x)‖
          ≤ ‖(mollify φ_b eF0 x - eF0 x) - (mollify φ_b qU0 x - qU0 x)‖ +
              ‖q x * (mollify φ_b U0 x - U0 x)‖ := norm_add_le _ _
        _ ≤ (‖mollify φ_b eF0 x - eF0 x‖ + ‖mollify φ_b qU0 x - qU0 x‖) +
              M_q * ‖mollify φ_b U0 x - U0 x‖ := by
            gcongr
            · exact norm_sub_le _ _
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hqle (norm_nonneg _)
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
      fun a b c => by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc _ ≤ (‖mollify φ_b eF0 x - eF0 x‖ + ‖mollify φ_b qU0 x - qU0 x‖ +
              M_q * ‖mollify φ_b U0 x - U0 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * ‖mollify φ_b eF0 x - eF0 x‖ ^ 2 + 3 * ‖mollify φ_b qU0 x - qU0 x‖ ^ 2 +
            3 * (M_q * ‖mollify φ_b U0 x - U0 x‖) ^ 2 := hsq3 _ _ _
      _ = _ := by ring
  have hint_diff_on : ∀ {g : R3 → ℂ}, MemLp g 2 volume →
      IntegrableOn (fun x => ‖mollify φ_b g x - g x‖ ^ 2) (boxSetND e3 L'') volume :=
    fun {g} hg => by
      have hm_int := (mollify_L2_le_L2 φ_b hg).1
      have hg_int := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
      have hm_c : Continuous (mollify φ_b g) :=
        (contDiff_mollify φ_b (hg.locallyIntegrable (by norm_num)) (n := 1)).continuous
      refine (((hm_int.const_mul 2).add (hg_int.const_mul 2)).mono'
        ((hm_c.aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2)
        (Filter.Eventually.of_forall fun x => ?_)).integrableOn
      dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) (norm_sub_le _ _)
  have hcont_lhs : Continuous (fun x =>
      ‖-laplacian U_sm x + q x * U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * F x‖ ^ 2) := by
    have hlap_c : Continuous (laplacian U_sm) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 U_sm)]
      exact continuous_finsetSum_ksu _ fun j _ =>
        continuous_dirDeriv2 e3 j (hU_sm_cd.of_le (by simp))
    exact (((hlap_c.neg.add (hq.mul hU_sm_cd.continuous)).sub (he_cont.mul hF)).norm.pow 2)
  have hi_eF := (hint_diff_on heF0_mem).const_mul 3
  have hi_qU := (hint_diff_on hqU0_mem).const_mul 3
  have hi_U := (hint_diff_on hU0_mem).const_mul (3 * M_q ^ 2)
  have hi_12 : IntegrableOn (fun x =>
      3 * ‖mollify φ_b eF0 x - eF0 x‖ ^ 2 + 3 * ‖mollify φ_b qU0 x - qU0 x‖ ^ 2)
      (boxSetND e3 L'') volume := hi_eF.add hi_qU
  have hi_123 : IntegrableOn (fun x =>
      3 * ‖mollify φ_b eF0 x - eF0 x‖ ^ 2 + 3 * ‖mollify φ_b qU0 x - qU0 x‖ ^ 2 +
        3 * M_q ^ 2 * ‖mollify φ_b U0 x - U0 x‖ ^ 2)
      (boxSetND e3 L'') volume := hi_12.add hi_U
  calc ∫ x in boxSetND e3 L'',
        ‖-laplacian U_sm x + q x * U_sm x - ((Real.exp (τ * φ x) : ℝ) : ℂ) * F x‖ ^ 2
      ≤ ∫ x in boxSetND e3 L'',
          (3 * ‖mollify φ_b eF0 x - eF0 x‖ ^ 2 +
            3 * ‖mollify φ_b qU0 x - qU0 x‖ ^ 2 +
            3 * M_q ^ 2 * ‖mollify φ_b U0 x - U0 x‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_box3_R_ksu hcont_lhs)
          hi_123 (measurableSet_boxSetND e3 L'') hpt_res
    _ = 3 * (∫ x in boxSetND e3 L'', ‖mollify φ_b eF0 x - eF0 x‖ ^ 2) +
        3 * (∫ x in boxSetND e3 L'', ‖mollify φ_b qU0 x - qU0 x‖ ^ 2) +
        3 * M_q ^ 2 * (∫ x in boxSetND e3 L'', ‖mollify φ_b U0 x - U0 x‖ ^ 2) := by
        rw [integral_add hi_12 hi_U, integral_add hi_eF hi_qU,
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (ε_res / 9) + 3 * (ε_res / 9) + 3 * M_q ^ 2 * ε_U := by
        have ha := (hset_le heF0_mem).trans h3_full
        have hb := (hset_le hqU0_mem).trans h2_full
        have hc := (hset_le hU0_mem).trans h1_full
        nlinarith [sq_nonneg M_q]
    _ ≤ ε_res := by
        have hU_le : ε_U ≤ ε_res / (9 * (M_q ^ 2 + 1)) := min_le_right _ _
        have h1 : M_q ^ 2 / (M_q ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hfrac : 3 * M_q ^ 2 * ε_U ≤ ε_res / 3 := by
          calc 3 * M_q ^ 2 * ε_U
              ≤ 3 * M_q ^ 2 * (ε_res / (9 * (M_q ^ 2 + 1))) :=
                mul_le_mul_of_nonneg_left hU_le (by positivity)
            _ = (M_q ^ 2 / (M_q ^ 2 + 1)) * (ε_res / 3) := by field_simp; ring
            _ ≤ 1 * (ε_res / 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ε_res / 3 := one_mul _
        linarith

/-- **Forward Spherical KSU CGO Quasimode (`σ = +1`):**
Produces uniform `τ₀ ≥ 1`, `C₁ > 0` (independent of `τ, η`) such that for every `τ ≥ τ₀` and
`η > 0`, there is a `C^∞` remainder `U₁` whose sum `u₁ = ksuLead1 + U₁` satisfies:
1. `∫_{Q_L} ‖-Δ u₁ + q₁ u₁‖² ≤ η`,
2. `∫_{Q_L} ‖e^{-τ ln r} U₁‖² ≤ C₁ / τ²`. -/
theorem ksu_cgo_forward_quasimode_exists {L L' a m c₀ c s ξ : ℝ} (n : ℕ)
    (hL : 0 < L) (hLL' : L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hcs : c ^ 2 + s ^ 2 = 1) {q₁ : R3 → ℂ} (hq₁ : Continuous q₁) :
    ∃ τ₀ ≥ (1 : ℝ), ∃ C₁ > 0, ∀ {τ η : ℝ}, τ₀ ≤ τ → 0 < η →
      ∃ U₁ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U₁ ∧
        let u₁ : R3 → ℂ := fun x => ksuLead1 hm hma c s ξ n τ x + U₁ x
        (∫ x in boxSetND e3 L, ‖-laplacian u₁ x + q₁ x * u₁ x‖ ^ 2) ≤ η ∧
        (∫ x in boxSetND e3 L,
          ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) ≤ C₁ / τ ^ 2 := by
  have hL' : 0 < L' := hL.trans hLL'
  obtain ⟨M_r, hMr⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (contDiff_ksuR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (contDiff_ksuLogR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_q, hMq⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn hq₁.continuousOn
  set R_max : ℝ := max M_r 1
  set T_max : ℝ := max M_t 0
  set Mq_nn : ℝ := max M_q 0
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTmax_nn : 0 ≤ T_max := le_max_right _ _
  have hMq_nn : 0 ≤ Mq_nn := le_max_right _ _
  have hR_le : ∀ x ∈ closedBox3 L', ksuR hm hma x ≤ R_max := fun x hx => by
    have h1 := hMr x hx
    rw [Real.norm_of_nonneg (ksuR_pos hm hma x).le] at h1
    exact h1.trans (le_max_left _ _)
  have hT_le : ∀ x ∈ closedBox3 L', |ksuLogR hm hma x| ≤ T_max := fun x hx => by
    have h1 := hMt x hx; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  have hQ_le : ∀ x ∈ closedBox3 L', ‖q₁ x‖ ≤ Mq_nn := fun x hx =>
    (hMq x hx).trans (le_max_left _ _)
  let A₁ : R3 → ℂ := fun x => ((ksuW0 hm hma c s x : ℝ) : ℂ) * ksuH hm hma c s ξ x
  have hA₁_cd : ContDiff ℝ 2 A₁ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)).mul (contDiff_ksuH hm hma c s ξ)
  let G₁ : R3 → ℂ := fun x => ksuZ hm hma c s x ^ n * (-laplacian A₁ x + q₁ x * A₁ x)
  have hG₁_cont : Continuous G₁ := by
    have hlapA : Continuous (laplacian A₁) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 A₁)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hA₁_cd
    exact ((contDiff_ksuZ hm hma c s (n := 1)).continuous.pow n).mul
      (hlapA.neg.add (hq₁.mul hA₁_cd.continuous))
  set I_G₁ : ℝ := ∫ x in boxSetND e3 L', ‖G₁ x‖ ^ 2
  have hIG₁_nn : 0 ≤ I_G₁ :=
    setIntegral_nonneg (measurableSet_boxSetND e3 L') fun _ _ => sq_nonneg _
  set τ₀ : ℝ := max 1 (max (2 * c₀ * T_max + 1) (2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ + 1))
  set C₁ : ℝ := 2 + 2 * Real.exp (c₀ * T_max ^ 2) * (4 * R_max ^ 4 / c₀) * I_G₁
  refine ⟨τ₀, le_max_left _ _, C₁, by positivity, fun {τ η} hτ hη => ?_⟩
  have hτ_ge1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hτ_t : 2 * c₀ * T_max < τ := by
    have h1 : 2 * c₀ * T_max + 1 ≤ τ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hτ
    linarith
  have hτ_q : 4 * Mq_nn ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 := by
    have h1 : 2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ ≤ τ := by
      have h2 : 2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hτ
      linarith
    have h2 : 2 * Mq_nn * R_max ^ 2 ≤ Real.sqrt c₀ * τ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc₀)] at h1
      linarith only [h1]
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₀.le] at h3
    linarith only [h3]
  have hφ_bd : ∀ x ∈ closedBox3 L', (1 / 4 : ℝ) ≤ ksuPhiDeriv hm hma 1 (c₀ / τ) x ^ 2 := by
    intro x hx
    unfold ksuPhiDeriv
    have htx : |ksuLogR hm hma x| ≤ T_max := hT_le x hx
    have hsmall : (c₀ / τ) * |ksuLogR hm hma x| ≤ 1 / 2 := by
      calc (c₀ / τ) * |ksuLogR hm hma x|
          ≤ (c₀ / τ) * T_max := mul_le_mul_of_nonneg_left htx (by positivity)
        _ = (c₀ * T_max) / τ := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hτ_pos]; linarith
    have hge : 1 / 2 ≤ 1 + c₀ / τ * ksuLogR hm hma x := by
      have h1 := neg_abs_le (ksuLogR hm hma x)
      have h2 : -(c₀ / τ * |ksuLogR hm hma x|) ≤ c₀ / τ * ksuLogR hm hma x := by
        nlinarith [div_pos hc₀ hτ_pos]
      linarith
    nlinarith
  let F₁ : R3 → ℂ := fun x =>
    -((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) * G₁ x
  have hF₁_cont : Continuous F₁ :=
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((contDiff_ksuLogR hm hma (n := 1)).continuous.pow 2)))).neg).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_ksuPsi hm hma c s (n := 1)).continuous)))).mul
      hG₁_cont
  have hF₁_norm : ∀ x : R3, ‖F₁ x‖ ≤ ‖G₁ x‖ := fun x => by
    dsimp only [F₁]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hrot : ‖Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ))‖ = 1 := by
      have h1 : -Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ) =
          ((-(τ * ksuPsi hm hma c s x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    have hexp_le : Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (ksuLogR hm hma x)]
    rw [hrot, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  have hF₁_L2 : ∫ x in boxSetND e3 L', ‖F₁ x‖ ^ 2 ≤ I_G₁ :=
    setIntegral_mono_on (integrableOn_box3_R_ksu (hF₁_cont.norm.pow 2))
      (integrableOn_box3_R_ksu (hG₁_cont.norm.pow 2)) (measurableSet_boxSetND e3 L') fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hF₁_norm x) 2
  obtain ⟨r₁, hr₁_mem, hr₁_L2, hr₁_dist⟩ := ksu_cgo_distributional_rem_exists hL' hm hmL' hma hc₀
    hτ_pos hRmax_pos hR_le hφ_bd hτ_q hq₁ (fun x hx => hQ_le x (boxSetND_subset_closedBox3 L' hx))
    hF₁_cont
  set ε_err : ℝ := Real.exp (-2 * τ * T_max) / τ ^ 2
  obtain ⟨U₁, hU₁_cd, hU₁_res, hU₁_err⟩ := ksu_mollified_rem_exists hL hLL' hm hma hc₀ hτ_pos hq₁
    hF₁_cont hr₁_mem hr₁_dist hη (show 0 < ε_err by positivity)
  refine ⟨U₁, hU₁_cd, ?_, ?_⟩
  · dsimp only
    have hsub : boxSetND e3 L ⊆ boxSetND e3 L' := boxSetND_e3_mono hLL'.le
    have heq_res : ∫ x in boxSetND e3 L,
        ‖-laplacian (fun z => ksuLead1 hm hma c s ξ n τ z + U₁ z) x +
          q₁ x * (ksuLead1 hm hma c s ξ n τ x + U₁ x)‖ ^ 2 =
        ∫ x in boxSetND e3 L,
          ‖-laplacian U₁ x + q₁ x * U₁ x -
            ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * F₁ x‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
      have hx0 : |x 0| < m := by
        have hk := mem_closedBox3_coord (boxSetND_subset_closedBox3 L' (hsub hx)) 0
        exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [hk.1], hk.2⟩) hmL'
      have hlap_add : laplacian (fun z => ksuLead1 hm hma c s ξ n τ z + U₁ z) x =
          laplacian (ksuLead1 hm hma c s ξ n τ) x + laplacian U₁ x := by
        rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
          laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ContDiff ℝ 2 (ksuLead1 hm hma c s ξ n τ) := contDiff_ksuLead1 hm hma c s ξ n τ
        have h2 : ContDiff ℝ 2 U₁ := hU₁_cd.of_le (by simp)
        rw [← dirDeriv_dirDeriv_ksu j (h1.add h2) x, ← dirDeriv_dirDeriv_ksu j h1 x,
          ← dirDeriv_dirDeriv_ksu j h2 x]
        have hf : dirDeriv e3 j (fun z => ksuLead1 hm hma c s ξ n τ z + U₁ z) =
            fun z => dirDeriv e3 j (ksuLead1 hm hma c s ξ n τ) z + dirDeriv e3 j U₁ z :=
          funext fun z => dirDeriv_add_ksu j (h1.differentiable (by norm_num) z)
            (h2.differentiable (by norm_num) z)
        rw [hf]
        exact dirDeriv_add_ksu j ((contDiff_dirDeriv_ksu j h1).differentiable one_ne_zero x)
          ((contDiff_dirDeriv_ksu j h2).differentiable one_ne_zero x)
      have hlead_eq : -laplacian (ksuLead1 hm hma c s ξ n τ) x +
          q₁ x * ksuLead1 hm hma c s ξ n τ x =
          -(((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * F₁ x) := by
        rw [laplacian_ksuLead1_eq hm hma hcs ξ n τ hx0]
        unfold ksuLead1 ksuPhi
        dsimp only [F₁, G₁, A₁]
        have hexp_z : Complex.exp ((τ : ℂ) * ksuZ hm hma c s x) =
            ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) := by
          unfold ksuZ
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hexp_p : ((Real.exp (τ * (1 * ksuLogR hm hma x +
              c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) =
            ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; field_simp [hτ_pos.ne']; ring
        rw [hexp_z]
        calc -(((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) *
              ksuZ hm hma c s x ^ n * laplacian A₁ x) +
              q₁ x * (A₁ x * (((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) *
                ksuZ hm hma c s x ^ n))
            = ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) *
                (ksuZ hm hma c s x ^ n * (-laplacian A₁ x + q₁ x * A₁ x)) := by ring
          _ = _ := by rw [← hexp_p]; ring
      rw [hlap_add]
      have hcomb : -(laplacian (ksuLead1 hm hma c s ξ n τ) x + laplacian U₁ x) +
          q₁ x * (ksuLead1 hm hma c s ξ n τ x + U₁ x) =
          (-laplacian (ksuLead1 hm hma c s ξ n τ) x + q₁ x * ksuLead1 hm hma c s ξ n τ x) +
          (-laplacian U₁ x + q₁ x * U₁ x) := by ring
      rw [hcomb, hlead_eq]
      congr 2; ring
    rw [heq_res]
    exact hU₁_res
  · have hsub : boxSetND e3 L ⊆ boxSetND e3 L' := boxSetND_e3_mono hLL'.le
    have hpt : ∀ x ∈ boxSetND e3 L,
        ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2 ≤
          2 * Real.exp (2 * τ * T_max) *
            ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2 +
          2 * Real.exp (c₀ * T_max ^ 2) * ‖r₁ x‖ ^ 2 := by
      intro x hx
      have hxC : x ∈ closedBox3 L' := boxSetND_subset_closedBox3 L' (hsub hx)
      have htx : |ksuLogR hm hma x| ≤ T_max := hT_le x hxC
      have hsplit : ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x =
          ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            (U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x) +
          ((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * r₁ x := by
        have hc : ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) =
            ((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) := by
          unfold ksuPhi; rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; field_simp [hτ_pos.ne']; ring
        rw [mul_sub, ← mul_assoc, hc]; ring
      rw [hsplit]
      have htri : ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            (U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x) +
            ((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * r₁ x‖ ^ 2 ≤
          2 * ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            (U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x)‖ ^ 2 +
          2 * ‖((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * r₁ x‖ ^ 2 := by
        have h1 := norm_add_le
          (((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            (U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x))
          (((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * r₁ x)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
            (U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x)‖ -
          ‖((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * r₁ x‖)]
      have he1 : ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp (2 * τ * T_max) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 := neg_le_abs (ksuLogR hm hma x)
        push_cast; nlinarith
      have he2 : ‖((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ)‖ ^ 2 ≤
          Real.exp (c₀ * T_max ^ 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hsq : ksuLogR hm hma x ^ 2 ≤ T_max ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
        push_cast; nlinarith
      calc _ ≤ _ := htri
        _ = 2 * ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ)‖ ^ 2 *
              ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2 +
            2 * ‖((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ)‖ ^ 2 * ‖r₁ x‖ ^ 2 := by
            rw [norm_mul, mul_pow, norm_mul, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hr₁_sq_int : IntegrableOn (fun x => ‖r₁ x‖ ^ 2) (boxSetND e3 L') volume :=
      (memLp_two_iff_integrable_sq_norm hr₁_mem.aestronglyMeasurable).mp hr₁_mem
    have hr₁_sq_L : IntegrableOn (fun x => ‖r₁ x‖ ^ 2) (boxSetND e3 L) volume :=
      hr₁_sq_int.mono_set hsub
    have herr_sq_L : IntegrableOn (fun x =>
        ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2)
        (boxSetND e3 L) volume := by
      have he_c : Continuous (fun x => ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuPhi hm hma 1 (c₀ / τ) (n := 1)).continuous))
      obtain ⟨Me, hMe⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn he_c.continuousOn
      have hU_sq := integrableOn_box3_R_ksu (L := L) (hU₁_cd.continuous.norm.pow 2)
      refine ((hU_sq.const_mul 2).add (hr₁_sq_L.const_mul (2 * Me ^ 2))).mono'
        (((hU₁_cd.continuous.aestronglyMeasurable.sub
          (he_c.aestronglyMeasurable.mul (hr₁_mem.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsub le_rfl)))).norm).pow 2) ?_
      refine (ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ≤
          ‖U₁ x‖ + Me * ‖r₁ x‖ := by
        calc _ ≤ ‖U₁ x‖ + ‖((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ :=
              norm_sub_le _ _
          _ ≤ ‖U₁ x‖ + Me * ‖r₁ x‖ := by
              gcongr; rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hMe x (boxSetND_subset_closedBox3 L' (hsub hx)))
                (norm_nonneg _)
      dsimp only [Pi.add_apply, Pi.pow_apply]
      calc ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2
          ≤ 2 * ‖U₁ x‖ ^ 2 + 2 * (Me * ‖r₁ x‖) ^ 2 :=
            sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
        _ = 2 * ‖U₁ x‖ ^ 2 + 2 * Me ^ 2 * ‖r₁ x‖ ^ 2 := by ring
    have hlhs_int : IntegrableOn (fun x =>
        ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) (boxSetND e3 L) volume :=
      integrableOn_box3_R_ksu (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
        hU₁_cd.continuous).norm.pow 2)
    have hr₁_L_le : ∫ x in boxSetND e3 L, ‖r₁ x‖ ^ 2 ≤ ∫ x in boxSetND e3 L', ‖r₁ x‖ ^ 2 :=
      setIntegral_mono_set hr₁_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    have hi_rhs : IntegrableOn (fun x =>
        2 * Real.exp (2 * τ * T_max) *
          ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2 +
        2 * Real.exp (c₀ * T_max ^ 2) * ‖r₁ x‖ ^ 2) (boxSetND e3 L) volume :=
      (herr_sq_L.const_mul _).add (hr₁_sq_L.const_mul _)
    calc ∫ x in boxSetND e3 L, ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L,
            (2 * Real.exp (2 * τ * T_max) *
              ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2 +
            2 * Real.exp (c₀ * T_max ^ 2) * ‖r₁ x‖ ^ 2) :=
          setIntegral_mono_on hlhs_int hi_rhs (measurableSet_boxSetND e3 L) hpt
      _ = 2 * Real.exp (2 * τ * T_max) * (∫ x in boxSetND e3 L,
              ‖U₁ x - ((Real.exp (τ * ksuPhi hm hma 1 (c₀ / τ) x) : ℝ) : ℂ) * r₁ x‖ ^ 2) +
          2 * Real.exp (c₀ * T_max ^ 2) * (∫ x in boxSetND e3 L, ‖r₁ x‖ ^ 2) := by
          rw [integral_add (herr_sq_L.const_mul _) (hr₁_sq_L.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * Real.exp (2 * τ * T_max) * ε_err +
          2 * Real.exp (c₀ * T_max ^ 2) *
            ((4 * R_max ^ 4 / (c₀ * τ ^ 2)) * I_G₁) := by
          have hr_tot : ∫ x in boxSetND e3 L, ‖r₁ x‖ ^ 2 ≤
              (4 * R_max ^ 4 / (c₀ * τ ^ 2)) * I_G₁ :=
            hr₁_L_le.trans (hr₁_L2.trans (mul_le_mul_of_nonneg_left hF₁_L2 (by positivity)))
          gcongr
      _ = C₁ / τ ^ 2 := by
          dsimp only [ε_err, C₁]
          have hcancel : Real.exp (2 * τ * T_max) * Real.exp (-2 * τ * T_max) = 1 := by
            rw [← Real.exp_add]; have h0 : 2 * τ * T_max + -2 * τ * T_max = 0 := by ring
            rw [h0, Real.exp_zero]
          have h1 : 2 * Real.exp (2 * τ * T_max) * (Real.exp (-2 * τ * T_max) / τ ^ 2) =
              2 / τ ^ 2 := by
            calc 2 * Real.exp (2 * τ * T_max) * (Real.exp (-2 * τ * T_max) / τ ^ 2)
                = 2 * (Real.exp (2 * τ * T_max) * Real.exp (-2 * τ * T_max)) / τ ^ 2 := by ring
              _ = 2 / τ ^ 2 := by rw [hcancel]; ring
          rw [h1]; ring

/-- Sum of weighted `L²` boundary traces on the 5 unmeasured faces of `Q_L` with weight
`e^{-2 τ φ_-}`, pairing directly against `unmeasuredFiveFacesWeightedSq` (`e^{+2 τ φ_-}`). -/
def fiveUnmeasuredFacesDualSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L c₀ τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 0 (-L / 2) y)) *
      ‖u (boxPoint e3 0 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 1 (L / 2) y)) *
      ‖u (boxPoint e3 1 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 1 (-L / 2) y)) *
      ‖u (boxPoint e3 1 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 2 (L / 2) y)) *
      ‖u (boxPoint e3 2 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 2 (-L / 2) y)) *
      ‖u (boxPoint e3 2 (-L / 2) y)‖ ^ 2)


private lemma ksu_dual_five_faces_of_V2_face_bound {L L' a m c₀ c s τ Mw_nn C_faceV : ℝ}
    (hL : 0 < L) (hLL' : L < L') (hm : 0 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ_pos : 0 < τ)
    (_hMw_nn : 0 ≤ Mw_nn) (hW_le : ∀ x ∈ closedBox3 L', ksuW0 hm hma c s x ≤ Mw_nn)
    {U₂ : R3 → ℂ} (hU₂_cd : ContDiff ℝ (⊤ : ℕ∞) U₂)
    (hface_V₂ : ∀ (j : Fin 3) (s_f : ℝ), (s_f = L / 2 ∨ s_f = -L / 2) →
      ∫ y in boxCube 2 L,
        ‖((Real.exp (-τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 j s_f y)) : ℝ) : ℂ) *
          U₂ (boxPoint e3 j s_f y)‖ ^ 2 ≤ C_faceV) :
    fiveUnmeasuredFacesDualSq hm hma L c₀ τ (fun x => ksuLead2 hm hma c s τ x + U₂ x) ≤
      5 * (2 * Mw_nn ^ 2 * (volume (boxCube 2 L)).toReal + 2 * C_faceV) := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  let V₂ : R3 → ℂ := fun x => ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * U₂ x
  have hV₂_cd : ContDiff ℝ 2 V₂ :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ))))).mul (hU₂_cd.of_le (by simp))
  have hface_u₂ : ∀ (j : Fin 3) (s_f : ℝ), (s_f = L / 2 ∨ s_f = -L / 2) →
      ∫ y in boxCube 2 L, Real.exp (-2 * τ * φ_m (boxPoint e3 j s_f y)) *
        ‖ksuLead2 hm hma c s τ (boxPoint e3 j s_f y) + U₂ (boxPoint e3 j s_f y)‖ ^ 2 ≤
      2 * Mw_nn ^ 2 * (volume (boxCube 2 L)).toReal + 2 * C_faceV := by
    intro j s_f hs
    have hpt : ∀ y ∈ boxCube 2 L,
        Real.exp (-2 * τ * φ_m (boxPoint e3 j s_f y)) *
          ‖ksuLead2 hm hma c s τ (boxPoint e3 j s_f y) + U₂ (boxPoint e3 j s_f y)‖ ^ 2 ≤
        2 * Mw_nn ^ 2 + 2 * ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2 := by
      intro y hy
      set x := boxPoint e3 j s_f y
      have hxC : x ∈ closedBox3 L' := by
        rw [mem_closedBox3_iff]; intro k
        by_cases hkj : k = j
        · subst hkj; rw [boxPoint_e3_apply_same]
          rcases hs with rfl | rfl <;> constructor <;> linarith only [hL, hLL']
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
          rw [boxPoint_e3_apply_succAbove]
          have hr := hy r (Set.mem_univ r)
          exact ⟨by linarith only [hLL', hr.1], by linarith only [hLL', hr.2]⟩
      have heq : Real.exp (-2 * τ * φ_m x) * ‖ksuLead2 hm hma c s τ x + U₂ x‖ ^ 2 =
          ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x + V₂ x‖ ^ 2 := by
        dsimp only [V₂]
        rw [← mul_add, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hlead_bd : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x‖ ≤ Mw_nn := by
        unfold ksuLead2; dsimp only [φ_m]; unfold ksuPhi ksuZ
        have h1 : ((Real.exp (-τ * (-1 * ksuLogR hm hma x +
              c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) : ℝ) : ℂ) *
            (((ksuW0 hm hma c s x : ℝ) : ℂ) *
              Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
                Complex.I * (ksuPsi hm hma c s x : ℂ)))) =
            ((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) * ksuW0 hm hma c s x : ℝ) : ℂ) *
              Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
          have hce : Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
                Complex.I * (ksuPsi hm hma c s x : ℂ))) =
              ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
                Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hce]
          have hre : Real.exp (-τ * (-1 * ksuLogR hm hma x +
                c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) * Real.exp (-τ * ksuLogR hm hma x) =
              Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) := by
            rw [← Real.exp_add]; congr 1; field_simp [hτ_pos.ne']; ring
          calc _ = (((Real.exp (-τ * (-1 * ksuLogR hm hma x +
                  c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) * Real.exp (-τ * ksuLogR hm hma x)) *
                  ksuW0 hm hma c s x : ℝ) : ℂ) *
                  Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
            _ = _ := by rw [hre]
        rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ksuW0_pos hm hma c s x).le)]
        have hexp1 : Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith only [hc₀, sq_nonneg (ksuLogR hm hma x)]
        calc Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) * ksuW0 hm hma c s x
            ≤ 1 * ksuW0 hm hma c s x :=
              mul_le_mul_of_nonneg_right hexp1 (ksuW0_pos hm hma c s x).le
          _ = ksuW0 hm hma c s x := one_mul _
          _ ≤ Mw_nn := hW_le x hxC
      rw [heq]
      have htri := norm_add_le (((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x)
        (V₂ x)
      have h2 := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
      have h3 : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x‖ ^ 2 ≤ Mw_nn ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlead_bd 2
      linarith only [h2, h3]
    have hbp_c := continuous_boxPoint e3 j s_f
    have hi_l : IntegrableOn (fun y => Real.exp (-2 * τ * φ_m (boxPoint e3 j s_f y)) *
        ‖ksuLead2 hm hma c s τ (boxPoint e3 j s_f y) + U₂ (boxPoint e3 j s_f y)‖ ^ 2)
        (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L
        ((Real.continuous_exp.comp (continuous_const.mul
          ((contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous.comp hbp_c))).mul
          ((((contDiff_ksuLead2 hm hma c s τ (n := 1)).continuous.add hU₂_cd.continuous).comp
            hbp_c).norm.pow 2))
    have hi_c := integrableOn_boxCubeR_ksu L (continuous_const (y := 2 * Mw_nn ^ 2))
    have hi_v : IntegrableOn (fun y => 2 * ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2) (boxCube 2 L) volume :=
      (integrableOn_boxCubeR_ksu L (g := fun y => ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2)
        ((hV₂_cd.continuous.comp hbp_c).norm.pow 2)).const_mul 2
    have hi_cv : IntegrableOn (fun y => 2 * Mw_nn ^ 2 + 2 * ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2)
        (boxCube 2 L) volume := hi_c.add hi_v
    calc ∫ y in boxCube 2 L, Real.exp (-2 * τ * φ_m (boxPoint e3 j s_f y)) *
            ‖ksuLead2 hm hma c s τ (boxPoint e3 j s_f y) + U₂ (boxPoint e3 j s_f y)‖ ^ 2
        ≤ ∫ y in boxCube 2 L, (2 * Mw_nn ^ 2 + 2 * ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2) :=
          setIntegral_mono_on hi_l hi_cv (measurableSet_boxCube 2 L) hpt
      _ = (∫ _y in boxCube 2 L, (2 * Mw_nn ^ 2 : ℝ)) +
          2 * (∫ y in boxCube 2 L, ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2) := by
          rw [integral_add hi_c hi_v,
            integral_const_mul (2 : ℝ) (fun y => ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2)]
      _ = 2 * Mw_nn ^ 2 * (volume (boxCube 2 L)).toReal +
          2 * (∫ y in boxCube 2 L, ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
      _ ≤ 2 * Mw_nn ^ 2 * (volume (boxCube 2 L)).toReal + 2 * C_faceV := by
          linarith only [hface_V₂ j s_f hs]
  unfold fiveUnmeasuredFacesDualSq
  have h0m := hface_u₂ 0 (-L / 2) (Or.inr rfl)
  have h1p := hface_u₂ 1 (L / 2) (Or.inl rfl)
  have h1m := hface_u₂ 1 (-L / 2) (Or.inr rfl)
  have h2p := hface_u₂ 2 (L / 2) (Or.inl rfl)
  have h2m := hface_u₂ 2 (-L / 2) (Or.inr rfl)
  linarith only [h0m, h1p, h1m, h2p, h2m]

/-- **Dual Spherical KSU CGO Quasimode (`σ = -1`) with Uniform 5-Face Trace Bound:**
Produces uniform `τ₀ ≥ 1`, `C₂ > 0`, `C_five > 0` (independent of `τ, η`) such that for every
`τ ≥ τ₀` and `η > 0`, there is a `C^∞` remainder `U₂` whose sum `u₂ = ksuLead2 + U₂` satisfies:
1. `∫_{Q_L} ‖-Δ u₂ + q₂ u₂‖² ≤ η`,
2. `∫_{Q_L} ‖e^{+τ ln r} U₂‖² ≤ C₂ / τ²`,
3. `fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂ ≤ C_five` (uniform `O(1)` bound via smooth
   Caccioppoli + 1D face trace inequalities!). -/
theorem ksu_cgo_dual_quasimode_exists {L L' a m c₀ c s : ℝ}
    (hL : 0 < L) (hLL' : L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hcs : c ^ 2 + s ^ 2 = 1) {q₂ : R3 → ℂ} (hq₂ : Continuous q₂) :
    ∃ τ₀ ≥ (1 : ℝ), ∃ C₂ > 0, ∃ C_five > 0, ∀ {τ η : ℝ}, τ₀ ≤ τ → 0 < η →
      ∃ U₂ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U₂ ∧
        let u₂ : R3 → ℂ := fun x => ksuLead2 hm hma c s τ x + U₂ x
        (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) ≤ η ∧
        (∫ x in boxSetND e3 L,
          ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) ≤ C₂ / τ ^ 2 ∧
        fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂ ≤ C_five := by
  have hL' : 0 < L' := hL.trans hLL'
  set L'' : ℝ := (L + L') / 2
  have hLL'' : L < L'' := by dsimp only [L'']; linarith
  have hL''L' : L'' < L' := by dsimp only [L'']; linarith
  have hL''_pos : 0 < L'' := hL.trans hLL''
  obtain ⟨M_r, hMr⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (contDiff_ksuR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (contDiff_ksuLogR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_q, hMq⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn hq₂.continuousOn
  obtain ⟨M_w, hMw⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (contDiff_ksuW0 hm hma c s (n := 1)).continuous.continuousOn
  have hgrad_t_bd : ∃ M_dt ≥ (0 : ℝ), ∀ x ∈ closedBox3 L'', ∀ j : Fin 3,
      |dR3 j (ksuLogR hm hma) x| ≤ M_dt := by
    have hcont : Continuous (fun x => ∑ j : Fin 3, |dR3 j (ksuLogR hm hma) x|) :=
      continuous_finsetSum_ksu _ fun j _ =>
        (continuous_dR3_ksu j (contDiff_ksuLogR hm hma)).abs
    obtain ⟨M, hM⟩ := (isCompact_closedBox3 L'').exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun k : Fin 3 => |dR3 k (ksuLogR hm hma) x|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := hM x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)] at h2
    linarith [le_max_left M 0]
  obtain ⟨M_dt, hMdt_nn, hMdt⟩ := hgrad_t_bd
  obtain ⟨M_lt, hMlt⟩ := (isCompact_closedBox3 L'').exists_bound_of_continuousOn
    (continuous_finsetSum_ksu (Finset.univ : Finset (Fin 3)) fun j _ =>
      continuous_dR3_2_ksu j j (contDiff_ksuLogR hm hma)).abs.continuousOn
  set R_max : ℝ := max M_r 1
  set T_max : ℝ := max M_t 0
  set Mq_nn : ℝ := max M_q 0
  set Mw_nn : ℝ := max M_w 0
  set Mlt_nn : ℝ := max M_lt 0
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTmax_nn : 0 ≤ T_max := le_max_right _ _
  have hMq_nn : 0 ≤ Mq_nn := le_max_right _ _
  have hMw_nn : 0 ≤ Mw_nn := le_max_right _ _
  have hMlt_nn : 0 ≤ Mlt_nn := le_max_right _ _
  have hR_le : ∀ x ∈ closedBox3 L', ksuR hm hma x ≤ R_max := fun x hx => by
    have h1 := hMr x hx; rw [Real.norm_of_nonneg (ksuR_pos hm hma x).le] at h1
    exact h1.trans (le_max_left _ _)
  have hT_le : ∀ x ∈ closedBox3 L', |ksuLogR hm hma x| ≤ T_max := fun x hx => by
    have h1 := hMt x hx; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  have hQ_le : ∀ x ∈ closedBox3 L', ‖q₂ x‖ ≤ Mq_nn := fun x hx =>
    (hMq x hx).trans (le_max_left _ _)
  have hW_le : ∀ x ∈ closedBox3 L', ksuW0 hm hma c s x ≤ Mw_nn := fun x hx => by
    have h1 := hMw x hx; rw [Real.norm_of_nonneg (ksuW0_pos hm hma c s x).le] at h1
    exact h1.trans (le_max_left _ _)
  have hsub_c_L''_L' : closedBox3 L'' ⊆ closedBox3 L' := fun x hx => by
    rw [mem_closedBox3_iff] at hx ⊢; intro k; have hk := hx k; constructor <;> linarith
  set M_g : ℝ := (1 + c₀ * T_max) * M_dt
  set M_lap : ℝ := (1 + c₀ * T_max) * Mlt_nn + 3 * c₀ * M_dt ^ 2
  obtain ⟨C_η, hCη_pos, hcacc⟩ := ksu_caccioppoli_grad_bound_3D hL hLL'' hMq_nn
    (by positivity : 0 ≤ M_g) (by positivity : 0 ≤ M_lap)
  let A₂ : R3 → ℂ := fun x => ((ksuW0 hm hma c s x : ℝ) : ℂ)
  have hA₂_cd : ContDiff ℝ 2 A₂ := Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)
  let G₂ : R3 → ℂ := fun x => -laplacian A₂ x + q₂ x * A₂ x
  have hG₂_cont : Continuous G₂ := by
    have hlapA : Continuous (laplacian A₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 A₂)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hA₂_cd
    exact hlapA.neg.add (hq₂.mul hA₂_cd.continuous)
  set I_G₂ : ℝ := ∫ x in boxSetND e3 L', ‖G₂ x‖ ^ 2
  have hIG₂_nn : 0 ≤ I_G₂ :=
    setIntegral_nonneg (measurableSet_boxSetND e3 L') fun _ _ => sq_nonneg _
  set τ₀ : ℝ := max 1 (max (2 * c₀ * T_max + 1) (2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ + 1))
  set C_V : ℝ := 2 + 2 * (4 * R_max ^ 4 / c₀) * I_G₂
  set C₂ : ℝ := Real.exp (c₀ * T_max ^ 2) * C_V
  set C_grad : ℝ := C_η * C_V + (2 + 2 * I_G₂)
  set C_faceV : ℝ := (2 / L) * C_V + 2 * L * C_grad
  set V_face : ℝ := (volume (boxCube 2 L)).toReal
  have hVf_nn : 0 ≤ V_face := ENNReal.toReal_nonneg
  set C_five : ℝ := 5 * (2 * Mw_nn ^ 2 * V_face + 2 * C_faceV)
  refine ⟨τ₀, le_max_left _ _, C₂, by positivity, C_five, by positivity, fun {τ η} hτ hη => ?_⟩
  have hτ_ge1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hτ_t : 2 * c₀ * T_max < τ := by
    have h1 : 2 * c₀ * T_max + 1 ≤ τ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hτ
    linarith
  have hτ_q : 4 * Mq_nn ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 := by
    have h1 : 2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ ≤ τ := by
      have h2 : 2 * Mq_nn * R_max ^ 2 / Real.sqrt c₀ + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hτ
      linarith
    have h2 : 2 * Mq_nn * R_max ^ 2 ≤ Real.sqrt c₀ * τ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc₀)] at h1
      linarith only [h1]
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₀.le] at h3
    linarith only [h3]
  have hφ_bd : ∀ x ∈ closedBox3 L', (1 / 4 : ℝ) ≤ ksuPhiDeriv hm hma (-1) (c₀ / τ) x ^ 2 := by
    intro x hx
    unfold ksuPhiDeriv
    have htx : |ksuLogR hm hma x| ≤ T_max := hT_le x hx
    have hsmall : (c₀ / τ) * |ksuLogR hm hma x| ≤ 1 / 2 := by
      calc (c₀ / τ) * |ksuLogR hm hma x|
          ≤ (c₀ / τ) * T_max := mul_le_mul_of_nonneg_left htx (by positivity)
        _ = (c₀ * T_max) / τ := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hτ_pos]; linarith
    have hle : -1 + c₀ / τ * ksuLogR hm hma x ≤ -(1 / 2 : ℝ) := by
      have h1 := le_abs_self (ksuLogR hm hma x)
      have h2 : c₀ / τ * ksuLogR hm hma x ≤ c₀ / τ * |ksuLogR hm hma x| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    nlinarith
  let F₂ : R3 → ℂ := fun x =>
    -((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) * G₂ x
  have hF₂_cont : Continuous F₂ :=
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((contDiff_ksuLogR hm hma (n := 1)).continuous.pow 2)))).neg).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_ksuPsi hm hma c s (n := 1)).continuous)))).mul
      hG₂_cont
  have hF₂_norm : ∀ x : R3, ‖F₂ x‖ ≤ ‖G₂ x‖ := fun x => by
    dsimp only [F₂]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hrot : ‖Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ))‖ = 1 := by
      have h1 : Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ) =
          ((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    have hexp_le : Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (ksuLogR hm hma x)]
    rw [hrot, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  have hF₂_L2 : ∫ x in boxSetND e3 L', ‖F₂ x‖ ^ 2 ≤ I_G₂ :=
    setIntegral_mono_on (integrableOn_box3_R_ksu (hF₂_cont.norm.pow 2))
      (integrableOn_box3_R_ksu (hG₂_cont.norm.pow 2)) (measurableSet_boxSetND e3 L') fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hF₂_norm x) 2
  obtain ⟨r₂, hr₂_mem, hr₂_L2, hr₂_dist⟩ := ksu_cgo_distributional_rem_exists hL' hm hmL' hma hc₀
    hτ_pos hRmax_pos hR_le hφ_bd hτ_q hq₂ (fun x hx => hQ_le x (boxSetND_subset_closedBox3 L' hx))
    hF₂_cont
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set B_exp : ℝ := 2 * τ * T_max + c₀ * T_max ^ 2
  have hneg_φ_bd : ∀ x ∈ closedBox3 L', Real.exp (-2 * τ * φ_m x) ≤ Real.exp B_exp := by
    intro x hx
    apply Real.exp_le_exp.mpr
    dsimp only [φ_m, B_exp]; unfold ksuPhi
    have htx := hT_le x hx
    have h1 : -2 * τ * (-1 * ksuLogR hm hma x + c₀ / τ / 2 * ksuLogR hm hma x ^ 2) =
        2 * τ * ksuLogR hm hma x - c₀ * ksuLogR hm hma x ^ 2 := by
      field_simp [hτ_pos.ne']; ring
    rw [h1]
    have h2 : ksuLogR hm hma x ≤ T_max := (le_abs_self _).trans htx
    nlinarith [sq_nonneg (ksuLogR hm hma x), sq_nonneg T_max]
  set ε_res : ℝ := min η (Real.exp (-B_exp))
  set ε_err : ℝ := Real.exp (-B_exp) / τ ^ 2
  obtain ⟨U₂, hU₂_cd, hU₂_res, hU₂_err⟩ := ksu_mollified_rem_exists hL''_pos hL''L' hm hma hc₀
    hτ_pos hq₂ hF₂_cont hr₂_mem hr₂_dist (show 0 < ε_res from lt_min hη (Real.exp_pos (-B_exp)))
    (by positivity : 0 < ε_err)
  have hsub_L_L'' : boxSetND e3 L ⊆ boxSetND e3 L'' := boxSetND_e3_mono hLL''.le
  have hsub_L''_L' : boxSetND e3 L'' ⊆ boxSetND e3 L' := boxSetND_e3_mono hL''L'.le
  let V₂ : R3 → ℂ := fun x => ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * U₂ x
  have hV₂_cd : ContDiff ℝ 2 V₂ :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ))))).mul (hU₂_cd.of_le (by simp))
  have hV₂_L2 : ∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2 ≤ C_V / τ ^ 2 := by
    have hpt : ∀ x ∈ boxSetND e3 L'',
        ‖V₂ x‖ ^ 2 ≤ 2 * Real.exp B_exp *
          ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2 + 2 * ‖r₂ x‖ ^ 2 := by
      intro x hx
      have hsplit : V₂ x = ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
          (U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x) + r₂ x := by
        dsimp only [V₂]
        have hc : ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ((Real.exp (τ * φ_m x) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          have h0 : -τ * φ_m x + τ * φ_m x = 0 := by ring
          rw [h0, Real.exp_zero, Complex.ofReal_one]
        rw [mul_sub, ← mul_assoc, hc, one_mul]; ring
      rw [hsplit]
      have htri := norm_add_le
        (((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x))
        (r₂ x)
      have h2 : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
            (U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x) + r₂ x‖ ^ 2 ≤
          2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
            (U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x)‖ ^ 2 + 2 * ‖r₂ x‖ ^ 2 :=
        sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
      have he_le : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp B_exp := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (-τ * φ_m x) = -2 * τ * φ_m x := by push_cast; ring
        rw [h1]
        exact hneg_φ_bd x (boxSetND_subset_closedBox3 L' (hsub_L''_L' hx))
      calc _ ≤ _ := h2
        _ = 2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 *
              ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2 + 2 * ‖r₂ x‖ ^ 2 := by
            rw [norm_mul, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hr₂_sq_L' : IntegrableOn (fun x => ‖r₂ x‖ ^ 2) (boxSetND e3 L') volume :=
      (memLp_two_iff_integrable_sq_norm hr₂_mem.aestronglyMeasurable).mp hr₂_mem
    have hr₂_sq_L'' : IntegrableOn (fun x => ‖r₂ x‖ ^ 2) (boxSetND e3 L'') volume :=
      hr₂_sq_L'.mono_set hsub_L''_L'
    have herr_sq_L'' : IntegrableOn (fun x =>
        ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2) (boxSetND e3 L'') volume := by
      have he_c : Continuous (fun x => ((Real.exp (τ * φ_m x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous))
      obtain ⟨Me, hMe⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn he_c.continuousOn
      have hU_sq := integrableOn_box3_R_ksu (L := L'') (hU₂_cd.continuous.norm.pow 2)
      refine ((hU_sq.const_mul 2).add (hr₂_sq_L''.const_mul (2 * Me ^ 2))).mono'
        (((hU₂_cd.continuous.aestronglyMeasurable.sub
          (he_c.aestronglyMeasurable.mul (hr₂_mem.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsub_L''_L' le_rfl)))).norm).pow 2) ?_
      refine (ae_restrict_mem (measurableSet_boxSetND e3 L'')).mono fun x hx => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ≤ ‖U₂ x‖ + Me * ‖r₂ x‖ := by
        calc _ ≤ ‖U₂ x‖ + ‖((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ := norm_sub_le _ _
          _ ≤ ‖U₂ x‖ + Me * ‖r₂ x‖ := by
              gcongr; rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                (hMe x (boxSetND_subset_closedBox3 L' (hsub_L''_L' hx))) (norm_nonneg _)
      dsimp only [Pi.add_apply, Pi.pow_apply]
      calc ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2
          ≤ 2 * ‖U₂ x‖ ^ 2 + 2 * (Me * ‖r₂ x‖) ^ 2 :=
            sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
        _ = 2 * ‖U₂ x‖ ^ 2 + 2 * Me ^ 2 * ‖r₂ x‖ ^ 2 := by ring
    have hr₂_le : ∫ x in boxSetND e3 L'', ‖r₂ x‖ ^ 2 ≤
        (4 * R_max ^ 4 / (c₀ * τ ^ 2)) * I_G₂ :=
      (setIntegral_mono_set hr₂_sq_L' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hsub_L''_L')).trans
        (hr₂_L2.trans (mul_le_mul_of_nonneg_left hF₂_L2 (by positivity)))
    have hi_rhs_V2 : IntegrableOn (fun x =>
        2 * Real.exp B_exp * ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2 +
          2 * ‖r₂ x‖ ^ 2) (boxSetND e3 L'') volume :=
      (herr_sq_L''.const_mul _).add (hr₂_sq_L''.const_mul 2)
    calc ∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L'',
            (2 * Real.exp B_exp * ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2 +
              2 * ‖r₂ x‖ ^ 2) :=
          setIntegral_mono_on (integrableOn_box3_R_ksu (hV₂_cd.continuous.norm.pow 2))
            hi_rhs_V2 (measurableSet_boxSetND e3 L'') hpt
      _ = 2 * Real.exp B_exp * (∫ x in boxSetND e3 L'',
              ‖U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * r₂ x‖ ^ 2) +
          2 * (∫ x in boxSetND e3 L'', ‖r₂ x‖ ^ 2) := by
          rw [integral_add (herr_sq_L''.const_mul _) (hr₂_sq_L''.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * Real.exp B_exp * ε_err + 2 * ((4 * R_max ^ 4 / (c₀ * τ ^ 2)) * I_G₂) := by
          gcongr
      _ = C_V / τ ^ 2 := by
          dsimp only [ε_err, C_V]
          have hcancel : Real.exp B_exp * Real.exp (-B_exp) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : 2 * Real.exp B_exp * (Real.exp (-B_exp) / τ ^ 2) = 2 / τ ^ 2 := by
            calc 2 * Real.exp B_exp * (Real.exp (-B_exp) / τ ^ 2)
                = 2 * (Real.exp B_exp * Real.exp (-B_exp)) / τ ^ 2 := by ring
              _ = 2 / τ ^ 2 := by rw [hcancel]; ring
          rw [h1]; ring
  refine ⟨U₂, hU₂_cd, ?_, ?_, ?_⟩
  · dsimp only
    have heq_res : ∫ x in boxSetND e3 L,
        ‖-laplacian (fun z => ksuLead2 hm hma c s τ z + U₂ z) x +
          q₂ x * (ksuLead2 hm hma c s τ x + U₂ x)‖ ^ 2 =
        ∫ x in boxSetND e3 L,
          ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
      have hx0 : |x 0| < m := by
        have hk := mem_closedBox3_coord
          (boxSetND_subset_closedBox3 L' (hsub_L''_L' (hsub_L_L'' hx))) 0
        exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [hk.1], hk.2⟩) hmL'
      have hlap_add : laplacian (fun z => ksuLead2 hm hma c s τ z + U₂ z) x =
          laplacian (ksuLead2 hm hma c s τ) x + laplacian U₂ x := by
        rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
          laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ContDiff ℝ 2 (ksuLead2 hm hma c s τ) := contDiff_ksuLead2 hm hma c s τ
        have h2 : ContDiff ℝ 2 U₂ := hU₂_cd.of_le (by simp)
        rw [← dirDeriv_dirDeriv_ksu j (h1.add h2) x, ← dirDeriv_dirDeriv_ksu j h1 x,
          ← dirDeriv_dirDeriv_ksu j h2 x]
        have hf : dirDeriv e3 j (fun z => ksuLead2 hm hma c s τ z + U₂ z) =
            fun z => dirDeriv e3 j (ksuLead2 hm hma c s τ) z + dirDeriv e3 j U₂ z :=
          funext fun z => dirDeriv_add_ksu j (h1.differentiable (by norm_num) z)
            (h2.differentiable (by norm_num) z)
        rw [hf]
        exact dirDeriv_add_ksu j ((contDiff_dirDeriv_ksu j h1).differentiable one_ne_zero x)
          ((contDiff_dirDeriv_ksu j h2).differentiable one_ne_zero x)
      have hlead_eq : -laplacian (ksuLead2 hm hma c s τ) x + q₂ x * ksuLead2 hm hma c s τ x =
          -(((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x) := by
        rw [laplacian_ksuLead2_eq hm hma hcs τ hx0]
        unfold ksuLead2
        dsimp only [φ_m, F₂, G₂, A₂]; unfold ksuPhi
        have hexp_z : Complex.exp (-(τ : ℂ) * ksuZ hm hma c s x) =
            ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) := by
          unfold ksuZ
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hexp_p : ((Real.exp (τ * (-1 * ksuLogR hm hma x +
              c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) =
            ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; field_simp [hτ_pos.ne']; ring
        rw [hexp_z]
        calc -(((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) * laplacian A₂ x) +
              q₂ x * (A₂ x * (((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ))))
            = ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (τ : ℂ) * (ksuPsi hm hma c s x : ℂ)) *
                (-laplacian A₂ x + q₂ x * A₂ x) := by ring
          _ = _ := by rw [← hexp_p]; ring
      rw [hlap_add]
      have hcomb : -(laplacian (ksuLead2 hm hma c s τ) x + laplacian U₂ x) +
          q₂ x * (ksuLead2 hm hma c s τ x + U₂ x) =
          (-laplacian (ksuLead2 hm hma c s τ) x + q₂ x * ksuLead2 hm hma c s τ x) +
          (-laplacian U₂ x + q₂ x * U₂ x) := by ring
      rw [hcomb, hlead_eq]
      congr 2; ring
    have hcont_res : Continuous (fun x =>
        ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2) := by
      have hlap_c : Continuous (laplacian U₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 U₂)]
        exact continuous_finsetSum_ksu _ fun j _ =>
          continuous_dirDeriv2 e3 j (hU₂_cd.of_le (by simp))
      have he_c : Continuous (fun x => ((Real.exp (τ * φ_m x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous))
      exact (((hlap_c.neg.add (hq₂.mul hU₂_cd.continuous)).sub (he_c.mul hF₂_cont)).norm.pow 2)
    rw [heq_res]
    exact (setIntegral_mono_set (integrableOn_box3_R_ksu hcont_res)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub_L_L'')).trans (hU₂_res.trans (min_le_left _ _))
  · have hpt : ∀ x ∈ boxSetND e3 L,
        ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2 ≤
          Real.exp (c₀ * T_max ^ 2) * ‖V₂ x‖ ^ 2 := by
      intro x hx
      have hrel : ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x =
          ((Real.exp ((c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) * V₂ x := by
        dsimp only [V₂, φ_m]; unfold ksuPhi
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; field_simp [hτ_pos.ne']; ring
      rw [hrel, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have htx := hT_le x (boxSetND_subset_closedBox3 L' (hsub_L''_L' (hsub_L_L'' hx)))
      have hsq : ksuLogR hm hma x ^ 2 ≤ T_max ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
      push_cast; nlinarith only [hc₀, hsq]
    have hle_L : ∫ x in boxSetND e3 L, ‖V₂ x‖ ^ 2 ≤ ∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_box3_R_ksu (hV₂_cd.continuous.norm.pow 2))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub_L_L'')
    have hi_V2_L : IntegrableOn (fun x => Real.exp (c₀ * T_max ^ 2) * ‖V₂ x‖ ^ 2)
        (boxSetND e3 L) volume :=
      (integrableOn_box3_R_ksu (L := L) (g := fun x => ‖V₂ x‖ ^ 2)
        (hV₂_cd.continuous.norm.pow 2)).const_mul _
    calc ∫ x in boxSetND e3 L, ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L, Real.exp (c₀ * T_max ^ 2) * ‖V₂ x‖ ^ 2 :=
          setIntegral_mono_on
            (integrableOn_box3_R_ksu (L := L) (((Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp (continuous_const.mul
                (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
              hU₂_cd.continuous).norm.pow 2))
            hi_V2_L (measurableSet_boxSetND e3 L) hpt
      _ = Real.exp (c₀ * T_max ^ 2) * (∫ x in boxSetND e3 L, ‖V₂ x‖ ^ 2) := integral_const_mul _ _
      _ ≤ Real.exp (c₀ * T_max ^ 2) * (C_V / τ ^ 2) :=
          mul_le_mul_of_nonneg_left (hle_L.trans hV₂_L2) (Real.exp_pos _).le
      _ = C₂ / τ ^ 2 := by dsimp only [C₂]; ring
  · have hφ_g : ∀ x ∈ closedBox3 L'', ∀ j : Fin 3, |dR3 j φ_m x| ≤ M_g := by
      intro x hx j
      have hd : dR3 j φ_m x = ksuPhiDeriv hm hma (-1) (c₀ / τ) x * dR3 j (ksuLogR hm hma) x := by
        dsimp only [φ_m]; unfold ksuPhi ksuPhiDeriv
        have ht_d := (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero x
        rw [dR3_add (ht_d.const_mul (-1)) ((ht_d.fun_pow 2).const_mul (c₀ / τ / 2)) j,
          dR3_const_mul (-1) ht_d j, dR3_const_mul (c₀ / τ / 2) (ht_d.fun_pow 2) j,
          dR3_pow ht_d 2 j]
        simp only [Nat.cast_ofNat]; ring
      rw [hd, abs_mul]
      have h1 : |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| ≤ 1 + c₀ * T_max := by
        unfold ksuPhiDeriv
        have htx := hT_le x (hsub_c_L''_L' hx)
        have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
        calc |-1 + c₀ / τ * ksuLogR hm hma x|
            ≤ |-1| + |c₀ / τ * ksuLogR hm hma x| := abs_add_le _ _
          _ = 1 + (c₀ / τ) * |ksuLogR hm hma x| := by
              rw [abs_neg, abs_one, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]
          _ ≤ 1 + c₀ * T_max := by gcongr
      exact mul_le_mul h1 (hMdt x hx j) (abs_nonneg _) (by positivity)
    have hφ_lap : ∀ x ∈ closedBox3 L'', |∑ j : Fin 3, dR3_2 j j φ_m x| ≤ M_lap := by
      intro x hx
      have ht_cd : ContDiff ℝ 2 (ksuLogR hm hma) := contDiff_ksuLogR hm hma
      have hd2 : ∀ j : Fin 3, dR3_2 j j φ_m x =
          ksuPhiDeriv hm hma (-1) (c₀ / τ) x * dR3_2 j j (ksuLogR hm hma) x +
          (c₀ / τ) * dR3 j (ksuLogR hm hma) x ^ 2 := fun j => by
        rw [← dR3_dR3 (contDiff_ksuPhi hm hma (-1) (c₀ / τ)) j j x]
        have hfun : dR3 j φ_m =
            fun z => ksuPhiDeriv hm hma (-1) (c₀ / τ) z * dR3 j (ksuLogR hm hma) z :=
          funext fun z => by
            dsimp only [φ_m]; unfold ksuPhi ksuPhiDeriv
            have ht_d := (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero z
            rw [dR3_add (ht_d.const_mul (-1)) ((ht_d.fun_pow 2).const_mul (c₀ / τ / 2)) j,
              dR3_const_mul (-1) ht_d j, dR3_const_mul (c₀ / τ / 2) (ht_d.fun_pow 2) j,
              dR3_pow ht_d 2 j]
            simp only [Nat.cast_ofNat]; ring
        rw [hfun]
        have hφ'_d := (contDiff_ksuPhiDeriv hm hma (-1) (c₀ / τ) (n := 1)).differentiable
          one_ne_zero x
        have hdt_d := (contDiff_dR3_ksu j ht_cd).differentiable one_ne_zero x
        rw [dR3_mul hφ'_d hdt_d j, dR3_dR3 ht_cd j j x]
        have hdφ' : dR3 j (ksuPhiDeriv hm hma (-1) (c₀ / τ)) x =
            (c₀ / τ) * dR3 j (ksuLogR hm hma) x := by
          unfold ksuPhiDeriv
          rw [dR3_add (differentiableAt_const _)
            ((ht_cd.differentiable (by norm_num) x).const_mul (c₀ / τ)) j,
            dR3_const, dR3_const_mul (c₀ / τ) (ht_cd.differentiable (by norm_num) x) j, zero_add]
        rw [hdφ']; ring
      simp_rw [hd2, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| ≤ 1 + c₀ * T_max := by
        unfold ksuPhiDeriv
        have htx := hT_le x (hsub_c_L''_L' hx)
        have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
        calc |-1 + c₀ / τ * ksuLogR hm hma x|
            ≤ |-1| + |c₀ / τ * ksuLogR hm hma x| := abs_add_le _ _
          _ = 1 + (c₀ / τ) * |ksuLogR hm hma x| := by
              rw [abs_neg, abs_one, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]
          _ ≤ 1 + c₀ * T_max := by gcongr
      have h2 : |∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x| ≤ Mlt_nn := by
        have hm := hMlt x hx
        rw [Real.norm_of_nonneg (abs_nonneg _)] at hm
        exact hm.trans (le_max_left _ _)
      have h3 : ∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2 ≤ 3 * M_dt ^ 2 := by
        have hsum3 : (3 * M_dt ^ 2 : ℝ) = ∑ _j : Fin 3, M_dt ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]
        rw [hsum3]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMdt x hx j) 2
      have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
      calc |ksuPhiDeriv hm hma (-1) (c₀ / τ) x * (∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x) +
              c₀ / τ * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2)|
          ≤ |ksuPhiDeriv hm hma (-1) (c₀ / τ) x * (∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x)| +
              |c₀ / τ * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2)| := abs_add_le _ _
        _ = |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| * |∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x| +
              (c₀ / τ) * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos),
              show |∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2| =
                ∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2 from
                abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ (1 + c₀ * T_max) * Mlt_nn + c₀ * (3 * M_dt ^ 2) := by gcongr
        _ = M_lap := by dsimp only [M_lap]; ring
    have hReff_L2 : ∫ x in boxSetND e3 L'',
        ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 ≤
        2 + 2 * I_G₂ := by
      have hpt : ∀ x ∈ boxSetND e3 L'',
          ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 ≤
            2 * Real.exp B_exp *
              ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2 +
            2 * ‖F₂ x‖ ^ 2 := by
        intro x hx
        have hsplit : ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x) =
            ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
              (-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x) +
            F₂ x := by
          have hc : ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * ((Real.exp (τ * φ_m x) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            have h0 : -τ * φ_m x + τ * φ_m x = 0 := by ring
            rw [h0, Real.exp_zero, Complex.ofReal_one]
          rw [mul_sub, ← mul_assoc, hc, one_mul]; ring
        rw [hsplit]
        have htri := norm_add_le
          (((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
            (-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x))
          (F₂ x)
        have h2 : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
              (-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x) +
              F₂ x‖ ^ 2 ≤
            2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
              (-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x)‖ ^ 2 +
            2 * ‖F₂ x‖ ^ 2 :=
          sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
        have he_le : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp B_exp := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
          have h1 : (2 : ℕ) * (-τ * φ_m x) = -2 * τ * φ_m x := by push_cast; ring
          rw [h1]
          exact hneg_φ_bd x (boxSetND_subset_closedBox3 L' (hsub_L''_L' hx))
        calc _ ≤ _ := h2
          _ = 2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 *
                ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2 +
              2 * ‖F₂ x‖ ^ 2 := by rw [norm_mul, mul_pow]; ring
          _ ≤ _ := by gcongr
      have hlap_c : Continuous (laplacian U₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 U₂)]
        exact continuous_finsetSum_ksu _ fun j _ =>
          continuous_dirDeriv2 e3 j (hU₂_cd.of_le (by simp))
      have he_p_c : Continuous (fun x => ((Real.exp (τ * φ_m x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous))
      have he_m_c : Continuous (fun x => ((Real.exp (-τ * φ_m x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous))
      have hi_lhs := integrableOn_box3_R_ksu (L := L'')
        ((he_m_c.mul (hlap_c.neg.add (hq₂.mul hU₂_cd.continuous))).norm.pow 2)
      have hi_res : IntegrableOn (fun x =>
          ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2)
          (boxSetND e3 L'') volume :=
        integrableOn_box3_R_ksu (L := L'') (g := fun x =>
          ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2)
          ((((hlap_c.neg.add (hq₂.mul hU₂_cd.continuous)).sub (he_p_c.mul hF₂_cont)).norm).pow 2)
      have hi_F2 : IntegrableOn (fun x => ‖F₂ x‖ ^ 2) (boxSetND e3 L'') volume :=
        integrableOn_box3_R_ksu (L := L'') (g := fun x => ‖F₂ x‖ ^ 2) (hF₂_cont.norm.pow 2)
      have hF2_L'' : ∫ x in boxSetND e3 L'', ‖F₂ x‖ ^ 2 ≤ I_G₂ :=
        (setIntegral_mono_set (integrableOn_box3_R_ksu (L := L') (hF₂_cont.norm.pow 2))
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub_L''_L')).trans hF₂_L2
      have hi_rhs_Reff : IntegrableOn (fun x =>
          2 * Real.exp B_exp *
            ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2 +
          2 * ‖F₂ x‖ ^ 2) (boxSetND e3 L'') volume :=
        (hi_res.const_mul _).add (hi_F2.const_mul 2)
      calc ∫ x in boxSetND e3 L'',
            ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2
          ≤ ∫ x in boxSetND e3 L'',
              (2 * Real.exp B_exp *
                ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2 +
              2 * ‖F₂ x‖ ^ 2) :=
            setIntegral_mono_on hi_lhs hi_rhs_Reff (measurableSet_boxSetND e3 L'') hpt
        _ = 2 * Real.exp B_exp * (∫ x in boxSetND e3 L'',
                ‖-laplacian U₂ x + q₂ x * U₂ x - ((Real.exp (τ * φ_m x) : ℝ) : ℂ) * F₂ x‖ ^ 2) +
            2 * (∫ x in boxSetND e3 L'', ‖F₂ x‖ ^ 2) := by
            rw [integral_add (hi_res.const_mul _) (hi_F2.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * Real.exp B_exp * Real.exp (-B_exp) + 2 * I_G₂ := by
            have hr := hU₂_res.trans (min_le_right _ _)
            gcongr
        _ = 2 + 2 * I_G₂ := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hgrad_V₂ : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V₂ x‖ ^ 2 ≤ C_grad := by
      have hc := hcacc hτ_ge1 (contDiff_ksuPhi hm hma (-1) (c₀ / τ)) hφ_g hφ_lap hq₂
        (fun x hx => hQ_le x (hsub_c_L''_L' hx)) (hU₂_cd.of_le (by simp))
      dsimp only at hc
      have h1 : C_η * τ ^ 2 * (∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2) ≤ C_η * C_V := by
        calc C_η * τ ^ 2 * (∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2)
            ≤ C_η * τ ^ 2 * (C_V / τ ^ 2) := mul_le_mul_of_nonneg_left hV₂_L2 (by positivity)
          _ = C_η * C_V := by field_simp [hτ_pos.ne']
      dsimp only [C_grad]; linarith only [hc, h1, hReff_L2]
    have hV₂_L_le : ∫ x in boxSetND e3 L, ‖V₂ x‖ ^ 2 ≤ C_V := by
      have h1 : ∫ x in boxSetND e3 L, ‖V₂ x‖ ^ 2 ≤ ∫ x in boxSetND e3 L'', ‖V₂ x‖ ^ 2 :=
        setIntegral_mono_set (integrableOn_box3_R_ksu (hV₂_cd.continuous.norm.pow 2))
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub_L_L'')
      have h2 : C_V / τ ^ 2 ≤ C_V :=
        div_le_self (by positivity) (by nlinarith only [hτ_ge1])
      exact h1.trans (hV₂_L2.trans h2)
    have hface_V₂ : ∀ (j : Fin 3) (s_f : ℝ), (s_f = L / 2 ∨ s_f = -L / 2) →
        ∫ y in boxCube 2 L, ‖V₂ (boxPoint e3 j s_f y)‖ ^ 2 ≤ C_faceV := fun j s_f hs => by
      have hdj_le : ∫ x in boxSetND e3 L, ‖dirDeriv e3 j V₂ x‖ ^ 2 ≤ C_grad :=
        (Finset.single_le_sum (f := fun k : Fin 3 =>
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 k V₂ x‖ ^ 2)
          (fun k _ => setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)).trans hgrad_V₂
      rcases hs with rfl | rfl
      · have ht := face_trace_pos_L2_le_3D hL j (hV₂_cd.of_le (by norm_num))
        calc _ ≤ _ := ht
          _ ≤ (2 / L) * C_V + 2 * L * C_grad := by gcongr
          _ = C_faceV := rfl
      · have ht := face_trace_L2_le_3D hL j (hV₂_cd.of_le (by norm_num))
        calc _ ≤ _ := ht
          _ ≤ (2 / L) * C_V + 2 * L * C_grad := by gcongr
          _ = C_faceV := rfl
    exact ksu_dual_five_faces_of_V2_face_bound hL hLL' hm hma hc₀ hτ_pos hMw_nn hW_le
      hU₂_cd hface_V₂

end KSUCGOQuasimodes


/-! ## Section 3A: Single-Face Weak `H¹(Q_L)` DtN, Spectral Approximants & Moment Vanishing -/

section SingleFaceWeakDtNAndSpectral

/-- A smooth test function `φ : ℝ³ → ℝ` vanishes on ALL FIVE unmeasured faces of `∂Q_L`
(`{x 0 = -L/2}`, `{x 1 = ±L/2}`, `{x 2 = ±L/2}`), leaving ONLY the single measured face
`{x 0 = +L/2}` (`1/6` of `∂Q_L`) unconstrained. -/
def VanishesFiveUnmeasuredFaces3D (L : ℝ) (φ : R3 → ℝ) : Prop :=
  (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    φ (boxPoint e3 0 (-L / 2) y) = 0) ∧
  (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    φ (boxPoint e3 1 (L / 2) y) = 0 ∧ φ (boxPoint e3 1 (-L / 2) y) = 0) ∧
  (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    φ (boxPoint e3 2 (L / 2) y) = 0 ∧ φ (boxPoint e3 2 (-L / 2) y) = 0)

lemma vanishesFiveUnmeasuredFaces3D_sineMode3D {L : ℝ} (hL : 0 < L) (m : Fin 3 → ℕ) :
    VanishesFiveUnmeasuredFaces3D L (sineMode3D L m) := by
  have hz : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), (s = L / 2 ∨ s = -L / 2) →
      sineMode3D L m (boxPoint e3 j s y) = 0 := fun j s y hs => by
    unfold sineMode3D
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [boxPoint_e3_apply_same]
    rcases hs with rfl | rfl
    · exact sineMode1D_pos_half hL (m j)
    · exact sineMode1D_neg_half L (m j)
  exact ⟨fun y _ => hz 0 (-L / 2) y (Or.inr rfl),
    fun y _ => ⟨hz 1 (L / 2) y (Or.inl rfl), hz 1 (-L / 2) y (Or.inr rfl)⟩,
    fun y _ => ⟨hz 2 (L / 2) y (Or.inl rfl), hz 2 (-L / 2) y (Or.inr rfl)⟩⟩

lemma vanishesFiveUnmeasuredFaces3D_frontTest3D_zero {L : ℝ} (hL : 0 < L) (k : Fin 2 → ℕ) :
    VanishesFiveUnmeasuredFaces3D L (frontTest3D L 0 k) := by
  refine ⟨fun y _ => ?_, fun y _ => ⟨?_, ?_⟩, fun y _ => ⟨?_, ?_⟩⟩
  · unfold frontTest3D
    have h0 : boxPoint e3 0 (-L / 2) y 0 = -L / 2 := boxPoint_e3_apply_same 0 (-L / 2) y
    rw [h0]; ring
  · unfold frontTest3D
    have h1 : boxPoint e3 1 (L / 2) y ((0 : Fin 3).succAbove 0) = L / 2 := by
      change boxPoint e3 1 (L / 2) y 1 = L / 2; exact boxPoint_e3_apply_same 1 (L / 2) y
    rw [h1, sineMode1D_pos_half hL (k 0)]; ring
  · unfold frontTest3D
    have h1 : boxPoint e3 1 (-L / 2) y ((0 : Fin 3).succAbove 0) = -L / 2 := by
      change boxPoint e3 1 (-L / 2) y 1 = -L / 2; exact boxPoint_e3_apply_same 1 (-L / 2) y
    rw [h1, sineMode1D_neg_half L (k 0)]; ring
  · unfold frontTest3D
    have h2 : boxPoint e3 2 (L / 2) y ((0 : Fin 3).succAbove 1) = L / 2 := by
      change boxPoint e3 2 (L / 2) y 2 = L / 2; exact boxPoint_e3_apply_same 2 (L / 2) y
    rw [h2, sineMode1D_pos_half hL (k 1)]; ring
  · unfold frontTest3D
    have h2 : boxPoint e3 2 (-L / 2) y ((0 : Fin 3).succAbove 1) = -L / 2 := by
      change boxPoint e3 2 (-L / 2) y 2 = -L / 2; exact boxPoint_e3_apply_same 2 (-L / 2) y
    rw [h2, sineMode1D_neg_half L (k 1)]; ring

/-- **Non-Vacuous Single-Face (`1/6`-Boundary) Weak `H¹(Q_L)` DtN Equality:**
For every smooth boundary datum `g ∈ C²(ℝ³, ℝ)` (including corner traces with NO globally
`C²` solution!) and every smooth test `φ ∈ C²(ℝ³, ℝ)` vanishing on ALL FIVE unmeasured faces
`Γ_unmeas = ∂Q_L \ {x 0 = +L/2}`, the weak `H¹(Q_L)` conormal DtN pairings `⟨Λ_{γ₁} g, φ⟩` and
`⟨Λ_{γ₂} g, φ⟩` agree. ZERO measurements are taken on 5 of the 6 faces of `Q_L`! -/
def HasEqualWeakH1SingleFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesFiveUnmeasuredFaces3D L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

/-- Unweighted `L²` normal-derivative energy on ONLY the single measured face `{x 0 = +L/2}`. -/
def singleFaceBdryNormSq (L : ℝ) (u : R3 → ℂ) : ℝ :=
  ∫ y in boxCube 2 L, ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2

private lemma integrableOn_box3_C_ksu {L : ℝ} {g : R3 → ℂ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

private lemma memLp_h1_coord_ksu (L : ℝ) (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x : R3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

private lemma h1ValNormSq_eq_int_ksu (L : ℝ) (u : H1Box3 L) :
    h1ValNormSq L u = ∫ x in boxSetND e3 L, ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := by
  unfold h1ValNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]; simp [valProjCLM, sq]

private lemma tendsto_finset_sum_zero_ksu {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ S, g i N) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at h1
    exact h1.congr fun N => (Finset.sum_insert ha).symm

private lemma tendsto_singleFace_frontCoeffR_zero {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {F : Lp ℝ 2 (μBox3 L)}
    (hweak : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, (F : R3 → ℝ) x * φ x)
    (k : Fin 2 → ℕ) :
    Tendsto (fun N => frontCoeffR L (sineCoeffR L F) N 0 k) atTop (𝓝 0) := by
  let c := sineCoeffR L F
  let φ := frontTest3D L 0 k
  have hφ2 : ContDiff ℝ 2 φ := contDiff_frontTest3D L 0 k
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hwm : ∀ m : Fin 3 → ℕ, (∫ x in boxSetND e3 L,
      ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
      ∫ x in boxSetND e3 L, (F : R3 → ℝ) x * sineMode3D L m x := fun m =>
    hweak (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
      (vanishesFiveUnmeasuredFaces3D_sineMode3D hL m)
  have htend_H1 := tendsto_embH1_specApprox3DR hL hw hwm
  have htend_F := tendsto_sinePartialSumR_L2 hL F
  let φH : H1Box3 L := embH1 L hL φ hφ1
  have hgrad_inner : ∀ v : H1Box3 L, (∫ x in boxSetND e3 L,
      ∑ i : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
      inner ℝ (h1GradLp L v) (h1GradLp L φH) := fun v => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradProjCLM.coeFn_compLp v.1, gradProjCLM.coeFn_compLp φH.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x hv he hj
    change _ = inner ℝ ((gradProjCLM.compLp v.1) x) ((gradProjCLM.compLp φH.1) x)
    rw [hv, he, EuclideanSpace.inner_eq_star_dotProduct]
    have hjet : (φH.1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 φ x := hj
    simp only [star_trivial, dotProduct, gradProjCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hjet, jet4]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have ht1 : Tendsto (fun N => ∫ x in boxSetND e3 L, ∑ i : Fin 3,
      gradVec (specApprox3DR L c N) x i * gradVec φ x i) atTop
      (𝓝 (∫ x in boxSetND e3 L,
        ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i)) := by
    have hcont : Continuous (fun v : H1Box3 L => inner ℝ (h1GradLp L v) (h1GradLp L φH)) :=
      ((innerSL ℝ (h1GradLp L φH)).continuous.comp (h1GradLp L).continuous).congr fun v => by
        dsimp only [Function.comp_apply]; rw [innerSL_apply_apply]; exact real_inner_comm _ _
    rw [hgrad_inner w]
    refine ((hcont.tendsto w).comp htend_H1).congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [← hgrad_inner]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4
      ((contDiff_specApprox3DR L c N).of_le (by norm_num)))).coeFn_toLp] with x hx
    have hjx : ((embH1 L hL (specApprox3DR L c N)
        ((contDiff_specApprox3DR L c N).of_le (by norm_num))).1 :
        R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 (specApprox3DR L c N) x := hx
    change ∑ i : Fin 3, ((embH1 L hL (specApprox3DR L c N)
        ((contDiff_specApprox3DR L c N).of_le (by norm_num))).1 x :
        EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i = _
    simp [hjx, jet4]
  have ht2 : Tendsto (fun N => ∫ x in boxSetND e3 L, sinePartialSumR L c N x * φ x) atTop
      (𝓝 (∫ x in boxSetND e3 L, (F : R3 → ℝ) x * φ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hφ_mem : MemLp φ 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hφ2.continuous
    set Mφ : ℝ := ‖hφ_mem.toLp φ‖ + 1
    have hMφ : 0 < Mφ := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_F ((ε / Mφ) ^ 2) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have hdiff_le := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _)] at hdiff_le
    have hs_mem : MemLp (sinePartialSumR L c N) 2 (μBox3 L) :=
      memLp_two_μBox3_of_continuous L (continuous_finsetSum_ksu _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)
    have hsub_norm : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ ^ 2 =
        ∫ x in boxSetND e3 L, (sinePartialSumR L c N x - (F : R3 → ℝ) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hs_mem.toLp (sinePartialSumR L c N)) F,
        hs_mem.coeFn_toLp] with x h1 h2
      have h1' : ((hs_mem.toLp (sinePartialSumR L c N) - F : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x =
          (hs_mem.toLp (sinePartialSumR L c N) : R3 → ℝ) x - (F : R3 → ℝ) x := h1
      rw [h1', h2]; simp [sq]
    have hinner_eq : (∫ x in boxSetND e3 L, sinePartialSumR L c N x * φ x) -
        (∫ x in boxSetND e3 L, (F : R3 → ℝ) x * φ x) =
        inner ℝ (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ) := by
      have hi1 : Integrable (fun x => sinePartialSumR L c N x * φ x) (μBox3 L) :=
        hs_mem.integrable_mul hφ_mem
      have hi2 : Integrable (fun x => (F : R3 → ℝ) x * φ x) (μBox3 L) :=
        (Lp.memLp F).integrable_mul hφ_mem
      rw [← integral_sub hi1 hi2, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hs_mem.toLp (sinePartialSumR L c N)) F,
        hs_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with x h1 h2 h3
      have h1' : ((hs_mem.toLp (sinePartialSumR L c N) - F : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x =
          (hs_mem.toLp (sinePartialSumR L c N) : R3 → ℝ) x - (F : R3 → ℝ) x := h1
      rw [h1', h2, h3]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [Real.dist_eq, hinner_eq]
    have hcs := abs_real_inner_le_norm (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ)
    have hnorm_lt : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ < ε / Mφ := by
      have hlt : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ ^ 2 < (ε / Mφ) ^ 2 := by
        rwa [hsub_norm]
      nlinarith only [hlt, norm_nonneg (hs_mem.toLp (sinePartialSumR L c N) - F), div_pos hε hMφ]
    calc |inner ℝ (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ)|
        ≤ ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ * ‖hφ_mem.toLp φ‖ := hcs
      _ ≤ ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ * Mφ :=
          mul_le_mul_of_nonneg_left (by dsimp only [Mφ]; linarith) (norm_nonneg _)
      _ < (ε / Mφ) * Mφ := mul_lt_mul_of_pos_right hnorm_lt hMφ
      _ = ε := div_mul_cancel₀ ε hMφ.ne'
  have ht_diff : Tendsto (fun N =>
      (∫ x in boxSetND e3 L, ∑ i : Fin 3, gradVec (specApprox3DR L c N) x i * gradVec φ x i) -
      (∫ x in boxSetND e3 L, sinePartialSumR L c N x * φ x)) atTop (𝓝 0) := by
    have h0 : (∫ x in boxSetND e3 L,
        ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) -
        (∫ x in boxSetND e3 L, (F : R3 → ℝ) x * φ x) = 0 :=
      sub_eq_zero.mpr (hweak φ hφ2 (vanishesFiveUnmeasuredFaces3D_frontTest3D_zero hL k))
    rw [← h0]; exact ht1.sub ht2
  refine ht_diff.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨max (k 0) (k 1) + 1, fun N hN => ?_⟩
  have hkN : k ∈ cubeFinset2 N := by
    rw [mem_cubeFinset2_iff]; intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
  exact (frontCoeffR_eq_bulk_diff hL c hkN).symm

private lemma tendsto_singleFace_sq_specApprox3DR_zero {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {F : Lp ℝ 2 (μBox3 L)}
    (hweak : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, (F : R3 → ℝ) x * φ x) :
    Tendsto (fun N => ∫ y in boxCube 2 L,
        (gradVec (specApprox3DR L (sineCoeffR L F) N) (boxPoint e3 0 (L / 2) y) 0) ^ 2)
      atTop (𝓝 0) := by
  let c := sineCoeffR L F
  have hmode_zero : ∀ k : Fin 2 → ℕ, Tendsto (fun N => frontCoeffR L c N 0 k) atTop (𝓝 0) :=
    tendsto_singleFace_frontCoeffR_zero hL hw hweak
  change Tendsto (fun N => ∫ y in boxCube 2 L,
      (gradVec (specApprox3DR L c N) (boxPoint e3 0 (L / 2) y) 0) ^ 2) atTop (𝓝 0)
  simp_rw [frontFace_integral_specApprox3DR_eq_sum hL c _ 0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_tail : ℝ := 4 * L / Real.pi ^ 2
  have hCt : 0 < C_tail := by positivity
  have hcsum := summable_sq_sineCoeffR hL F
  have hhas : Tendsto (fun K => ∑ m ∈ cubeFinset3 K, (c m) ^ 2) atTop
      (𝓝 (∑' m : Fin 3 → ℕ, (c m) ^ 2)) :=
    hcsum.hasSum.comp tendsto_cubeFinset3
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhas (ε / (2 * C_tail)) (by positivity)
  have htail_bd : ∀ N : ℕ, K ≤ N →
      ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 < ε / (2 * C_tail) := fun N hKN => by
    have hK0 := hK K le_rfl
    have hleN : ∑ m ∈ cubeFinset3 N, (c m) ^ 2 ≤ ∑' m : Fin 3 → ℕ, (c m) ^ 2 :=
      hcsum.sum_le_tsum (cubeFinset3 N) (fun _ _ => sq_nonneg _)
    have hleK : ∑ m ∈ cubeFinset3 K, (c m) ^ 2 ≤ ∑' m : Fin 3 → ℕ, (c m) ^ 2 :=
      hcsum.sum_le_tsum (cubeFinset3 K) (fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleK), neg_sub] at hK0
    rw [Finset.sum_sdiff_eq_sub (cubeFinset3_mono hKN)]
    linarith
  have hhead_tend : Tendsto (fun N => ∑ k ∈ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2)
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero_ksu (cubeFinset2 K) (fun k N => (frontCoeffR L c N 0 k) ^ 2)
      fun k _ => by
        have hsq := (hmode_zero k).pow 2
        rwa [zero_pow (by norm_num : 2 ≠ 0)] at hsq
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_tend (ε / 2) (by positivity)
  refine ⟨max K N₁, fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hN1N : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hhead : ∑ k ∈ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2 < ε / 2 := by
    have h := hN₁ N hN1N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    exact h
  have hsub2 : cubeFinset2 K ⊆ cubeFinset2 N := fun k hk => by
    rw [mem_cubeFinset2_iff] at hk ⊢; exact fun i => lt_of_lt_of_le (hk i) hKN
  have hsplit : ∑ k ∈ cubeFinset2 N, (frontCoeffR L c N 0 k) ^ 2 =
      (∑ k ∈ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2) +
      (∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub2]
  have htail : ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2 < ε / 2 := by
    calc ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N 0 k) ^ 2
        ≤ ∑ k ∈ cubeFinset2 N \ cubeFinset2 K,
            C_tail * ∑ n ∈ Finset.range N, (c ((0 : Fin 3).insertNth n k)) ^ 2 :=
          Finset.sum_le_sum fun k _ => sq_frontCoeffR_le hL c N 0 k
      _ = C_tail * ∑ k ∈ cubeFinset2 N \ cubeFinset2 K,
            ∑ n ∈ Finset.range N, (c ((0 : Fin 3).insertNth n k)) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ C_tail * ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hCt.le
          rw [← Finset.sum_product']
          have hinj : Set.InjOn
              (fun p : (Fin 2 → ℕ) × ℕ => (0 : Fin 3).insertNth (α := fun _ => ℕ) p.2 p.1)
              ↑((cubeFinset2 N \ cubeFinset2 K) ×ˢ Finset.range N) := by
            intro p₁ _ p₂ _ heq
            have hn : p₁.2 = p₂.2 := by have h := congr_fun heq 0; simpa using h
            have hk : p₁.1 = p₂.1 := by
              funext r; have h := congr_fun heq ((0 : Fin 3).succAbove r); simpa using h
            exact Prod.ext hk hn
          rw [← Finset.sum_image (f := fun m : Fin 3 → ℕ => (c m) ^ 2) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨⟨k, n⟩, hkn, rfl⟩
          simp only [Finset.mem_product, Finset.mem_sdiff, mem_cubeFinset2_iff,
            Finset.mem_range] at hkn
          rw [Finset.mem_sdiff, mem_cubeFinset3_iff, mem_cubeFinset3_iff]
          refine ⟨fun i => ?_, fun hall => hkn.1.2 fun r => by
            simpa using hall ((0 : Fin 3).succAbove r)⟩
          refine Fin.succAboveCases (0 : Fin 3) ?_ ?_ i
          · simpa using hkn.2
          · intro r; simpa using hkn.1.1 r
      _ < C_tail * (ε / (2 * C_tail)) := mul_lt_mul_of_pos_left (htail_bd N hKN) hCt
      _ = ε / 2 := by field_simp [hCt.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), hsplit]
  linarith

/-- **Complex Single-Face Spectral Approximant Package:**
Given `w_re, w_im ∈ H¹₀(Q_L)` and `F_re, F_im ∈ L²(Q_L; ℝ)` satisfying the weak Poisson equation
against every `φ ∈ C²(ℝ³, ℝ)` vanishing on ALL FIVE unmeasured faces, the smooth zero-boundary
spectral approximants `w_N := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im) N` satisfy:
1. `ContDiff ℝ 2 (w_N N)` and `VanishesOnBoxBdry3D L (w_N N)`,
2. `L²(Q_L)` value convergence `w_N → w_re + i w_im`,
3. `L²(Q_L)` Laplacian convergence `-Δ w_N → F_re + i F_im`,
4. Single-face normal-derivative vanishing `singleFaceBdryNormSq L (w_N N) → 0`. -/
theorem specApprox3DC_singleFace_package {L : ℝ} (hL : 0 < L)
    {w_re w_im : H1Box3 L} (hw_re : w_re ∈ H10Box3 L hL) (hw_im : w_im ∈ H10Box3 L hL)
    {F_re F_im : Lp ℝ 2 (μBox3 L)}
    (hweak_re : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, (F_re : R3 → ℝ) x * φ x)
    (hweak_im : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, (F_im : R3 → ℝ) x * φ x) :
    let wN := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im)
    (∀ N, ContDiff ℝ 2 (wN N)) ∧
    (∀ N, VanishesOnBoxBdry3D L (wN N)) ∧
    Tendsto (fun N => ∫ x in boxSetND e3 L,
        ‖wN N x - (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
          Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ x in boxSetND e3 L,
        ‖-laplacian (wN N) x - ((((F_re : R3 → ℝ) x : ℝ) : ℂ) +
          Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ))‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => singleFaceBdryNormSq L (wN N)) atTop (𝓝 0) := by
  intro wN
  let cr := sineCoeffR L F_re
  let ci := sineCoeffR L F_im
  have hcd_re : ∀ N, ContDiff ℝ 2 (specApprox3DR L cr N) := fun N => contDiff_specApprox3DR L cr N
  have hcd_im : ∀ N, ContDiff ℝ 2 (specApprox3DR L ci N) := fun N => contDiff_specApprox3DR L ci N
  have hcd_wN : ∀ N, ContDiff ℝ 2 (wN N) := fun N =>
    (Complex.ofRealCLM.contDiff.comp (hcd_re N)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hcd_im N)))
  have hbd_wN : ∀ N, VanishesOnBoxBdry3D L (wN N) := fun N j y _ => by
    have hz : ∀ (c : (Fin 3 → ℕ) → ℝ) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
        specApprox3DR L c N (boxPoint e3 j s y) = 0 := fun c s hs => by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm0 : sineMode3D L m (boxPoint e3 j s y) = 0 := by
        unfold sineMode3D
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [boxPoint_e3_apply_same]
        rcases hs with rfl | rfl
        · exact sineMode1D_pos_half hL (m j)
        · exact sineMode1D_neg_half L (m j)
      rw [hm0, mul_zero]
    exact ⟨by change ((specApprox3DR L cr N (boxPoint e3 j (L / 2) y) : ℝ) : ℂ) +
                Complex.I * ((specApprox3DR L ci N (boxPoint e3 j (L / 2) y) : ℝ) : ℂ) = 0
              rw [hz cr (L / 2) (Or.inl rfl), hz ci (L / 2) (Or.inl rfl)]; simp,
      by change ((specApprox3DR L cr N (boxPoint e3 j (-L / 2) y) : ℝ) : ℂ) +
                Complex.I * ((specApprox3DR L ci N (boxPoint e3 j (-L / 2) y) : ℝ) : ℂ) = 0
         rw [hz cr (-L / 2) (Or.inr rfl), hz ci (-L / 2) (Or.inr rfl)]; simp⟩
  refine ⟨hcd_wN, hbd_wN, ?_, ?_, ?_⟩
  · have hwm_re : ∀ m : Fin 3 → ℕ, (∫ x in boxSetND e3 L, ∑ i : Fin 3,
        (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
        ∫ x in boxSetND e3 L, (F_re : R3 → ℝ) x * sineMode3D L m x := fun m =>
      hweak_re (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
        (vanishesFiveUnmeasuredFaces3D_sineMode3D hL m)
    have hwm_im : ∀ m : Fin 3 → ℕ, (∫ x in boxSetND e3 L, ∑ i : Fin 3,
        (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
        ∫ x in boxSetND e3 L, (F_im : R3 → ℝ) x * sineMode3D L m x := fun m =>
      hweak_im (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
        (vanishesFiveUnmeasuredFaces3D_sineMode3D hL m)
    have ht_re := tendsto_embH1_specApprox3DR hL hw_re hwm_re
    have ht_im := tendsto_embH1_specApprox3DR hL hw_im hwm_im
    have h0_val : h1ValNormSq L 0 = 0 := by simp [h1ValNormSq]
    have hv_re : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N =>
          embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re)
          atTop (𝓝 0) := by simpa [sub_self] using ht_re.sub (tendsto_const_nhds (x := w_re))
      rw [← h0_val]; exact ((continuous_h1ValNormSq L).tendsto 0).comp hsub
    have hv_im : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N =>
          embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im)
          atTop (𝓝 0) := by simpa [sub_self] using ht_im.sub (tendsto_const_nhds (x := w_im))
      rw [← h0_val]; exact ((continuous_h1ValNormSq L).tendsto 0).comp hsub
    have hsum : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re) +
        h1ValNormSq L (embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im))
        atTop (𝓝 0) := by simpa using hv_re.add hv_im
    refine hsum.congr fun N => ?_
    have hval_int : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) (u : H1Box3 L),
        h1ValNormSq L (embH1 L hL g hg - u) =
          ∫ x in boxSetND e3 L, (g x - (u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := fun g hg u => by
      rw [h1ValNormSq_eq_int_ksu]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (embH1 L hL g hg).1 u.1,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).coeFn_toLp] with x h2 h3
      have h2' : ((embH1 L hL g hg - u).1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
          (embH1 L hL g hg).1 x - u.1 x := h2
      have h3' : ((embH1 L hL g hg).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 g x := h3
      rw [h2', h3']; simp [jet4]
    rw [hval_int _ _ w_re, hval_int _ _ w_im]
    have hi_re : IntegrableOn (fun x =>
        (specApprox3DR L cr N x - (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
        (boxSetND e3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (hcd_re N).continuous).sub
        (memLp_h1_coord_ksu L w_re 0)).integrable_sq
    have hi_im : IntegrableOn (fun x =>
        (specApprox3DR L ci N x - (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
        (boxSetND e3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (hcd_im N).continuous).sub
        (memLp_h1_coord_ksu L w_im 0)).integrable_sq
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    dsimp only [wN, specApprox3DC]
    have hdiff : ((specApprox3DR L cr N x : ℝ) : ℂ) +
        Complex.I * ((specApprox3DR L ci N x : ℝ) : ℂ) -
        (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
        Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) =
      ((specApprox3DR L cr N x - (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
        ((specApprox3DR L ci N x -
          (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiff, Complex.sq_norm, Complex.normSq_add_mul_I]
  · have ht_re := tendsto_sinePartialSumR_L2 hL F_re
    have ht_im := tendsto_sinePartialSumR_L2 hL F_im
    have hsum : Tendsto (fun N =>
        (∫ x in boxSetND e3 L, (sinePartialSumR L cr N x - (F_re : R3 → ℝ) x) ^ 2) +
        (∫ x in boxSetND e3 L, (sinePartialSumR L ci N x - (F_im : R3 → ℝ) x) ^ 2))
        atTop (𝓝 0) := by simpa using ht_re.add ht_im
    refine hsum.congr fun N => ?_
    have hlap_wN : ∀ x, -laplacian (wN N) x =
        ((sinePartialSumR L cr N x : ℝ) : ℂ) +
          Complex.I * ((sinePartialSumR L ci N x : ℝ) : ℂ) := fun x => by
      have hre_c : ContDiff ℝ 2 (fun z => (specApprox3DR L cr N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hcd_re N)
      have him_c : ContDiff ℝ 2 (fun z => (specApprox3DR L ci N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hcd_im N)
      have hlin : laplacian (wN N) x =
          laplacian (fun z => (specApprox3DR L cr N z : ℂ)) x +
            Complex.I * laplacian (fun z => (specApprox3DR L ci N z : ℂ)) x := by
        rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
          laplacian_eq_sum_dirDeriv2 e3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← dirDeriv_dirDeriv_ksu j (hcd_wN N) x, ← dirDeriv_dirDeriv_ksu j hre_c x,
          ← dirDeriv_dirDeriv_ksu j him_c x]
        have hfun : dirDeriv e3 j (wN N) = fun z =>
            dirDeriv e3 j (fun y => (specApprox3DR L cr N y : ℂ)) z +
              Complex.I * dirDeriv e3 j (fun y => (specApprox3DR L ci N y : ℂ)) z :=
            funext fun z => by
          change dirDeriv e3 j (fun y => (specApprox3DR L cr N y : ℂ) +
              Complex.I * (specApprox3DR L ci N y : ℂ)) z = _
          rw [dirDeriv_add_ksu j (hre_c.differentiable (by norm_num) z)
              ((contDiff_const.mul him_c).differentiable (by norm_num) z),
            dirDeriv_const_mul_ksu Complex.I j (him_c.differentiable (by norm_num) z)]
        rw [hfun]
        have hd1 := (contDiff_dirDeriv_ksu j hre_c).differentiable one_ne_zero x
        have hd2 := (contDiff_dirDeriv_ksu j him_c).differentiable one_ne_zero x
        rw [dirDeriv_add_ksu j hd1 (hd2.const_mul Complex.I),
          dirDeriv_const_mul_ksu Complex.I j hd2]
      rw [hlin]
      have hr := neg_laplacian_specApprox3DR_complex hL cr N x
      have hi := neg_laplacian_specApprox3DR_complex hL ci N x
      linear_combination hr + Complex.I * hi
    have hi_re : IntegrableOn (fun x => (sinePartialSumR L cr N x - (F_re : R3 → ℝ) x) ^ 2)
        (boxSetND e3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (continuous_finsetSum_ksu _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)).sub
        (Lp.memLp F_re)).integrable_sq
    have hi_im : IntegrableOn (fun x => (sinePartialSumR L ci N x - (F_im : R3 → ℝ) x) ^ 2)
        (boxSetND e3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (continuous_finsetSum_ksu _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)).sub
        (Lp.memLp F_im)).integrable_sq
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    rw [hlap_wN x]
    have hdiff : ((sinePartialSumR L cr N x : ℝ) : ℂ) +
        Complex.I * ((sinePartialSumR L ci N x : ℝ) : ℂ) -
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) =
      ((sinePartialSumR L cr N x - (F_re : R3 → ℝ) x : ℝ) : ℂ) +
        ((sinePartialSumR L ci N x - (F_im : R3 → ℝ) x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiff, Complex.sq_norm, Complex.normSq_add_mul_I]
  · have ht_re := tendsto_singleFace_sq_specApprox3DR_zero hL hw_re hweak_re
    have ht_im := tendsto_singleFace_sq_specApprox3DR_zero hL hw_im hweak_im
    have hsum : Tendsto (fun N =>
        (∫ y in boxCube 2 L, (gradVec (specApprox3DR L cr N) (boxPoint e3 0 (L / 2) y) 0) ^ 2) +
        (∫ y in boxCube 2 L, (gradVec (specApprox3DR L ci N) (boxPoint e3 0 (L / 2) y) 0) ^ 2))
        atTop (𝓝 0) := by simpa using ht_re.add ht_im
    refine hsum.congr fun N => ?_
    unfold singleFaceBdryNormSq
    have hdir : ∀ x : R3, dirDeriv e3 0 (wN N) x =
        ((gradVec (specApprox3DR L cr N) x 0 : ℝ) : ℂ) +
          ((gradVec (specApprox3DR L ci N) x 0 : ℝ) : ℂ) * Complex.I := fun x => by
      have hre_c : ContDiff ℝ 1 (fun z => (specApprox3DR L cr N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hcd_re N).of_le (by norm_num))
      have him_c : ContDiff ℝ 1 (fun z => (specApprox3DR L ci N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hcd_im N).of_le (by norm_num))
      change dirDeriv e3 0 (fun z => (specApprox3DR L cr N z : ℂ) +
          Complex.I * (specApprox3DR L ci N z : ℂ)) x = _
      rw [dirDeriv_add_ksu 0 (hre_c.differentiable one_ne_zero x)
          ((contDiff_const.mul him_c).differentiable one_ne_zero x),
        dirDeriv_const_mul_ksu Complex.I 0 (him_c.differentiable one_ne_zero x),
        dirDeriv_ofReal_ksu (((hcd_re N).of_le (by norm_num)).differentiable one_ne_zero x) 0,
        dirDeriv_ofReal_ksu (((hcd_im N).of_le (by norm_num)).differentiable one_ne_zero x) 0]
      have hg : ∀ f : R3 → ℝ, dR3 0 f x = gradVec f x 0 := fun f => by
        unfold dR3 gradVec; congr 1; simp [e3]
      rw [hg, hg]; ring
    have hbp_c := continuous_boxPoint e3 0 (L / 2)
    have hi_re : IntegrableOn
        (fun y => (gradVec (specApprox3DR L cr N) (boxPoint e3 0 (L / 2) y) 0) ^ 2)
        (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L
        (((continuous_gradVec_coord_h1 ((hcd_re N).of_le (by norm_num)) 0).comp hbp_c).pow 2)
    have hi_im : IntegrableOn
        (fun y => (gradVec (specApprox3DR L ci N) (boxPoint e3 0 (L / 2) y) 0) ^ 2)
        (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L
        (((continuous_gradVec_coord_h1 ((hcd_im N).of_le (by norm_num)) 0).comp hbp_c).pow 2)
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    rw [hdir, Complex.sq_norm, Complex.normSq_add_mul_I]

private lemma h1ValNormSq_h1MulSmooth_sqrt_le_ksu {L C_max : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x) (hC : ∀ x, γ x ≤ C_max)
    (W : H1Box3 L) :
    let hs : ContDiff ℝ 2 (fun x => Real.sqrt (γ x)) := by
      rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
    h1ValNormSq L (h1MulSmooth L hs W) ≤ C_max * h1ValNormSq L W := by
  intro hs
  rw [h1ValNormSq_eq_int_ksu, h1ValNormSq_eq_int_ksu, ← integral_const_mul]
  have hint_l : Integrable (fun x =>
      (((h1MulSmooth L hs W).1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) :=
    (memLp_h1_coord_ksu L (h1MulSmooth L hs W) 0).integrable_sq
  have hint_r : Integrable (fun x =>
      C_max * ((W.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) :=
    (memLp_h1_coord_ksu L W 0).integrable_sq.const_mul C_max
  refine integral_mono_ae hint_l hint_r ?_
  filter_upwards [h1MulSmooth_coeFn_ae L hs W] with x hx
  change (((h1MulSmooth L hs W).1 : R3 → EuclideanSpace ℝ (Fin 4)) x 0) ^ 2 ≤ _
  rw [hx]; simp only [jet4Mul, WithLp.ofLp_toLp, Fin.cases_zero, mul_pow,
    Real.sq_sqrt (hγpos x).le]
  exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)

/-- Weak `H¹` Liouville lifting package for a forward smooth KSU CGO quasimode `v₁` (`q₁`) under
ONLY single-face DtN equality `HasEqualWeakH1SingleFaceDtN`:
constructs `w = u₂_w - u₁_w ∈ H¹₀(Q_L)` and `F = q₁ u₁_w - q₂ u₂_w ∈ L²(Q_L)` satisfying the
weak single-face Poisson equation against all `φ ∈ C²` vanishing on the 5 unmeasured faces,
the `L²` approximation bound `∫ ‖u₁_w - v₁‖² ≤ C_max² (L⁴ / (144 c_min²)) η₁`, and the a.e.
identity `F + q₂ w = (q₁ - q₂) u₁_w`. -/
private lemma ksu_forward_lift_approx_L2_3D {X : Set R3} {R L c_min C_max M η₁ : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) (_hM : 0 ≤ M)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hdtn : HasEqualWeakH1SingleFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {v₁ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁)
    (hres : ∫ x in boxSetND e3 L, ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 ≤ η₁) :
    ∃ (w_re w_im : H1Box3 L) (F_re F_im : Lp ℝ 2 (μBox3 L)) (u₁_re u₁_im : H1Box3 L),
      w_re ∈ H10Box3 L hL ∧ w_im ∈ H10Box3 L hL ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_re : R3 → ℝ) x * φ x) ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_im : R3 → ℝ) x * φ x) ∧
      (∫ x in boxSetND e3 L,
          ‖((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₁ x‖ ^ 2 ≤
        C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)) * η₁) ∧
      (∀ᵐ x ∂(μBox3 L),
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
          liouvillePotentialReal γ₂ x *
            ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) =
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          ((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ))) := by
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  let s₁ : R3 → ℝ := fun x => Real.sqrt (γ₁ x)
  let s₂ : R3 → ℝ := fun x => Real.sqrt (γ₂ x)
  have hs₁ : ContDiff ℝ 2 s₁ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₁.contDiffAt (hγ₁pos z).ne'
  have hs₂ : ContDiff ℝ 2 s₂ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₂.contDiffAt (hγ₂pos z).ne'
  let u₁ : R3 → ℂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
  have hu₁ : ContDiff ℝ 2 u₁ :=
    ((contDiff_realCondSqrt hγ₁ hγ₁pos).inv fun x => realCondSqrt_ne_zero hγ₁pos x).mul hv₁
  let g_re : R3 → ℝ := fun x => (u₁ x).re
  let g_im : R3 → ℝ := fun x => (u₁ x).im
  have hg_re : ContDiff ℝ 2 g_re := Complex.reCLM.contDiff.comp hu₁
  have hg_im : ContDiff ℝ 2 g_im := Complex.imCLM.contDiff.comp hu₁
  let G_re := embH1 L hL g_re (hg_re.of_le (by norm_num))
  let G_im := embH1 L hL g_im (hg_im.of_le (by norm_num))
  let U₁_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_re
  let U₁_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_im
  let U₂_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_re
  let U₂_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_im
  let u₁_re := h1MulSmooth L hs₁ U₁_re
  let u₁_im := h1MulSmooth L hs₁ U₁_im
  let u₂_re := h1MulSmooth L hs₂ U₂_re
  let u₂_im := h1MulSmooth L hs₂ U₂_im
  let w_re := u₂_re - u₁_re
  let w_im := u₂_im - u₁_im
  have hs_out : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ X →
      ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → Real.sqrt (γ x) = 1 := fun {γ} hs x hx => by
    have h0 : γ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) fun h => hx (hXsub (hs h))
    rw [show γ x = 1 by linarith, Real.sqrt_one]
  have hw_H10 : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g),
      h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) (embH1 L hL g (hg.of_le (by norm_num)))) -
      h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (embH1 L hL g (hg.of_le (by norm_num)))) ∈
        H10Box3 L hL := by
    intro g hg
    let G := embH1 L hL g (hg.of_le (by norm_num))
    let U₁ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) G
    let U₂ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) G
    have h1 : h1MulSmooth L hs₁ (U₁ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₁ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
    have h2 : h1MulSmooth L hs₂ (U₂ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₂ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
    have hbdry : VanishesBoxBdryR L (fun x => s₂ x * g x - s₁ x * g x) := fun j y _ => by
      have hz : ∀ t : ℝ, |t| = L / 2 →
          s₂ (boxPoint e3 j t y) * g (boxPoint e3 j t y) -
            s₁ (boxPoint e3 j t y) * g (boxPoint e3 j t y) = 0 := fun t ht => by
        have hnot : boxPoint e3 j t y ∉ Metric.closedBall (0 : R3) R := fun hm => by
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          have hc := abs_real_inner_le_norm (e3 j) (boxPoint e3 j t y)
          rw [boxPoint_inner_same, ht, e3.orthonormal.1 j, one_mul] at hc; linarith
        dsimp only [s₁, s₂]; rw [hs_out hsupp₁ _ hnot, hs_out hsupp₂ _ hnot]; ring
      exact ⟨hz (L / 2) (abs_of_pos (by linarith)),
        hz (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
    have h3 : h1MulSmooth L hs₂ G - h1MulSmooth L hs₁ G ∈ H10Box3 L hL := by
      rw [h1MulSmooth_embH1 hL hs₁ (hg.of_le (by norm_num)),
        h1MulSmooth_embH1 hL hs₂ (hg.of_le (by norm_num)), ← embH1_sub]
      exact embH1_mem_H10Box3 hL ((hs₂.mul hg).sub (hs₁.mul hg)) hbdry
    have heq : h1MulSmooth L hs₂ U₂ - h1MulSmooth L hs₁ U₁ =
        h1MulSmooth L hs₂ (U₂ - G) - h1MulSmooth L hs₁ (U₁ - G) +
          (h1MulSmooth L hs₂ G - h1MulSmooth L hs₁ G) := by
      rw [h1MulSmooth_sub, h1MulSmooth_sub]; abel
    rw [heq]
    exact (H10Box3 L hL).add_mem ((H10Box3 L hL).sub_mem h2 h1) h3
  have hqR_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialR γ) := fun {γ} hγ hγp => by
    have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
    rw [funext h1]
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))
  have hqR_le : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ x, |liouvillePotentialR γ x| ≤ M :=
    fun {γ} hγ hγp hle x => by
      have h := hle x
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
  have hmem_F : ∀ (a b : H1Box3 L),
      MemLp (fun x => liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
        liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L) :=
      fun a b => by
    have hmul : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ (v : H1Box3 L),
        MemLp (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L)
        := fun {γ} hγ hγp hle v => by
      refine ((memLp_h1_coord_ksu L v 0).norm.const_mul M).mono'
        ((hqR_cont hγ hγp).aestronglyMeasurable.mul
          (memLp_h1_coord_ksu L v 0).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hqR_le hγ hγp hle x) (abs_nonneg _)
    exact (hmul hγ₁ hγ₁pos hq₁_le a).sub (hmul hγ₂ hγ₂pos hq₂_le b)
  let F_re : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_re u₂_re).toLp _
  let F_im : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_im u₂_im).toLp _
  have hweak_gen : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (φ : R3 → ℝ),
      ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      let G := embH1 L hL g (hg.of_le (by norm_num))
      let a := h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
      let b := h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, ((b - a).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x := by
    intro g hg φ hφ hfive G a b
    have h1 := weak_liouville_pairing_H1 hXsub hRL hL hc_min hγ₁ hbnd₁ hsupp₁ G hφ
    have h2 := weak_liouville_pairing_H1 hXsub hRL hL hc_min hγ₂ hbnd₂ hsupp₂ G hφ
    have heq_dtn := hdtn g φ hg hφ hfive
    have hsub_eq : (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) =
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      dsimp only [a, b, G, s₁, s₂] at h1 h2 heq_dtn ⊢; linarith
    have hint_g : ∀ (v : H1Box3 L), Integrable (fun x =>
        ∑ k : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (μBox3 L) := by
      intro v
      have hk : ∀ k : Fin 3, Integrable (fun x =>
          (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (μBox3 L) := fun k =>
        (memLp_h1_coord_ksu L v k.succ).integrable_mul
          (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) k))
      have heq : (fun x => ∑ k : Fin 3,
            (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) =
          fun x => ((v.1 x : EuclideanSpace ℝ (Fin 4)) (0 : Fin 3).succ * gradVec φ x 0 +
            (v.1 x : EuclideanSpace ℝ (Fin 4)) (1 : Fin 3).succ * gradVec φ x 1) +
            (v.1 x : EuclideanSpace ℝ (Fin 4)) (2 : Fin 3).succ * gradVec φ x 2 :=
        funext fun x => by rw [Fin.sum_univ_three]
      rw [heq]; exact ((hk 0).add (hk 1)).add (hk 2)
    have hint_p : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ (v : H1Box3 L),
        Integrable (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x)
          (μBox3 L) := fun {γ} hγ hγp _ v =>
      ((memLp_h1_coord_ksu L v 0).integrable_mul
        (memLp_two_μBox3_of_continuous L ((hqR_cont hγ hγp).mul hφ.continuous))).congr
          (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hlhs : (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, ((b - a).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) := by
      rw [← integral_sub (hint_g b) (hint_g a)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub b.1 a.1] with x hx
      have hx' : ((b - a).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = b.1 x - a.1 x := hx
      rw [hx', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((b.1 x k.succ - a.1 x k.succ) * gradVec φ x k) = _; ring
    have hrhs : (∫ x in boxSetND e3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x) =
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      rw [← integral_sub (hint_p hγ₁ hγ₁pos hq₁_le a) (hint_p hγ₂ hγ₂pos hq₂_le b)]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_F a b).coeFn_toLp] with x hx
      rw [hx]; ring
    rw [hlhs, hrhs, hsub_eq]
  refine ⟨w_re, w_im, F_re, F_im, u₁_re, u₁_im, hw_H10 hg_re, hw_H10 hg_im,
    fun φ hφ hf => hweak_gen hg_re φ hφ hf, fun φ hφ hf => hweak_gen hg_im φ hφ hf, ?_, ?_⟩
  · have hv₁_re : ContDiff ℝ 1 (fun x => (v₁ x).re) :=
      Complex.reCLM.contDiff.comp (hv₁.of_le (by norm_num))
    have hv₁_im : ContDiff ℝ 1 (fun x => (v₁ x).im) :=
      Complex.imCLM.contDiff.comp (hv₁.of_le (by norm_num))
    have hs1_mul_re : (fun x => s₁ x * g_re x) = fun x => (v₁ x).re := funext fun x => by
      have hmul : ((s₁ x : ℝ) : ℂ) * u₁ x = v₁ x := by
        dsimp only [u₁, s₁]; unfold realCondSqrt
        have hne : ((Real.sqrt (γ₁ x) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₁pos x)).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simpa [g_re] using congrArg Complex.re hmul
    have hs1_mul_im : (fun x => s₁ x * g_im x) = fun x => (v₁ x).im := funext fun x => by
      have hmul : ((s₁ x : ℝ) : ℂ) * u₁ x = v₁ x := by
        dsimp only [u₁, s₁]; unfold realCondSqrt
        have hne : ((Real.sqrt (γ₁ x) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₁pos x)).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simpa [g_im] using congrArg Complex.im hmul
    have hdiff_re : u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re =
        h1MulSmooth L hs₁ (U₁_re - G_re) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₁ (hg_re.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs1_mul_re]
    have hdiff_im : u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im =
        h1MulSmooth L hs₁ (U₁_im - G_im) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₁ (hg_im.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs1_mul_im]
    have hL2_eq : ∫ x in boxSetND e3 L,
          ‖((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₁ x‖ ^ 2 =
        h1ValNormSq L (u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re) +
          h1ValNormSq L (u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im) := by
      rw [h1ValNormSq_eq_int_ksu, h1ValNormSq_eq_int_ksu]
      have hi1 :=
        (memLp_h1_coord_ksu L (u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re) 0).integrable_sq
      have hi2 :=
        (memLp_h1_coord_ksu L (u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im) 0).integrable_sq
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁_re.1 (embH1 L hL (fun x => (v₁ x).re) hv₁_re).1,
        Lp.coeFn_sub u₁_im.1 (embH1 L hL (fun x => (v₁ x).im) hv₁_im).1,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).coeFn_toLp] with x hr hi hvr hvi
      have hre_x : ((u₁_re - embH1 L hL (fun z => (v₁ z).re) hv₁_re).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₁ x).re := by
        change ((u₁_re.1 - (embH1 L hL (fun z => (v₁ z).re) hv₁_re).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hr, Pi.sub_apply]
        change (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).toLp (jet4 _) x 0) = _
        rw [hvr]; simp [jet4]
      have him_x : ((u₁_im - embH1 L hL (fun z => (v₁ z).im) hv₁_im).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₁ x).im := by
        change ((u₁_im.1 - (embH1 L hL (fun z => (v₁ z).im) hv₁_im).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hi, Pi.sub_apply]
        change (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).toLp (jet4 _) x 0) = _
        rw [hvi]; simp [jet4]
      rw [hre_x, him_x, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hdiv_res : ∫ x in boxSetND e3 L,
        ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2 ≤ C_max * η₁ := by
      have hliouv : ∀ x : R3, divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x =
          -(realCondSqrt γ₁ x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) :=
        fun x => by
        have h1 := divAnisoOpND_isoMat3_liouville hγ₁ hγ₁pos hv₁ x
        linear_combination h1
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2 ≤
            C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 := fun x _ => by
        rw [hliouv x, norm_neg, norm_mul, mul_pow]
        have hsq : ‖realCondSqrt γ₁ x‖ ^ 2 = γ₁ x := by
          unfold realCondSqrt
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hγ₁pos x).le]
        rw [hsq]
        exact mul_le_mul_of_nonneg_right (hbnd₁ x).2 (sq_nonneg _)
      have hq₁_c : Continuous (liouvillePotentialReal γ₁) := by
        have hsc := contDiff_realCondSqrt hγ₁ hγ₁pos
        have hl : Continuous (laplacian (realCondSqrt γ₁)) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ₁))]
          exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
        exact hl.div hsc.continuous (realCondSqrt_ne_zero hγ₁pos)
      have hlap_v1_c : Continuous (laplacian v₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
        exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hv₁
      have hr_c : Continuous (fun x => -laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x) :=
        hlap_v1_c.neg.add (hq₁_c.mul hv₁.continuous)
      have hl_c : Continuous (fun x => ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2) := by
        rw [show (fun x => ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2) =
            fun x => ‖-(realCondSqrt γ₁ x * (-laplacian v₁ x +
              liouvillePotentialReal γ₁ x * v₁ x))‖ ^ 2 from funext fun x => by rw [hliouv x]]
        exact (((contDiff_realCondSqrt hγ₁ hγ₁pos).continuous.mul hr_c).neg.norm).pow 2
      have hi_r : IntegrableOn (fun x =>
          C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2)
          (boxSetND e3 L) volume :=
        (integrableOn_box3_R_ksu (L := L) (g := fun x =>
          ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2) (hr_c.norm.pow 2)).const_mul _
      calc ∫ x in boxSetND e3 L, ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2
          ≤ ∫ x in boxSetND e3 L,
              C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := L) hl_c) hi_r
              (measurableSet_boxSetND e3 L) hpt
        _ = C_max * (∫ x in boxSetND e3 L,
              ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2) := integral_const_mul _ _
        _ ≤ C_max * η₁ := mul_le_mul_of_nonneg_left hres hCmax.le
    have hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 γ₁ x i j) := fun i j => by
      unfold isoMat3; by_cases h : i = j <;> simp [h, hγ₁, contDiff_const]
    have hap := aniso_box_H1_apriori_est_weak_C hL hc_min hA₁ (isAnisoElliptic_isoMat3 hbnd₁) hu₁
    have hgrad_le : h1GradNormSq L (U₁_re - G_re) + h1GradNormSq L (U₁_im - G_im) ≤
        (L ^ 2 / (12 * c_min ^ 2)) * (C_max * η₁) :=
      hap.trans (mul_le_mul_of_nonneg_left hdiv_res (by positivity))
    have hval_re := (h1ValNormSq_h1MulSmooth_sqrt_le_ksu hγ₁ hγ₁pos (fun x => (hbnd₁ x).2)
      (U₁_re - G_re)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁) G_re)) hCmax.le)
    have hval_im := (h1ValNormSq_h1MulSmooth_sqrt_le_ksu hγ₁ hγ₁pos (fun x => (hbnd₁ x).2)
      (U₁_im - G_im)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁) G_im)) hCmax.le)
    rw [hL2_eq, hdiff_re, hdiff_im]
    calc h1ValNormSq L (h1MulSmooth L hs₁ (U₁_re - G_re)) +
          h1ValNormSq L (h1MulSmooth L hs₁ (U₁_im - G_im))
        ≤ C_max * (L ^ 2 / 12 * h1GradNormSq L (U₁_re - G_re)) +
          C_max * (L ^ 2 / 12 * h1GradNormSq L (U₁_im - G_im)) := add_le_add hval_re hval_im
      _ = C_max * (L ^ 2 / 12) *
            (h1GradNormSq L (U₁_re - G_re) + h1GradNormSq L (U₁_im - G_im)) := by ring
      _ ≤ C_max * (L ^ 2 / 12) * ((L ^ 2 / (12 * c_min ^ 2)) * (C_max * η₁)) :=
            mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)) * η₁ := by ring
  · filter_upwards [(hmem_F u₁_re u₂_re).coeFn_toLp, (hmem_F u₁_im u₂_im).coeFn_toLp,
      Lp.coeFn_sub u₂_re.1 u₁_re.1, Lp.coeFn_sub u₂_im.1 u₁_im.1] with x hFr hFi hwr hwi
    change ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
        liouvillePotentialReal γ₂ x *
          ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) = _
    have hwr0 : (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₂_re.1 - u₁_re.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwr, Pi.sub_apply]; rfl
    have hwi0 : (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₂_im.1 - u₁_im.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwi, Pi.sub_apply]; rfl
    rw [hFr, hFi, hwr0, hwi0, liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
      liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x]
    push_cast; ring

/-- Helper: Cauchy–Schwarz on a 2D box face `boxCube 2 L` for complex continuous functions. -/
private lemma norm_setIntegral_mul_le_boxCube {L : ℝ} {f g : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ y in boxCube 2 L, f y * g y‖ ≤
      Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) * Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  have hmem : ∀ {h : (Fin 2 → ℝ) → ℂ}, Continuous h →
      MemLp h 2 (volume.restrict (boxCube 2 L)) := fun {h} hh => by
    have hsq : IntegrableOn (fun y => ‖h y‖ ^ 2) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L (hh.norm.pow 2)
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mpr hsq
  have hf_m := hmem hf
  have hg_m := hmem hg
  have hfg_m : Integrable (fun y => ‖f y‖ * ‖g y‖) (volume.restrict (boxCube 2 L)) :=
    hf_m.norm.integrable_mul hg_m.norm
  have hcs_real : ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ ≤
      Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) * Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
    let fl := hf_m.norm.toLp (fun y => ‖f y‖)
    let gl := hg_m.norm.toLp (fun y => ‖g y‖)
    have hinner : inner ℝ fl gl = ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_m.norm.coeFn_toLp, hg_m.norm.coeFn_toLp] with y h1 h2
      rw [h1, h2]; simp [mul_comm]
    have hnf : ‖fl‖ ^ 2 = ∫ y in boxCube 2 L, ‖f y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_m.norm.coeFn_toLp] with y h1; rw [h1]; simp [sq]
    have hng : ‖gl‖ ^ 2 = ∫ y in boxCube 2 L, ‖g y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_m.norm.coeFn_toLp] with y h1; rw [h1]; simp [sq]
    have hcs := abs_real_inner_le_norm fl gl
    rw [hinner] at hcs
    have hnf' : ‖fl‖ = Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) := by
      rw [← hnf, Real.sqrt_sq (norm_nonneg _)]
    have hng' : ‖gl‖ = Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
      rw [← hng, Real.sqrt_sq (norm_nonneg _)]
    rw [hnf', hng'] at hcs
    exact (le_abs_self _).trans hcs
  calc ‖∫ y in boxCube 2 L, f y * g y‖
      ≤ ∫ y in boxCube 2 L, ‖f y * g y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ := by
        refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => norm_mul _ _
    _ ≤ _ := hcs_real

/-- Helper: Cauchy–Schwarz on `boxSetND e3 L` for any two `L²(μBox3 L)` functions. -/
private lemma norm_setIntegral_mul_le_box3_L2 {L : ℝ} {f g : R3 → ℂ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    ‖∫ x in boxSetND e3 L, f x * g x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
  let fl := hf.norm.toLp (fun x => ‖f x‖)
  let gl := hg.norm.toLp (fun x => ‖g x‖)
  have hinner : inner ℝ fl gl = ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have hnf : ‖fl‖ ^ 2 = ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp] with x h1; rw [h1]; simp [sq]
  have hng : ‖gl‖ ^ 2 = ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.norm.coeFn_toLp] with x h1; rw [h1]; simp [sq]
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm fl gl)
  rw [hinner, ← Real.sqrt_sq (norm_nonneg fl), ← Real.sqrt_sq (norm_nonneg gl), hnf, hng] at hcs
  calc ‖∫ x in boxSetND e3 L, f x * g x‖
      ≤ ∫ x in boxSetND e3 L, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ :=
        setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => norm_mul _ _
    _ ≤ _ := hcs

/-- Helper: boundary-flux bound splitting the single measured face `{x 0 = +L/2}` from the
5 unmeasured faces, pairing `wN` (with `wN = 0` on `∂Q_L`) against `u₂` using the `e^{±τ φ_-}`
Carleman weights on the 5 unmeasured faces. -/
private lemma ksu_boundary_flux_bound_3D {L a m c₀ τ : ℝ} (_hL : 0 < L) (hm : 0 < m) (hma : m < a)
    {wN u₂ : R3 → ℂ} (hwN : ContDiff ℝ 2 wN) (hbdry : VanishesOnBoxBdry3D L wN)
    (hu₂ : ContDiff ℝ 2 u₂) :
    ‖boxBoundaryFluxND e3 L wN u₂‖ ≤
      Real.sqrt (singleFaceBdryNormSq L wN) *
        Real.sqrt (∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) +
      5 * Real.sqrt (unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN) *
        Real.sqrt (fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂) := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  have hφ_c : Continuous φ_m := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
  have hface_wr : ∀ j : Fin 3, ∫ y in boxCube 2 L, boxFaceWronskian e3 L wN u₂ j y =
      (∫ y in boxCube 2 L, -(dirDeriv e3 j wN (boxPoint e3 j (L / 2) y) *
        u₂ (boxPoint e3 j (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y) *
        u₂ (boxPoint e3 j (-L / 2) y)) := fun j => by
    have hcongr : ∫ y in boxCube 2 L, boxFaceWronskian e3 L wN u₂ j y =
        ∫ y in boxCube 2 L,
          (-(dirDeriv e3 j wN (boxPoint e3 j (L / 2) y) * u₂ (boxPoint e3 j (L / 2) y)) +
            dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y) * u₂ (boxPoint e3 j (-L / 2) y)) := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
      have hyIcc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) := fun i =>
        ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
      obtain ⟨hp, hm0⟩ := hbdry j y hyIcc
      unfold boxFaceWronskian
      rw [hp, hm0]; ring
    rw [hcongr]
    have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    have hi : ∀ s : ℝ, IntegrableOn (fun y =>
        dirDeriv e3 j wN (boxPoint e3 j s y) * u₂ (boxPoint e3 j s y)) (boxCube 2 L) volume :=
      fun s => ((((continuous_dirDeriv e3 j (hwN.of_le (by norm_num))).comp
        (continuous_boxPoint e3 j s)).mul (hu₂.continuous.comp
        (continuous_boxPoint e3 j s))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub2
    exact integral_add (hi (L / 2)).neg (hi (-L / 2))
  have hface_unmeas : ∀ (j : Fin 3) (s : ℝ),
      ‖∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j s y) * u₂ (boxPoint e3 j s y)‖ ≤
        Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (2 * τ * φ_m (boxPoint e3 j s y)) *
            ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2) *
        Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (-2 * τ * φ_m (boxPoint e3 j s y)) *
            ‖u₂ (boxPoint e3 j s y)‖ ^ 2) := fun j s => by
    let f : (Fin 2 → ℝ) → ℂ := fun y =>
      ((Real.exp (τ * φ_m (boxPoint e3 j s y)) : ℝ) : ℂ) * dirDeriv e3 j wN (boxPoint e3 j s y)
    let g : (Fin 2 → ℝ) → ℂ := fun y =>
      ((Real.exp (-τ * φ_m (boxPoint e3 j s y)) : ℝ) : ℂ) * u₂ (boxPoint e3 j s y)
    have hbp := continuous_boxPoint e3 j s
    have hf_c : Continuous f :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (hφ_c.comp hbp)))).mul
        ((continuous_dirDeriv e3 j (hwN.of_le (by norm_num))).comp hbp)
    have hg_c : Continuous g :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (hφ_c.comp hbp)))).mul (hu₂.continuous.comp hbp)
    have hprod : ∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j s y) * u₂ (boxPoint e3 j s y) =
        ∫ y in boxCube 2 L, f y * g y := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [f, g]
      have hc : ((Real.exp (τ * φ_m (boxPoint e3 j s y)) : ℝ) : ℂ) *
          ((Real.exp (-τ * φ_m (boxPoint e3 j s y)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        have h0 : τ * φ_m (boxPoint e3 j s y) + -τ * φ_m (boxPoint e3 j s y) = 0 := by ring
        rw [h0, Real.exp_zero, Complex.ofReal_one]
      calc dirDeriv e3 j wN (boxPoint e3 j s y) * u₂ (boxPoint e3 j s y)
          = 1 * (dirDeriv e3 j wN (boxPoint e3 j s y) * u₂ (boxPoint e3 j s y)) := (one_mul _).symm
        _ = _ := by rw [← hc]; ring
    have hnf : ∫ y in boxCube 2 L, ‖f y‖ ^ 2 = ∫ y in boxCube 2 L,
        Real.exp (2 * τ * φ_m (boxPoint e3 j s y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [f]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hng : ∫ y in boxCube 2 L, ‖g y‖ ^ 2 = ∫ y in boxCube 2 L,
        Real.exp (-2 * τ * φ_m (boxPoint e3 j s y)) * ‖u₂ (boxPoint e3 j s y)‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [g]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hprod, ← hnf, ← hng]
    exact norm_setIntegral_mul_le_boxCube hf_c hg_c
  have hmeas_face : ‖∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        u₂ (boxPoint e3 0 (L / 2) y))‖ ≤
      Real.sqrt (singleFaceBdryNormSq L wN) *
        Real.sqrt (∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) := by
    rw [integral_neg, norm_neg]
    exact norm_setIntegral_mul_le_boxCube
      ((continuous_dirDeriv e3 0 (hwN.of_le (by norm_num))).comp (continuous_boxPoint e3 0 (L / 2)))
      (hu₂.continuous.comp (continuous_boxPoint e3 0 (L / 2)))
  have hnn_u : ∀ (j : Fin 3) (s : ℝ), 0 ≤ ∫ y in boxCube 2 L,
      Real.exp (2 * τ * φ_m (boxPoint e3 j s y)) *
        ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2 := fun _ _ =>
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hnn_d : ∀ (j : Fin 3) (s : ℝ), 0 ≤ ∫ y in boxCube 2 L,
      Real.exp (-2 * τ * φ_m (boxPoint e3 j s y)) * ‖u₂ (boxPoint e3 j s y)‖ ^ 2 := fun _ _ =>
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  set U5 := unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN
  set D5 := fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂
  have h1_le : ∀ {a b : ℝ}, a ≤ U5 → b ≤ D5 →
      Real.sqrt a * Real.sqrt b ≤ Real.sqrt U5 * Real.sqrt D5 := fun ha hb =>
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h0m : ‖∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        u₂ (boxPoint e3 0 (-L / 2) y)‖ ≤ Real.sqrt U5 * Real.sqrt D5 :=
    (hface_unmeas 0 (-L / 2)).trans (h1_le
      (by dsimp only [U5]; unfold unmeasuredFiveFacesWeightedSq
          linarith only [hnn_u 1 (L / 2), hnn_u 1 (-L / 2), hnn_u 2 (L / 2), hnn_u 2 (-L / 2)])
      (by dsimp only [D5]; unfold fiveUnmeasuredFacesDualSq
          linarith only [hnn_d 1 (L / 2), hnn_d 1 (-L / 2), hnn_d 2 (L / 2), hnn_d 2 (-L / 2)]))
  have h1p : ‖∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
        u₂ (boxPoint e3 1 (L / 2) y))‖ ≤ Real.sqrt U5 * Real.sqrt D5 := by
    rw [integral_neg, norm_neg]
    exact (hface_unmeas 1 (L / 2)).trans (h1_le
      (by dsimp only [U5]; unfold unmeasuredFiveFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 1 (-L / 2), hnn_u 2 (L / 2), hnn_u 2 (-L / 2)])
      (by dsimp only [D5]; unfold fiveUnmeasuredFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 1 (-L / 2), hnn_d 2 (L / 2), hnn_d 2 (-L / 2)]))
  have h1m : ‖∫ y in boxCube 2 L, dirDeriv e3 1 wN (boxPoint e3 1 (-L / 2) y) *
        u₂ (boxPoint e3 1 (-L / 2) y)‖ ≤ Real.sqrt U5 * Real.sqrt D5 :=
    (hface_unmeas 1 (-L / 2)).trans (h1_le
      (by dsimp only [U5]; unfold unmeasuredFiveFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 1 (L / 2), hnn_u 2 (L / 2), hnn_u 2 (-L / 2)])
      (by dsimp only [D5]; unfold fiveUnmeasuredFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 1 (L / 2), hnn_d 2 (L / 2), hnn_d 2 (-L / 2)]))
  have h2p : ‖∫ y in boxCube 2 L, -(dirDeriv e3 2 wN (boxPoint e3 2 (L / 2) y) *
        u₂ (boxPoint e3 2 (L / 2) y))‖ ≤ Real.sqrt U5 * Real.sqrt D5 := by
    rw [integral_neg, norm_neg]
    exact (hface_unmeas 2 (L / 2)).trans (h1_le
      (by dsimp only [U5]; unfold unmeasuredFiveFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 1 (L / 2), hnn_u 1 (-L / 2), hnn_u 2 (-L / 2)])
      (by dsimp only [D5]; unfold fiveUnmeasuredFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 1 (L / 2), hnn_d 1 (-L / 2), hnn_d 2 (-L / 2)]))
  have h2m : ‖∫ y in boxCube 2 L, dirDeriv e3 2 wN (boxPoint e3 2 (-L / 2) y) *
        u₂ (boxPoint e3 2 (-L / 2) y)‖ ≤ Real.sqrt U5 * Real.sqrt D5 :=
    (hface_unmeas 2 (-L / 2)).trans (h1_le
      (by dsimp only [U5]; unfold unmeasuredFiveFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 1 (L / 2), hnn_u 1 (-L / 2), hnn_u 2 (L / 2)])
      (by dsimp only [D5]; unfold fiveUnmeasuredFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 1 (L / 2), hnn_d 1 (-L / 2), hnn_d 2 (L / 2)]))
  unfold boxBoundaryFluxND
  rw [Fin.sum_univ_three, hface_wr 0, hface_wr 1, hface_wr 2]
  have htri1 := norm_add_le
    ((∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        u₂ (boxPoint e3 0 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        u₂ (boxPoint e3 0 (-L / 2) y)) +
     ((∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
        u₂ (boxPoint e3 1 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 1 wN (boxPoint e3 1 (-L / 2) y) *
        u₂ (boxPoint e3 1 (-L / 2) y))))
    ((∫ y in boxCube 2 L, -(dirDeriv e3 2 wN (boxPoint e3 2 (L / 2) y) *
        u₂ (boxPoint e3 2 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 2 wN (boxPoint e3 2 (-L / 2) y) *
        u₂ (boxPoint e3 2 (-L / 2) y)))
  have htri2 := norm_add_le
    ((∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        u₂ (boxPoint e3 0 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        u₂ (boxPoint e3 0 (-L / 2) y)))
    ((∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
        u₂ (boxPoint e3 1 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 1 wN (boxPoint e3 1 (-L / 2) y) *
        u₂ (boxPoint e3 1 (-L / 2) y)))
  have ht0 := norm_add_le
    (∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
      u₂ (boxPoint e3 0 (L / 2) y)))
    (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
      u₂ (boxPoint e3 0 (-L / 2) y))
  have ht1 := norm_add_le
    (∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
      u₂ (boxPoint e3 1 (L / 2) y)))
    (∫ y in boxCube 2 L, dirDeriv e3 1 wN (boxPoint e3 1 (-L / 2) y) *
      u₂ (boxPoint e3 1 (-L / 2) y))
  have ht2 := norm_add_le
    (∫ y in boxCube 2 L, -(dirDeriv e3 2 wN (boxPoint e3 2 (L / 2) y) *
      u₂ (boxPoint e3 2 (L / 2) y)))
    (∫ y in boxCube 2 L, dirDeriv e3 2 wN (boxPoint e3 2 (-L / 2) y) *
      u₂ (boxPoint e3 2 (-L / 2) y))
  linarith only [htri1, htri2, ht0, ht1, ht2, hmeas_face, h0m, h1p, h1m, h2p, h2m]

/-- Helper (Step 5 of `ksu_single_face_moment_fourier_zero`): applies the single-face KSU
Carleman estimate to the smooth spectral approximant `wN_val` to obtain the `O(1/τ)` weighted
5-unmeasured-faces bound `unmeasuredFiveFacesWeightedSq ≤ C_unm / τ`. -/
private lemma ksu_moment_carleman_unm_bound
    {L a m c₀ M_q R_max T_max M_L1 E_max K_ap C₁ C_bulk C_unm τ η₁ δ_lap δ_val δ_sf : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hMq_pos : 0 < M_q) (hRmax_pos : 0 < R_max) (_hML1_pos : 0 < M_L1)
    (hEmax_pos : 0 < E_max) (hKap_pos : 0 < K_ap) (hC1_pos : 0 < C₁)
    (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hR_le : ∀ x ∈ closedBox3 L, ksuR hm hma x ≤ R_max)
    (hT_le : ∀ x ∈ closedBox3 L, |ksuLogR hm hma x| ≤ T_max)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ≤ 3 / 2)
    (hφ_ub : ∀ x ∈ closedBox3 L, Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) x) ≤ E_max)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    (hCbulk_eq : C_bulk = 8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
      (M_L1 ^ 2 * (volume (boxSetND e3 L)).toReal + C₁))
    (hCunm_eq : C_unm = (12 * C_bulk + 34) / L)
    (hδl_1 : δ_lap ≤ 1 / (2 * R_max ^ 2 * E_max))
    (hδv_1 : δ_val ≤ 1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))
    (hη1_1 : η₁ ≤ 1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))
    (hsf_1 : δ_sf ≤ 1 / (3 * (a - L / 2) * τ * E_max))
    {c s ξ : ℝ} {n : ℕ}
    (hLead1_bd : ∀ x ∈ closedBox3 L,
      ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ x‖ ≤ M_L1)
    {q₁ q₂ U₁ wN_val u₁_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x : R3, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x : R3, ‖q₂ x‖ ≤ M_q)
    (hU₁_cd : ContDiff ℝ 2 U₁)
    (hU₁_L2 : ∫ x in boxSetND e3 L,
      ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2 ≤ C₁ / τ ^ 2)
    (hwN_cd : ContDiff ℝ 2 wN_val) (hwN_bdry : VanishesOnBoxBdry3D L wN_val)
    (hu1w_mem : MemLp u₁_val 2 (μBox3 L))
    (hwN_sf_le : singleFaceBdryNormSq L wN_val ≤ δ_sf)
    (hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val)
    (hlift_err : ∫ x in boxSetND e3 L,
      ‖u₁_val x - (ksuLead1 hm hma c s ξ n τ x + U₁ x)‖ ^ 2 ≤ K_ap * η₁) :
    unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤ C_unm / τ := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set V_L : ℝ := (volume (boxSetND e3 L)).toReal
  let u₁ : R3 → ℂ := fun x => ksuLead1 hm hma c s ξ n τ x + U₁ x
  have hu₁_cd : ContDiff ℝ 2 u₁ := (contDiff_ksuLead1 hm hma c s ξ n τ).add hU₁_cd
  have hcarl := ksu_carleman_single_face_estimate_3D_complex hL hm hmL hma hc₀ hτ_pos hRmax_pos
    hR_le hφ_bd hτ_q hq₂_c (fun x _ => hq₂_le x) hwN_cd hwN_bdry
  have hbulk_nn : 0 ≤ (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
      Real.exp (2 * τ * φ_m x) * ‖wN_val x‖ ^ 2 / ksuR hm hma x ^ 2) :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ =>
      div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
  have hmeas_le1 : 3 * (a - L / 2) * τ *
      measuredSingleFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤ 1 := by
    have hmf_le : measuredSingleFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤
        E_max * singleFaceBdryNormSq L wN_val := by
      unfold measuredSingleFaceWeightedSq singleFaceBdryNormSq
      have hbp := continuous_boxPoint e3 0 (L / 2)
      have hdc := ((continuous_dirDeriv e3 0 (hwN_cd.of_le (by norm_num))).comp hbp).norm.pow 2
      have hφ_c := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
      have hi_l : IntegrableOn
          (fun y => Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 0 (L / 2) y)) *
            ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2) (boxCube 2 L) volume :=
        integrableOn_boxCubeR_ksu L
          ((Real.continuous_exp.comp (continuous_const.mul (hφ_c.comp hbp))).mul hdc)
      have hi_r : IntegrableOn
          (fun y => E_max * ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2)
          (boxCube 2 L) volume := (integrableOn_boxCubeR_ksu L (g := fun y =>
            ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2) hdc).const_mul _
      calc _ ≤ ∫ y in boxCube 2 L, E_max * ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2 :=
            setIntegral_mono_on hi_l hi_r (measurableSet_boxCube 2 L) fun y hy => by
              refine mul_le_mul_of_nonneg_right (hφ_ub _ ?_) (sq_nonneg _)
              rw [mem_closedBox3_iff]; intro k
              refine Fin.succAboveCases (0 : Fin 3) ?_ ?_ k
              · rw [boxPoint_e3_apply_same]; constructor <;> linarith
              · intro r; rw [boxPoint_e3_apply_succAbove]
                have hr := hy r (Set.mem_univ r); exact ⟨hr.1.le, hr.2⟩
        _ = E_max * singleFaceBdryNormSq L wN_val := integral_const_mul _ _
    have haL : 0 < a - L / 2 := by linarith
    have hsf_bd : singleFaceBdryNormSq L wN_val ≤ 1 / (3 * (a - L / 2) * τ * E_max) :=
      hwN_sf_le.trans hsf_1
    have hne : 3 * (a - L / 2) * τ * E_max ≠ 0 := by positivity
    calc 3 * (a - L / 2) * τ * measuredSingleFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val
        ≤ 3 * (a - L / 2) * τ * (E_max * (1 / (3 * (a - L / 2) * τ * E_max))) := by
          gcongr; exact hmf_le.trans (mul_le_mul_of_nonneg_left hsf_bd hEmax_pos.le)
      _ = (3 * (a - L / 2) * τ * E_max) / (3 * (a - L / 2) * τ * E_max) := by ring
      _ = 1 := div_self hne
  have hbulk_rhs : ∫ x in boxSetND e3 L,
      ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) *
        ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤ 3 * C_bulk + 8 := by
    have hlap_c : Continuous (laplacian wN_val) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
    have hφ_c := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
    have hr_c := (contDiff_ksuR hm hma (n := 1)).continuous
    have hw_c : Continuous (fun x => ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x)) :=
      (hr_c.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hφ_c))
    have hi_lhs := integrableOn_box3_R_ksu (L := L)
      (hw_c.mul ((hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous)).norm.pow 2))
    have h_mA : MemLp (fun x => (-laplacian wN_val x + q₂ x * wN_val x) -
        (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
      have h1 := memLp_two_μBox3_of_continuous L (hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous))
      have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
        (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])) (norm_nonneg _))
      exact h1.sub h2
    have h_mB : MemLp (fun x => u₁_val x - u₁ x) 2 (μBox3 L) :=
      hu1w_mem.sub (memLp_two_μBox3_of_continuous L hu₁_cd.continuous)
    have hi_A : Integrable (fun x => 3 * (R_max ^ 2 * E_max) *
        ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_mA.aestronglyMeasurable).mp h_mA).const_mul _
    have hi_B : Integrable (fun x => 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
        ‖u₁_val x - u₁ x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_mB.aestronglyMeasurable).mp h_mB).const_mul _
    have hi_C : Integrable (fun x => 3 * (ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) *
        ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2)) (μBox3 L) :=
      (integrableOn_box3_R_ksu (L := L)
        (hw_c.mul (((hq₁_c.sub hq₂_c).mul hu₁_cd.continuous).norm.pow 2))).const_mul 3
    have hi_AB : Integrable (fun x =>
        3 * (R_max ^ 2 * E_max) *
          ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
        3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - u₁ x‖ ^ 2) (μBox3 L) :=
      hi_A.add hi_B
    have hi_ABC : Integrable (fun x =>
        3 * (R_max ^ 2 * E_max) *
          ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
        3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - u₁ x‖ ^ 2 +
        3 * (ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2))
        (μBox3 L) := hi_AB.add hi_C
    have hpt_3 : ∀ x ∈ boxSetND e3 L,
        ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤
          3 * (R_max ^ 2 * E_max) *
            ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - u₁ x‖ ^ 2 +
          3 * (ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2) := by
      intro x hx
      have hxC := boxSetND_subset_closedBox3 L hx
      set z1 : ℂ := (-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x
      set z2 : ℂ := (q₁ x - q₂ x) * (u₁_val x - u₁ x)
      set z3 : ℂ := (q₁ x - q₂ x) * u₁ x
      have hsplit : -laplacian wN_val x + q₂ x * wN_val x = z1 + z2 + z3 := by
        dsimp only [z1, z2, z3]; ring
      have htri : ‖-laplacian wN_val x + q₂ x * wN_val x‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ := by
        rw [hsplit]; exact (norm_add_le (z1 + z2) z3).trans (add_le_add (norm_add_le z1 z2) le_rfl)
      have h3sq : ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤
          3 * ‖z1‖ ^ 2 + 3 * ‖z2‖ ^ 2 + 3 * ‖z3‖ ^ 2 := by
        have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hs, sq_nonneg (‖z1‖ - ‖z2‖), sq_nonneg (‖z2‖ - ‖z3‖),
          sq_nonneg (‖z3‖ - ‖z1‖)]
      have hw_le : ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) ≤ R_max ^ 2 * E_max :=
        mul_le_mul (pow_le_pow_left₀ (ksuR_pos hm hma x).le (hR_le x hxC) 2) (hφ_ub x hxC)
          (Real.exp_pos _).le (sq_nonneg _)
      have hq2_le' : ‖z2‖ ^ 2 ≤ 4 * M_q ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2 := by
        dsimp only [z2]; rw [norm_mul, mul_pow]
        have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
          (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x, hq₂_le x])
        have hq := pow_le_pow_left₀ (norm_nonneg _) hq0 2
        calc ‖q₁ x - q₂ x‖ ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2
            ≤ (2 * M_q) ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
          _ = 4 * M_q ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2 := by ring
      set Wx : ℝ := ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x)
      have hWx_nn : 0 ≤ Wx := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left h3sq hWx_nn
      have hA_le : Wx * (3 * ‖z1‖ ^ 2) ≤ 3 * (R_max ^ 2 * E_max) * ‖z1‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hw_le (mul_nonneg zero_le_three (sq_nonneg ‖z1‖))
        linarith only [h]
      have hB_le : Wx * (3 * ‖z2‖ ^ 2) ≤
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - u₁ x‖ ^ 2 := by
        have h := mul_le_mul hw_le hq2_le' (sq_nonneg _) (mul_nonneg (sq_nonneg _) hEmax_pos.le)
        linarith only [h]
      linarith only [h1, hA_le, hB_le]
    have hC_bd : ∫ x in boxSetND e3 L,
        ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2 ≤ C_bulk := by
      have hpt_C : ∀ x ∈ boxSetND e3 L,
          ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2 ≤
            8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
              (M_L1 ^ 2 + ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) := by
        intro x hx
        have hxC := boxSetND_subset_closedBox3 L hx
        have hφ_split : Real.exp (2 * τ * φ_m x) =
            Real.exp (c₀ * ksuLogR hm hma x ^ 2) * Real.exp (-2 * τ * ksuLogR hm hma x) := by
          dsimp only [φ_m]; unfold ksuPhi
          rw [← Real.exp_add]; congr 1; field_simp [hτ_pos.ne']; ring
        have hsq_e : Real.exp (-2 * τ * ksuLogR hm hma x) * ‖u₁ x‖ ^ 2 =
            ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * u₁ x‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        have htri_u1 : ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * u₁ x‖ ≤
            M_L1 + ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ := by
          dsimp only [u₁]; rw [mul_add]
          exact (norm_add_le _ _).trans (add_le_add (hLead1_bd x hxC) le_rfl)
        have hu1_sq := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri_u1
        have hq_sq : ‖q₁ x - q₂ x‖ ^ 2 ≤ 4 * M_q ^ 2 := by
          have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
            (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x, hq₂_le x])
          have h := pow_le_pow_left₀ (norm_nonneg _) hq0 2
          linarith only [h]
        have hexp_t : Real.exp (c₀ * ksuLogR hm hma x ^ 2) ≤ Real.exp (c₀ * T_max ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hsq : ksuLogR hm hma x ^ 2 ≤ T_max ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_le x hxC) 2
          exact mul_le_mul_of_nonneg_left hsq hc₀.le
        have hr_sq : ksuR hm hma x ^ 2 ≤ R_max ^ 2 :=
          pow_le_pow_left₀ (ksuR_pos hm hma x).le (hR_le x hxC) 2
        calc ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2
            = ksuR hm hma x ^ 2 * Real.exp (c₀ * ksuLogR hm hma x ^ 2) *
                ‖q₁ x - q₂ x‖ ^ 2 * (Real.exp (-2 * τ * ksuLogR hm hma x) * ‖u₁ x‖ ^ 2) := by
              rw [hφ_split, norm_mul, mul_pow]; ring
          _ ≤ R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) * (4 * M_q ^ 2) *
                (2 * M_L1 ^ 2 +
                  2 * ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) := by
              rw [hsq_e]; gcongr
          _ = _ := by ring
      have hi_c1 := integrableOn_box3_R_ksu (L := L) (continuous_const (y := M_L1 ^ 2))
      have hi_U1 := integrableOn_box3_R_ksu (L := L) (g := fun x =>
          ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2)
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
          hU₁_cd.continuous).norm.pow 2)
      have hi_rC : IntegrableOn (fun x =>
          8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
            (M_L1 ^ 2 + ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2))
          (boxSetND e3 L) volume := (hi_c1.add hi_U1).const_mul _
      have hC1_le : C₁ / τ ^ 2 ≤ C₁ := div_le_self hC1_pos.le (by nlinarith only [hτ_ge1])
      calc ∫ x in boxSetND e3 L,
            ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2
          ≤ ∫ x in boxSetND e3 L,
              8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
                (M_L1 ^ 2 + ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := L)
              (hw_c.mul (((hq₁_c.sub hq₂_c).mul hu₁_cd.continuous).norm.pow 2))) hi_rC
              (measurableSet_boxSetND e3 L) hpt_C
        _ = 8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
              (M_L1 ^ 2 * V_L +
                ∫ x in boxSetND e3 L,
                  ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2) := by
            rw [integral_const_mul, integral_add hi_c1 hi_U1, setIntegral_const, smul_eq_mul,
              Measure.real_def]; ring
        _ ≤ C_bulk := by rw [hCbulk_eq]; gcongr; exact hU₁_L2.trans hC1_le
    have hA_bd : 3 * (R_max ^ 2 * E_max) * (2 * δ_lap + 2 * M_q ^ 2 * δ_val) ≤ 5 := by
      have ha : (R_max ^ 2 * E_max) * (2 * δ_lap) ≤ 1 := by
        calc _ ≤ (R_max ^ 2 * E_max) * (2 * (1 / (2 * R_max ^ 2 * E_max))) := by gcongr
          _ = 1 := by field_simp [hRmax_pos.ne', hEmax_pos.ne']
      have hb : (R_max ^ 2 * E_max) * (2 * M_q ^ 2 * δ_val) ≤ 1 / 2 := by
        calc _ ≤ (R_max ^ 2 * E_max) *
              (2 * M_q ^ 2 * (1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))) := by gcongr
          _ = 1 / 2 := by field_simp [hRmax_pos.ne', hEmax_pos.ne', hMq_pos.ne']
      linarith only [ha, hb]
    have hB_bd : 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * (K_ap * η₁) ≤ 3 := by
      calc _ ≤ 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
            (K_ap * (1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))) := by gcongr
        _ = 3 := by field_simp [hRmax_pos.ne', hEmax_pos.ne', hMq_pos.ne', hKap_pos.ne']
    calc ∫ x in boxSetND e3 L,
          ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L,
            (3 * (R_max ^ 2 * E_max) *
              ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
            3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - u₁ x‖ ^ 2 +
            3 * (ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2)) :=
          setIntegral_mono_on hi_lhs hi_ABC (measurableSet_boxSetND e3 L) hpt_3
      _ = 3 * (R_max ^ 2 * E_max) * (∫ x in boxSetND e3 L,
            ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
            (∫ x in boxSetND e3 L, ‖u₁_val x - u₁ x‖ ^ 2) +
          3 * (∫ x in boxSetND e3 L,
            ksuR hm hma x ^ 2 * Real.exp (2 * τ * φ_m x) * ‖(q₁ x - q₂ x) * u₁ x‖ ^ 2) := by
          rw [integral_add hi_AB hi_C, integral_add hi_A hi_B,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 3 * (R_max ^ 2 * E_max) * (2 * δ_lap + 2 * M_q ^ 2 * δ_val) +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * (K_ap * η₁) + 3 * C_bulk := by
          gcongr
      _ ≤ 3 * C_bulk + 8 := by linarith only [hA_bd, hB_bd]
  have hlo : (L / 2) * τ * unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤
      6 * C_bulk + 17 := by
    linarith only [hcarl, hbulk_nn, hbulk_rhs, hmeas_le1]
  rw [le_div_iff₀ hτ_pos]
  have hmul : (L / 2) * (unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val * τ) ≤
      (L / 2) * C_unm := by
    have hCeq : (L / 2) * C_unm = 6 * C_bulk + 17 := by
      rw [hCunm_eq]; field_simp [hL.ne']; ring
    rw [hCeq]; linarith only [hlo]
  exact le_of_mul_le_mul_left hmul (half_pos hL)

/-- Helper (Term 4 of `ksu_single_face_moment_fourier_zero`): bounds the CGO leading-product
remainder `‖∫ (q₁ - q₂) u₁ u₂ - I_tgt‖ ≤ C_rem / τ`. -/
private lemma ksu_moment_T4_remainder_bound
    {L a m M_q M_L1 M_L2 C₁ C₂ C_rem c s ξ τ : ℝ} {n : ℕ}
    (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a)
    (hMq_pos : 0 < M_q) (hML1_pos : 0 < M_L1) (hML2_pos : 0 < M_L2)
    (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂) (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hCrem_eq : C_rem = 2 * M_q * (M_L1 * Real.sqrt (volume (boxSetND e3 L)).toReal * Real.sqrt C₂ +
      M_L2 * Real.sqrt (volume (boxSetND e3 L)).toReal * Real.sqrt C₁ +
      Real.sqrt C₁ * Real.sqrt C₂))
    (hLead1_bd : ∀ x ∈ closedBox3 L,
      ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ x‖ ≤ M_L1)
    (hLead2_bd : ∀ x ∈ closedBox3 L,
      ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x‖ ≤ M_L2)
    {q₁ q₂ U₁ U₂ : R3 → ℂ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x : R3, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x : R3, ‖q₂ x‖ ≤ M_q)
    (hU₁_c : Continuous U₁) (hU₂_c : Continuous U₂)
    (hU₁_L2 : ∫ x in boxSetND e3 L,
      ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₁ x‖ ^ 2 ≤ C₁ / τ ^ 2)
    (hU₂_L2 : ∫ x in boxSetND e3 L,
      ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2 ≤ C₂ / τ ^ 2) :
    ‖(∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (ksuLead1 hm hma c s ξ n τ x + U₁ x) *
        (ksuLead2 hm hma c s τ x + U₂ x)) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) *
        ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)))‖ ≤ C_rem / τ := by
  set V_L : ℝ := (volume (boxSetND e3 L)).toReal
  let u₁ : R3 → ℂ := fun x => ksuLead1 hm hma c s ξ n τ x + U₁ x
  let u₂ : R3 → ℂ := fun x => ksuLead2 hm hma c s τ x + U₂ x
  let e_m : R3 → ℂ := fun x => ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ)
  let e_p : R3 → ℂ := fun x => ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ)
  have he_cancel : ∀ x : R3, e_m x * e_p x = 1 := fun x => by
    dsimp only [e_m, e_p]; rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -τ * ksuLogR hm hma x + τ * ksuLogR hm hma x = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  have hem_c : Continuous e_m := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))
  have hep_c : Continuous e_p := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))
  have hL1_c : Continuous (ksuLead1 hm hma c s ξ n τ) :=
    (contDiff_ksuLead1 hm hma c s ξ n τ : ContDiff ℝ 1 _).continuous
  have hL2_c : Continuous (ksuLead2 hm hma c s τ) :=
    (contDiff_ksuLead2 hm hma c s τ : ContDiff ℝ 1 _).continuous
  have hu₁_c : Continuous u₁ := hL1_c.add hU₁_c
  have hu₂_c : Continuous u₂ := hL2_c.add hU₂_c
  have hsub_eq : (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) *
        ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) =
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * ksuLead1 hm hma c s ξ n τ x) *
        (e_p x * U₂ x)) +
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * U₁ x) *
        (e_p x * ksuLead2 hm hma c s τ x)) +
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * U₁ x) * (e_p x * U₂ x)) := by
    have hi0 : IntegrableOn (fun x => (q₁ x - q₂ x) * u₁ x * u₂ x) (boxSetND e3 L) volume :=
      integrableOn_box3_C_ksu (((hq₁_c.sub hq₂_c).mul hu₁_c).mul hu₂_c)
    have hi_tgt : IntegrableOn (fun x => (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) *
        ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) (boxSetND e3 L) volume := by
      have hinv_c : ContinuousOn (fun x : R3 => (((a - x 0)⁻¹ : ℝ) : ℂ)) (closedBox3 L) := by
        refine Complex.continuous_ofReal.continuousOn.comp
          ((continuousOn_const.sub
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn).inv₀
            fun x hx => ?_) (Set.mapsTo_univ _ _)
        have h0 := (mem_closedBox3_coord hx 0).2
        change a - x 0 ≠ 0; linarith only [h0, hmL, hma]
      have hfull : ContinuousOn (fun x => (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) *
          ksuZ hm hma c s x ^ n *
          Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) (closedBox3 L) :=
        (((hq₁_c.sub hq₂_c).continuousOn.mul hinv_c).mul
          ((contDiff_ksuZ hm hma c s (n := 1)).continuous.pow n).continuousOn).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (contDiff_ksuP hm hma c s (n := 1)).continuous))).continuousOn
      exact (hfull.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hi1 : IntegrableOn (fun x => (q₁ x - q₂ x) * (e_m x * ksuLead1 hm hma c s ξ n τ x) *
        (e_p x * U₂ x)) (boxSetND e3 L) volume :=
      integrableOn_box3_C_ksu ((((hq₁_c.sub hq₂_c).mul (hem_c.mul hL1_c)).mul (hep_c.mul hU₂_c)))
    have hi2 : IntegrableOn (fun x => (q₁ x - q₂ x) * (e_m x * U₁ x) *
        (e_p x * ksuLead2 hm hma c s τ x)) (boxSetND e3 L) volume :=
      integrableOn_box3_C_ksu ((((hq₁_c.sub hq₂_c).mul (hem_c.mul hU₁_c)).mul (hep_c.mul hL2_c)))
    have hi3 : IntegrableOn (fun x => (q₁ x - q₂ x) * (e_m x * U₁ x) * (e_p x * U₂ x))
        (boxSetND e3 L) volume :=
      integrableOn_box3_C_ksu ((((hq₁_c.sub hq₂_c).mul (hem_c.mul hU₁_c)).mul (hep_c.mul hU₂_c)))
    have hi12 : IntegrableOn (fun x =>
        (q₁ x - q₂ x) * (e_m x * ksuLead1 hm hma c s ξ n τ x) * (e_p x * U₂ x) +
        (q₁ x - q₂ x) * (e_m x * U₁ x) * (e_p x * ksuLead2 hm hma c s τ x))
        (boxSetND e3 L) volume := hi1.add hi2
    rw [← integral_sub hi0 hi_tgt, ← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hx0 : |x 0| < m := by
      have hk := mem_closedBox3_coord (boxSetND_subset_closedBox3 L hx) 0
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [hk.1], hk.2⟩) hmL
    have hprod := ksuLead1_mul_ksuLead2 hm hma c s ξ n τ hx0
    have hc := he_cancel x
    dsimp only [u₁, u₂]
    calc (q₁ x - q₂ x) * (ksuLead1 hm hma c s ξ n τ x + U₁ x) *
            (ksuLead2 hm hma c s τ x + U₂ x) -
          (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
            Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))
        = (q₁ x - q₂ x) * (ksuLead1 hm hma c s ξ n τ x * ksuLead2 hm hma c s τ x) +
          (q₁ x - q₂ x) * (e_m x * e_p x) * ksuLead1 hm hma c s ξ n τ x * U₂ x +
          (q₁ x - q₂ x) * (e_m x * e_p x) * U₁ x * ksuLead2 hm hma c s τ x +
          (q₁ x - q₂ x) * (e_m x * e_p x) * U₁ x * U₂ x -
          (q₁ x - q₂ x) * ((((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
            Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) := by rw [hc]; ring
      _ = _ := by rw [hprod]; ring
  have hL1_sq : ∫ x in boxSetND e3 L, ‖e_m x * ksuLead1 hm hma c s ξ n τ x‖ ^ 2 ≤
      M_L1 ^ 2 * V_L := by
    calc _ ≤ ∫ _x in boxSetND e3 L, M_L1 ^ 2 :=
          setIntegral_mono_on (integrableOn_box3_R_ksu ((hem_c.mul hL1_c).norm.pow 2))
            (integrableOn_box3_R_ksu continuous_const) (measurableSet_boxSetND e3 L) fun x hx =>
            pow_le_pow_left₀ (norm_nonneg _) (hLead1_bd x (boxSetND_subset_closedBox3 L hx)) 2
      _ = M_L1 ^ 2 * V_L := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
  have hL2_sq : ∫ x in boxSetND e3 L, ‖e_p x * ksuLead2 hm hma c s τ x‖ ^ 2 ≤ M_L2 ^ 2 * V_L := by
    calc _ ≤ ∫ _x in boxSetND e3 L, M_L2 ^ 2 :=
          setIntegral_mono_on (integrableOn_box3_R_ksu ((hep_c.mul hL2_c).norm.pow 2))
            (integrableOn_box3_R_ksu continuous_const) (measurableSet_boxSetND e3 L) fun x hx =>
            pow_le_pow_left₀ (norm_nonneg _) (hLead2_bd x (boxSetND_subset_closedBox3 L hx)) 2
      _ = M_L2 ^ 2 * V_L := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
  have hpair : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g →
      ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * f x * g x‖ ≤
        2 * M_q * Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := fun {f g} hf hg => by
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := L)
      (memLp_two_μBox3_of_continuous L ((hq₁_c.sub hq₂_c).mul hf))
      (memLp_two_μBox3_of_continuous L hg)
    have hqf : ∫ x in boxSetND e3 L, ‖(q₁ x - q₂ x) * f x‖ ^ 2 ≤
        (2 * M_q) ^ 2 * ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 := by
      have hi_r : IntegrableOn (fun x => (2 * M_q) ^ 2 * ‖f x‖ ^ 2) (boxSetND e3 L) volume :=
        (integrableOn_box3_R_ksu (L := L) (g := fun x => ‖f x‖ ^ 2) (hf.norm.pow 2)).const_mul _
      calc _ ≤ ∫ x in boxSetND e3 L, (2 * M_q) ^ 2 * ‖f x‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (((hq₁_c.sub hq₂_c).mul hf).norm.pow 2))
              hi_r (measurableSet_boxSetND e3 L) fun x _ => by
              change ‖(q₁ x - q₂ x) * f x‖ ^ 2 ≤ _
              rw [norm_mul, mul_pow]
              have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
                (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x, hq₂_le x])
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2)
                (sq_nonneg _)
        _ = _ := integral_const_mul _ _
    calc _ ≤ Real.sqrt ((2 * M_q) ^ 2 * ∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
              Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqf) (Real.sqrt_nonneg _))
      _ = 2 * M_q * Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
            Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hb1 : ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * ksuLead1 hm hma c s ξ n τ x) *
        (e_p x * U₂ x)‖ ≤ 2 * M_q * (M_L1 * Real.sqrt V_L * (Real.sqrt C₂ / τ)) := by
    have h := hpair (hem_c.mul hL1_c) (hep_c.mul hU₂_c)
    have h1 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_m x * ksuLead1 hm hma c s ξ n τ x‖ ^ 2) ≤
        M_L1 * Real.sqrt V_L :=
      (Real.sqrt_le_sqrt hL1_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hML1_pos.le])
    have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_p x * U₂ x‖ ^ 2) ≤ Real.sqrt C₂ / τ :=
      (Real.sqrt_le_sqrt hU₂_L2).trans_eq (by rw [Real.sqrt_div hC2_pos.le, Real.sqrt_sq hτ_pos.le])
    calc _ ≤ 2 * M_q * (M_L1 * Real.sqrt V_L) * (Real.sqrt C₂ / τ) :=
          h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
            (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by ring
  have hb2 : ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * U₁ x) *
        (e_p x * ksuLead2 hm hma c s τ x)‖ ≤
      2 * M_q * (M_L2 * Real.sqrt V_L * (Real.sqrt C₁ / τ)) := by
    have h := hpair (hem_c.mul hU₁_c) (hep_c.mul hL2_c)
    have h1 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_m x * U₁ x‖ ^ 2) ≤ Real.sqrt C₁ / τ :=
      (Real.sqrt_le_sqrt hU₁_L2).trans_eq (by rw [Real.sqrt_div hC1_pos.le, Real.sqrt_sq hτ_pos.le])
    have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_p x * ksuLead2 hm hma c s τ x‖ ^ 2) ≤
        M_L2 * Real.sqrt V_L :=
      (Real.sqrt_le_sqrt hL2_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hML2_pos.le])
    calc _ ≤ 2 * M_q * (Real.sqrt C₁ / τ) * (M_L2 * Real.sqrt V_L) :=
          h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
            (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by ring
  have hb3 : ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (e_m x * U₁ x) * (e_p x * U₂ x)‖ ≤
      2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ) := by
    have h := hpair (hem_c.mul hU₁_c) (hep_c.mul hU₂_c)
    have h1 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_m x * U₁ x‖ ^ 2) ≤ Real.sqrt C₁ / τ :=
      (Real.sqrt_le_sqrt hU₁_L2).trans_eq (by rw [Real.sqrt_div hC1_pos.le, Real.sqrt_sq hτ_pos.le])
    have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖e_p x * U₂ x‖ ^ 2) ≤ Real.sqrt C₂ / τ :=
      (Real.sqrt_le_sqrt hU₂_L2).trans_eq (by rw [Real.sqrt_div hC2_pos.le, Real.sqrt_sq hτ_pos.le])
    have hτ2 : Real.sqrt C₁ * Real.sqrt C₂ / τ ^ 2 ≤ Real.sqrt C₁ * Real.sqrt C₂ / τ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hτ_pos) hτ_pos]
      have hnn : 0 ≤ Real.sqrt C₁ * Real.sqrt C₂ := by positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hτ_ge1, hτ_pos]) hnn
    calc _ ≤ 2 * M_q * (Real.sqrt C₁ / τ) * (Real.sqrt C₂ / τ) :=
          h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
            (Real.sqrt_nonneg _) (by positivity))
      _ = 2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hτ2 (by positivity)
  rw [hsub_eq]
  have hcomb : 2 * M_q * (M_L1 * Real.sqrt V_L * (Real.sqrt C₂ / τ)) +
      2 * M_q * (M_L2 * Real.sqrt V_L * (Real.sqrt C₁ / τ)) +
      2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ) = C_rem / τ := by rw [hCrem_eq]; ring
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hb1, hb2, hb3, hcomb]

/-- Helper (Terms 1–3 of `ksu_single_face_moment_fourier_zero`): Cauchy–Schwarz bounds for the
three bulk error terms `hT1` (`≤ ε/8`), `hT2` (`≤ ε/8`), and `hT3` (`≤ ε/16`). -/
private lemma ksu_moment_T123_bounds
    {L M_q K_ap B_w B_u2 η₁ η₂ δ_lap δ_val ε : ℝ}
    (hL : 0 < L) (hMq_pos : 0 < M_q) (hKap_pos : 0 < K_ap)
    (hBw_pos : 0 < B_w) (hBu2_pos : 0 < B_u2) (hη2_pos : 0 < η₂) (hε : 0 < ε)
    (hBw_ge : ∀ (w_val : R3 → ℂ), (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1 = B_w →
      ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 ≤ B_w)
    (hη2_eq : η₂ = (ε / (16 * Real.sqrt B_w)) ^ 2)
    (hη1_2 : η₁ ≤ (ε / (16 * (2 * M_q) * Real.sqrt B_u2)) ^ 2 / K_ap)
    (hδl_2 : δ_lap ≤ (ε / (32 * Real.sqrt B_u2)) ^ 2)
    (hδv_2 : δ_val ≤ (ε / (16 * Real.sqrt (η₂ + 1))) ^ 2)
    (hδv_3 : δ_val ≤ (ε / (32 * M_q * Real.sqrt B_u2)) ^ 2)
    {q₁ q₂ u₁ u₂ wN_val w_val u₁_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x : R3, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x : R3, ‖q₂ x‖ ≤ M_q)
    (hu₁_c : Continuous u₁) (hu₂_cd : ContDiff ℝ 2 u₂) (hwN_cd : ContDiff ℝ 2 wN_val)
    (hw_mem : MemLp w_val 2 (μBox3 L)) (hu1w_mem : MemLp u₁_val 2 (μBox3 L))
    (hw_Bw : (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1 = B_w)
    (hu₂_res : ∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2 ≤ η₂)
    (hu₂_L2_le : ∫ x in boxSetND e3 L, ‖u₂ x‖ ^ 2 ≤ B_u2)
    (hwN_val_le : ∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2 ≤ δ_val)
    (hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val)
    (hlift_err : ∫ x in boxSetND e3 L, ‖u₁_val x - u₁ x‖ ^ 2 ≤ K_ap * η₁) :
    ‖∫ x in boxSetND e3 L, wN_val x * (-laplacian u₂ x + q₂ x * u₂ x)‖ ≤ ε / 8 ∧
    ‖∫ x in boxSetND e3 L,
      ((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x‖ ≤ ε / 8 ∧
    ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x‖ ≤ ε / 16 := by
  have _ := hL
  refine ⟨?_, ?_, ?_⟩
  · have hlap2_c : Continuous (laplacian u₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 u₂)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu₂_cd
    have hr2_c : Continuous (fun x => -laplacian u₂ x + q₂ x * u₂ x) :=
      hlap2_c.neg.add (hq₂_c.mul hu₂_cd.continuous)
    have hcs1 := norm_setIntegral_mul_le_box3_L2 (L := L)
      (memLp_two_μBox3_of_continuous L hwN_cd.continuous)
      (memLp_two_μBox3_of_continuous L hr2_c)
    have hwN_norm : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) ≤
        Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) + Real.sqrt B_w := by
      let fl := (memLp_two_μBox3_of_continuous L hwN_cd.continuous).toLp wN_val
      let gl := hw_mem.toLp w_val
      have htri := norm_add_le (fl - gl) gl
      rw [sub_add_cancel] at htri
      have hn1 : ‖fl‖ = Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg fl), L2_norm_sq_eq_setIntegral_box3]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hwN_cd.continuous).coeFn_toLp]
          with x hx; rw [hx]
      have hn2 : ‖fl - gl‖ = Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (fl - gl)), L2_norm_sq_eq_setIntegral_box3]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub fl gl,
          (memLp_two_μBox3_of_continuous L hwN_cd.continuous).coeFn_toLp,
          hw_mem.coeFn_toLp] with x hs h1 h2
        have hs' : ((fl - gl : Lp ℂ 2 (μBox3 L)) : R3 → ℂ) x =
            (fl : R3 → ℂ) x - (gl : R3 → ℂ) x := hs
        rw [hs', h1, h2]
      have hn3 : ‖gl‖ ≤ Real.sqrt B_w := by
        rw [← Real.sqrt_sq (norm_nonneg gl), L2_norm_sq_eq_setIntegral_box3]
        apply Real.sqrt_le_sqrt
        have heq : ∫ x in boxSetND e3 L, ‖(gl : R3 → ℂ) x‖ ^ 2 =
            ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx]
        rw [heq]; exact hBw_ge w_val hw_Bw
      rw [← hn1, ← hn2]; linarith only [htri, hn3]
    have ha : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) ≤ ε / 16 := by
      have h1 : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) ≤
          ε / (16 * Real.sqrt (η₂ + 1)) := by
        calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt (η₂ + 1))) ^ 2) :=
              Real.sqrt_le_sqrt (hwN_val_le.trans hδv_2)
          _ = ε / (16 * Real.sqrt (η₂ + 1)) := Real.sqrt_sq (by positivity)
      have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) ≤
          Real.sqrt (η₂ + 1) := Real.sqrt_le_sqrt (by linarith only [hu₂_res])
      calc _ ≤ (ε / (16 * Real.sqrt (η₂ + 1))) * Real.sqrt (η₂ + 1) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < η₂ + 1)).ne']
    have hb : Real.sqrt B_w *
        Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) ≤ ε / 16 := by
      have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) ≤
          ε / (16 * Real.sqrt B_w) := by
        calc _ ≤ Real.sqrt η₂ := Real.sqrt_le_sqrt hu₂_res
          _ = ε / (16 * Real.sqrt B_w) := by rw [hη2_eq]; exact Real.sqrt_sq (by positivity)
      calc _ ≤ Real.sqrt B_w * (ε / (16 * Real.sqrt B_w)) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBw_pos).ne']
    calc _ ≤ Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) *
              Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) := hcs1
      _ ≤ (Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) + Real.sqrt B_w) *
            Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hwN_norm (Real.sqrt_nonneg _)
      _ ≤ ε / 16 + ε / 16 := by rw [add_mul]; linarith only [ha, hb]
      _ = ε / 8 := by ring
  · have hlap_c : Continuous (laplacian wN_val) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
    have h_mA : MemLp (fun x => (-laplacian wN_val x + q₂ x * wN_val x) -
        (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
      have h1 := memLp_two_μBox3_of_continuous L (hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous))
      have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
        (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])) (norm_nonneg _))
      exact h1.sub h2
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := L) h_mA
      (memLp_two_μBox3_of_continuous L hu₂_cd.continuous)
    have hrad : 2 * δ_lap + 2 * M_q ^ 2 * δ_val ≤ (ε / (8 * Real.sqrt B_u2)) ^ 2 := by
      have ha : 2 * δ_lap ≤ 2 * (ε / (32 * Real.sqrt B_u2)) ^ 2 := by linarith only [hδl_2]
      have hb : 2 * M_q ^ 2 * δ_val ≤ 2 * (ε / (32 * Real.sqrt B_u2)) ^ 2 := by
        calc 2 * M_q ^ 2 * δ_val ≤ 2 * M_q ^ 2 * (ε / (32 * M_q * Real.sqrt B_u2)) ^ 2 := by gcongr
          _ = 2 * (ε / (32 * Real.sqrt B_u2)) ^ 2 := by field_simp [hMq_pos.ne']
      have hc : 4 * (ε / (32 * Real.sqrt B_u2)) ^ 2 ≤ (ε / (8 * Real.sqrt B_u2)) ^ 2 := by
        have h16 : (ε / (8 * Real.sqrt B_u2)) ^ 2 = 16 * (ε / (32 * Real.sqrt B_u2)) ^ 2 := by ring
        rw [h16]; nlinarith only [sq_nonneg (ε / (32 * Real.sqrt B_u2))]
      linarith only [ha, hb, hc]
    calc _ ≤ Real.sqrt ((ε / (8 * Real.sqrt B_u2)) ^ 2) * Real.sqrt B_u2 :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hres_wN_diff.trans hrad))
            (Real.sqrt_le_sqrt hu₂_L2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (ε / (8 * Real.sqrt B_u2)) * Real.sqrt B_u2 := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 8 := by field_simp [(Real.sqrt_pos.mpr hBu2_pos).ne']
  · have h_mB : MemLp (fun x => (q₁ x - q₂ x) * (u₁_val x - u₁ x)) 2 (μBox3 L) :=
      ((hu1w_mem.sub (memLp_two_μBox3_of_continuous L hu₁_c)).norm.const_mul (2 * M_q)).mono'
        ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul
          (hu1w_mem.aestronglyMeasurable.sub hu₁_c.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])) (norm_nonneg _))
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := L) h_mB
      (memLp_two_μBox3_of_continuous L hu₂_cd.continuous)
    have hB_int : ∫ x in boxSetND e3 L, ‖(q₁ x - q₂ x) * (u₁_val x - u₁ x)‖ ^ 2 ≤
        (2 * M_q) ^ 2 * (K_ap * η₁) := by
      have hi_l := (memLp_two_iff_integrable_sq_norm h_mB.aestronglyMeasurable).mp h_mB
      have hi_r : Integrable (fun x => (2 * M_q) ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2) (μBox3 L) :=
        ((memLp_two_iff_integrable_sq_norm
            (hu1w_mem.sub (memLp_two_μBox3_of_continuous L hu₁_c)).aestronglyMeasurable).mp
          (hu1w_mem.sub (memLp_two_μBox3_of_continuous L hu₁_c))).const_mul _
      calc _ ≤ ∫ x in boxSetND e3 L, (2 * M_q) ^ 2 * ‖u₁_val x - u₁ x‖ ^ 2 :=
            integral_mono hi_l hi_r fun x => by
              rw [norm_mul, mul_pow]
              have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
                (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x, hq₂_le x])
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2)
                (sq_nonneg _)
        _ = (2 * M_q) ^ 2 * ∫ x in boxSetND e3 L, ‖u₁_val x - u₁ x‖ ^ 2 := integral_const_mul _ _
        _ ≤ (2 * M_q) ^ 2 * (K_ap * η₁) := by gcongr
    have hη1_2' : K_ap * η₁ ≤ (ε / (16 * (2 * M_q) * Real.sqrt B_u2)) ^ 2 := by
      calc K_ap * η₁ ≤ K_ap * ((ε / (16 * (2 * M_q) * Real.sqrt B_u2)) ^ 2 / K_ap) := by gcongr
        _ = _ := by field_simp [hKap_pos.ne']
    have hrad : (2 * M_q) ^ 2 * (K_ap * η₁) ≤ (ε / (16 * Real.sqrt B_u2)) ^ 2 := by
      calc _ ≤ (2 * M_q) ^ 2 * (ε / (16 * (2 * M_q) * Real.sqrt B_u2)) ^ 2 := by gcongr
        _ = (ε / (16 * Real.sqrt B_u2)) ^ 2 := by field_simp [hMq_pos.ne']
    calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt B_u2)) ^ 2) * Real.sqrt B_u2 :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hB_int.trans hrad))
            (Real.sqrt_le_sqrt hu₂_L2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (ε / (16 * Real.sqrt B_u2)) * Real.sqrt B_u2 := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBu2_pos).ne']

/-- **Single-Face KSU Holomorphic-Moment × Transverse-Fourier Vanishing Theorem:**
Assuming ONLY `HasEqualWeakH1SingleFaceDtN` (equal weak `H¹(Q_L)` conormal DtN pairings on the
SINGLE measured face `{x 0 = +L/2}`, with ALL 5 remaining faces completely unmeasured!), for
every pole `a > m > L'/2 > L/2`, every unit pair `(c, s)` (`c² + s² = 1`), every frequency
`ξ : ℝ`, and every holomorphic power `n : ℕ`:
`∫_{Q_L} (q₁ - q₂)(x) (a - x 0)⁻¹ z(x)^n exp(-i ξ p(x)) dx = 0`. -/
theorem ksu_single_face_moment_fourier_zero {X : Set R3} {R L L' a m c₀ c_min C_max c s ξ : ℝ}
    (n : ℕ) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hR : 0 < R) (hRL : 2 * R < L)
    (hLL' : L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hc_min : 0 < c_min) (hcs : c ^ 2 + s ^ 2 = 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1SingleFaceDtN (by linarith : 0 < L) hc_min
      hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∫ x in boxSetND e3 L,
      (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)) = 0 := by
  have hL : 0 < L := by linarith
  have hL' : 0 < L' := hL.trans hLL'
  have hmL : L / 2 < m := by linarith
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set q₁ : R3 → ℂ := liouvillePotentialReal γ₁
  set q₂ : R3 → ℂ := liouvillePotentialReal γ₂
  have hq_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hγp => by
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact hl.div hsc.continuous (realCondSqrt_ne_zero hγp)
  have hq₁_c : Continuous q₁ := hq_cont hγ₁ hγ₁pos
  have hq₂_c : Continuous q₂ := hq_cont hγ₂ hγ₂pos
  have hq_zero_out : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      tsupport (fun x => γ x - 1) ⊆ X → ∀ x, ‖x‖ > R → liouvillePotentialReal γ x = 0 :=
    fun {γ} hγ hγp hsupp x hx => by
      have hopen : IsOpen {z : R3 | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : realCondSqrt γ =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        have hnot : z ∉ Metric.closedBall (0 : R3) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have h0 : γ z - 1 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) fun h => hnot (hXsub (hsupp h))
        unfold realCondSqrt; rw [show γ z = 1 by linarith, Real.sqrt_one, Complex.ofReal_one]
      have hlap0 : laplacian (realCondSqrt γ) x = 0 := by
        rw [laplacian_eq_sum_dirDeriv2 e3]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hsc := contDiff_realCondSqrt hγ hγp
        rw [← dirDeriv_dirDeriv_ksu j hsc x]
        have hd_ev : dirDeriv e3 j (realCondSqrt γ) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [hev.eventuallyEq_nhds] with z hz
          unfold dirDeriv; rw [hz.fderiv_eq]; simp
        change fderiv ℝ (dirDeriv e3 j (realCondSqrt γ)) x (e3 j) = 0
        rw [hd_ev.fderiv_eq]; simp
      unfold liouvillePotentialReal liouvillePotential; rw [hlap0, zero_div]
  obtain ⟨M1_r, hM1_r⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hq₁_c.continuousOn
  obtain ⟨M2_r, hM2_r⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hq₂_c.continuousOn
  set M_q : ℝ := max (max M1_r M2_r) 1
  have hMq_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq₁_le : ∀ x : R3, ‖q₁ x‖ ≤ M_q := fun x => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (hM1_r x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · dsimp only [q₁]; rw [hq_zero_out hγ₁ hγ₁pos hsupp₁ x hx, norm_zero]; exact hMq_pos.le
  have hq₂_le : ∀ x : R3, ‖q₂ x‖ ≤ M_q := fun x => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (hM2_r x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · dsimp only [q₂]; rw [hq_zero_out hγ₂ hγ₂pos hsupp₂ x hx, norm_zero]; exact hMq_pos.le
  -- Compact bounds on closedBox3 L (independent of τ)
  obtain ⟨M_r, hMr⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (contDiff_ksuR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (contDiff_ksuLogR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_w, hMw⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (contDiff_ksuW0 hm hma c s (n := 1)).continuous.continuousOn
  obtain ⟨M_z, hMz⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (contDiff_ksuZ hm hma c s (n := 1)).continuous.continuousOn
  obtain ⟨M_p, hMp⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    ((Real.continuous_sqrt.comp (continuous_const.add
      ((contDiff_ksuP hm hma c s (n := 1)).continuous.pow 2))).continuousOn)
  set R_max : ℝ := max M_r 1
  set T_max : ℝ := max M_t 0
  set M_L2 : ℝ := max M_w 1
  set M_P : ℝ := max M_p 1
  set M_L1 : ℝ := M_L2 * M_P * (max M_z 1) ^ n
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTmax_nn : 0 ≤ T_max := le_max_right _ _
  have hML2_pos : 0 < M_L2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hML1_pos : 0 < M_L1 := by positivity
  have hR_le : ∀ x ∈ closedBox3 L, ksuR hm hma x ≤ R_max := fun x hx => by
    have h := hMr x hx; rw [Real.norm_of_nonneg (ksuR_pos hm hma x).le] at h
    exact h.trans (le_max_left _ _)
  have hT_le : ∀ x ∈ closedBox3 L, |ksuLogR hm hma x| ≤ T_max := fun x hx => by
    have h := hMt x hx; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hLead1_bd : ∀ (τ : ℝ) (x : R3), x ∈ closedBox3 L →
      ‖((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ x‖ ≤ M_L1 := by
    intro τ x hx
    unfold ksuLead1 ksuH ksuH1D ksuZ
    have hce : ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
        Complex.exp ((τ : ℂ) * ((ksuLogR hm hma x : ℂ) - Complex.I * (ksuPsi hm hma c s x : ℂ))) =
        Complex.exp (((-(τ * ksuPsi hm hma c s x) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : ((Real.exp (-τ * ksuLogR hm hma x) : ℝ) : ℂ) *
        (((ksuW0 hm hma c s x : ℝ) : ℂ) *
          (((Real.sqrt (1 + ksuP hm hma c s x ^ 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))) *
          (Complex.exp ((τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
            Complex.I * (ksuPsi hm hma c s x : ℂ))) *
            ((ksuLogR hm hma x : ℂ) - Complex.I * (ksuPsi hm hma c s x : ℂ)) ^ n)) =
        ((ksuW0 hm hma c s x : ℝ) : ℂ) *
          ((Real.sqrt (1 + ksuP hm hma c s x ^ 2) : ℝ) : ℂ) *
          Complex.exp (((-(ξ * ksuP hm hma c s x) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(τ * ksuPsi hm hma c s x) : ℝ) : ℂ) * Complex.I) *
          ksuZ hm hma c s x ^ n := by
      unfold ksuZ
      have heq1 : -Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ) =
          ((-(ξ * ksuP hm hma c s x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [← hce, heq1]; ring
    rw [h1, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, norm_pow, Complex.norm_real,
      Complex.norm_real]
    have hw_le : ‖ksuW0 hm hma c s x‖ ≤ M_L2 := (hMw x hx).trans (le_max_left _ _)
    have hp_le : ‖Real.sqrt (1 + ksuP hm hma c s x ^ 2)‖ ≤ M_P := (hMp x hx).trans (le_max_left _ _)
    have hz_le : ‖ksuZ hm hma c s x‖ ≤ max M_z 1 := (hMz x hx).trans (le_max_left _ _)
    have hwp : ‖ksuW0 hm hma c s x‖ * ‖Real.sqrt (1 + ksuP hm hma c s x ^ 2)‖ ≤ M_L2 * M_P :=
      mul_le_mul hw_le hp_le (norm_nonneg _) hML2_pos.le
    calc ‖ksuW0 hm hma c s x‖ * ‖Real.sqrt (1 + ksuP hm hma c s x ^ 2)‖ * ‖ksuZ hm hma c s x‖ ^ n
        ≤ (M_L2 * M_P) * (max M_z 1) ^ n :=
          mul_le_mul hwp (pow_le_pow_left₀ (norm_nonneg _) hz_le n) (pow_nonneg (norm_nonneg _) n)
            (mul_pos hML2_pos hMP_pos).le
      _ = M_L1 := rfl
  have hLead2_bd : ∀ (τ : ℝ) (x : R3), x ∈ closedBox3 L →
      ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x‖ ≤ M_L2 := by
    intro τ x hx
    unfold ksuLead2 ksuZ
    have hce : ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
        Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
          Complex.I * (ksuPsi hm hma c s x : ℂ))) =
        Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : ((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) *
        (((ksuW0 hm hma c s x : ℝ) : ℂ) *
          Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
            Complex.I * (ksuPsi hm hma c s x : ℂ)))) =
        ((ksuW0 hm hma c s x : ℝ) : ℂ) *
          Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
      rw [← hce]; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact (hMw x hx).trans (le_max_left _ _)
  -- Obtain forward & dual KSU quasimode families
  obtain ⟨τ₀₁, hτ01_ge1, C₁, hC1_pos, hfwd⟩ :=
    ksu_cgo_forward_quasimode_exists n hL hLL' hm hmL' hma hc₀ hcs hq₁_c
  obtain ⟨τ₀₂, hτ02_ge1, C₂, hC2_pos, C_five, hCfive_pos, hdual⟩ :=
    ksu_cgo_dual_quasimode_exists hL hLL' hm hmL' hma hc₀ hcs hq₂_c
  set V_L : ℝ := (volume (boxSetND e3 L)).toReal
  have hVL_nn : 0 ≤ V_L := ENNReal.toReal_nonneg
  set C_bulk : ℝ := 8 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) * (M_L1 ^ 2 * V_L + C₁)
  have hCbulk_nn : 0 ≤ C_bulk := by positivity
  set C_unm : ℝ := (12 * C_bulk + 34) / L
  have hCunm_pos : 0 < C_unm := by positivity
  set C_flux : ℝ := 5 * Real.sqrt C_unm * Real.sqrt C_five
  have hCflux_pos : 0 < C_flux := by positivity
  set C_rem : ℝ := 2 * M_q * (M_L1 * Real.sqrt V_L * Real.sqrt C₂ +
    M_L2 * Real.sqrt V_L * Real.sqrt C₁ + Real.sqrt C₁ * Real.sqrt C₂)
  have hCrem_pos : 0 < C_rem := by positivity
  set I_tgt : ℂ := ∫ x in boxSetND e3 L,
    (q₁ x - q₂ x) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))
  -- Show ‖I_tgt‖ = 0 by proving ‖I_tgt‖ ≤ ε for every ε > 0
  suffices hzero : ‖I_tgt‖ = 0 from norm_eq_zero.mp hzero
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  -- Step 1: Choose τ large enough so O(1/√τ) + O(1/τ) ≤ ε / 2
  set τ_carl : ℝ := max (2 * c₀ * T_max + 1) (2 * M_q * R_max ^ 2 / Real.sqrt c₀ + 1)
  set τ_err : ℝ := max ((4 * C_flux / ε) ^ 2 + 1) (4 * C_rem / ε + 1)
  set τ : ℝ := max (max τ₀₁ τ₀₂) (max τ_carl τ_err)
  have hτ_1 : τ₀₁ ≤ τ := (le_max_left _ _).trans (le_max_left _ _)
  have hτ_2 : τ₀₂ ≤ τ := (le_max_right _ _).trans (le_max_left _ _)
  have hτ_ge1 : 1 ≤ τ := hτ01_ge1.trans hτ_1
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hτ_t : 2 * c₀ * T_max < τ := by
    have h1 : 2 * c₀ * T_max + 1 ≤ τ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    linarith only [h1]
  have hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 := by
    have h1 : 2 * M_q * R_max ^ 2 / Real.sqrt c₀ ≤ τ := by
      have h2 : 2 * M_q * R_max ^ 2 / Real.sqrt c₀ + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      linarith only [h2]
    have h2 : 2 * M_q * R_max ^ 2 ≤ Real.sqrt c₀ * τ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc₀)] at h1; linarith only [h1]
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₀.le] at h3
    linarith only [h3]
  have hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ≤ 3 / 2 := fun x hx => by
    unfold ksuPhiDeriv
    have htx := hT_le x hx
    have hsm : (c₀ / τ) * |ksuLogR hm hma x| ≤ 1 / 2 := by
      calc (c₀ / τ) * |ksuLogR hm hma x| ≤ (c₀ / τ) * T_max :=
            mul_le_mul_of_nonneg_left htx (by positivity)
        _ = (c₀ * T_max) / τ := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hτ_pos]; linarith only [hτ_t]
    have hab := abs_le.mp (show |(c₀ / τ) * ksuLogR hm hma x| ≤ 1 / 2 by
      rw [abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]; exact hsm)
    constructor <;> linarith only [hab.1, hab.2]
  have hflux_eps : C_flux / Real.sqrt τ ≤ ε / 4 := by
    have h1 : (4 * C_flux / ε) ^ 2 ≤ τ := by
      have h2 : (4 * C_flux / ε) ^ 2 + 1 ≤ τ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith only [h2]
    have h2 : 4 * C_flux / ε ≤ Real.sqrt τ := by
      have h3 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h3
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ_pos)]
    have h4 := (div_le_iff₀ hε).mp h2
    linarith only [h4]
  have hrem_eps : C_rem / τ ≤ ε / 4 := by
    have h1 : 4 * C_rem / ε ≤ τ := by
      have h2 : 4 * C_rem / ε + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith only [h2]
    rw [div_le_iff₀ hτ_pos]
    have h4 := (div_le_iff₀ hε).mp h1
    linarith only [h4]
  -- Fixed-τ constants (independent of η₁, η₂, N)
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set E_max : ℝ := Real.exp (2 * τ * T_max + c₀ * T_max ^ 2)
  have hEmax_pos : 0 < E_max := Real.exp_pos _
  have hφ_ub : ∀ x ∈ closedBox3 L, Real.exp (2 * τ * φ_m x) ≤ E_max := fun x hx => by
    apply Real.exp_le_exp.mpr
    dsimp only [φ_m]; unfold ksuPhi
    have htx := hT_le x hx
    have h1 : 2 * τ * (-1 * ksuLogR hm hma x + c₀ / τ / 2 * ksuLogR hm hma x ^ 2) =
        -2 * τ * ksuLogR hm hma x + c₀ * ksuLogR hm hma x ^ 2 := by
      field_simp [hτ_pos.ne']
    rw [h1]
    have h2 : -ksuLogR hm hma x ≤ T_max := (neg_le_abs _).trans htx
    have h3 : ksuLogR hm hma x ^ 2 ≤ T_max ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
    nlinarith only [h2, h3, hτ_pos, hc₀]
  set K_ap : ℝ := C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2))
  have hKap_pos : 0 < K_ap := by positivity
  set B_u2 : ℝ := 2 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_L + C₂) + 1
  have hBu2_pos : 0 < B_u2 := by positivity
  -- Step 2: Choose η₁ > 0 (depending only on τ, ε) and construct forward quasimode u₁ + weak lift
  set η₁ : ℝ := min (1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))
    ((ε / (16 * (2 * M_q) * Real.sqrt B_u2)) ^ 2 / K_ap)
  have hη1_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  obtain ⟨U₁, hU₁_cd, hU₁_res, hU₁_L2⟩ := hfwd hτ_1 hη1_pos
  let u₁ : R3 → ℂ := fun x => ksuLead1 hm hma c s ξ n τ x + U₁ x
  have hu₁_cd : ContDiff ℝ 2 u₁ :=
    (contDiff_ksuLead1 hm hma c s ξ n τ).add (hU₁_cd.of_le (by simp))
  obtain ⟨w_re, w_im, F_re, F_im, u₁_re, u₁_im, hw_re, hw_im, hwk_re, hwk_im, hlift_err, hae_F⟩ :=
    ksu_forward_lift_approx_L2_3D hXsub hRL hL hc_min hMq_pos.le hγ₁ hγ₂ hbnd₁ hbnd₂
      hsupp₁ hsupp₂ hq₁_le hq₂_le hdtn hu₁_cd hU₁_res
  let w_val : R3 → ℂ := fun x =>
    (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
  let F_val : R3 → ℂ := fun x =>
    (((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)
  let u₁_val : R3 → ℂ := fun x =>
    (((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
  have hmem_c : ∀ {f g : R3 → ℝ}, MemLp f 2 (μBox3 L) → MemLp g 2 (μBox3 L) →
      MemLp (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) 2 (μBox3 L) := fun {f g} hf hg => by
    have hsm : AEStronglyMeasurable (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) (μBox3 L) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).add
        (aestronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    rw [memLp_two_iff_integrable_sq_norm hsm]
    have heq : (fun x => ‖(f x : ℂ) + Complex.I * (g x : ℂ)‖ ^ 2) =
        fun x => f x ^ 2 + g x ^ 2 := funext fun x => by
      have h1 : (f x : ℂ) + Complex.I * (g x : ℂ) = (f x : ℂ) + (g x : ℂ) * Complex.I := by ring
      rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [heq]; exact hf.integrable_sq.add hg.integrable_sq
  have hw_mem : MemLp w_val 2 (μBox3 L) :=
    hmem_c (memLp_h1_coord_ksu L w_re 0) (memLp_h1_coord_ksu L w_im 0)
  have hu1w_mem : MemLp u₁_val 2 (μBox3 L) :=
    hmem_c (memLp_h1_coord_ksu L u₁_re 0) (memLp_h1_coord_ksu L u₁_im 0)
  have hF_mem : MemLp F_val 2 (μBox3 L) :=
    hmem_c (Lp.memLp F_re) (Lp.memLp F_im)
  have hw_L2_nn : 0 ≤ ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
  set B_w : ℝ := (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1
  have hBw_pos : 0 < B_w := by linarith only [hw_L2_nn]
  -- Step 3: Choose η₂ > 0 (depending on τ, B_w, ε) and construct dual quasimode u₂
  set η₂ : ℝ := (ε / (16 * Real.sqrt B_w)) ^ 2
  have hη2_pos : 0 < η₂ := by positivity
  obtain ⟨U₂, hU₂_cd, hU₂_res, hU₂_L2, hU₂_five⟩ := hdual hτ_2 hη2_pos
  let u₂ : R3 → ℂ := fun x => ksuLead2 hm hma c s τ x + U₂ x
  have hu₂_cd : ContDiff ℝ 2 u₂ :=
    (contDiff_ksuLead2 hm hma c s τ).add (hU₂_cd.of_le (by simp))
  have hu₂_L2_le : ∫ x in boxSetND e3 L, ‖u₂ x‖ ^ 2 ≤ B_u2 := by
    have hpt : ∀ x ∈ boxSetND e3 L,
        ‖u₂ x‖ ^ 2 ≤ 2 * Real.exp (2 * τ * T_max) *
          (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) := fun x hx => by
      have hxC := boxSetND_subset_closedBox3 L hx
      have he_inv : ∀ z : ℂ, ‖z‖ =
          Real.exp (-τ * ksuLogR hm hma x) *
            ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * z‖ := fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
          ← Real.exp_add]
        have h0 : -τ * ksuLogR hm hma x + τ * ksuLogR hm hma x = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
      have htri : ‖u₂ x‖ ≤ ‖ksuLead2 hm hma c s τ x‖ + ‖U₂ x‖ := norm_add_le _ _
      have hsq := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
      rw [he_inv (ksuLead2 hm hma c s τ x), he_inv (U₂ x), mul_pow, mul_pow] at hsq
      have hexp_le : Real.exp (-τ * ksuLogR hm hma x) ^ 2 ≤ Real.exp (2 * τ * T_max) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have h1 : -ksuLogR hm hma x ≤ T_max := (neg_le_abs _).trans (hT_le x hxC)
        push_cast; nlinarith only [h1, hτ_pos]
      have hL2 := pow_le_pow_left₀ (norm_nonneg _) (hLead2_bd τ x hxC) 2
      calc ‖u₂ x‖ ^ 2
          ≤ 2 * (Real.exp (-τ * ksuLogR hm hma x) ^ 2 *
              ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * ksuLead2 hm hma c s τ x‖ ^ 2) +
            2 * (Real.exp (-τ * ksuLogR hm hma x) ^ 2 *
              ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) := hsq
        _ ≤ 2 * (Real.exp (2 * τ * T_max) * M_L2 ^ 2) +
            2 * (Real.exp (2 * τ * T_max) *
              ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) := by gcongr
        _ = _ := by ring
    have hi_l := integrableOn_box3_R_ksu (L := L) (hu₂_cd.continuous.norm.pow 2)
    have hi_c := integrableOn_box3_R_ksu (L := L) (continuous_const (y := M_L2 ^ 2))
    have hi_U := integrableOn_box3_R_ksu (L := L) (g := fun x =>
        ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2)
      (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
        hU₂_cd.continuous).norm.pow 2)
    have hi_r : IntegrableOn (fun x => 2 * Real.exp (2 * τ * T_max) *
        (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2))
        (boxSetND e3 L) volume := (hi_c.add hi_U).const_mul _
    have hC2_le : C₂ / τ ^ 2 ≤ C₂ := div_le_self hC2_pos.le (by nlinarith only [hτ_ge1])
    calc ∫ x in boxSetND e3 L, ‖u₂ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L, 2 * Real.exp (2 * τ * T_max) *
            (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) :=
          setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND e3 L) hpt
      _ = 2 * Real.exp (2 * τ * T_max) *
            ((∫ _x in boxSetND e3 L, M_L2 ^ 2) +
              ∫ x in boxSetND e3 L, ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi_c hi_U]
      _ = 2 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_L +
            ∫ x in boxSetND e3 L, ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
      _ ≤ 2 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_L + C₂) := by
          gcongr; exact hU₂_L2.trans hC2_le
      _ ≤ B_u2 := by dsimp only [B_u2]; linarith
  -- Step 4: Obtain spectral approximant sequence wN from specApprox3DC_singleFace_package
  obtain ⟨hwN_cd, hwN_bdry, ht_val, ht_lap, ht_sf⟩ :=
    specApprox3DC_singleFace_package hL hw_re hw_im hwk_re hwk_im
  let wN := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im)
  -- Pick N large enough for ALL spectral & single-face error tolerances
  set B_sf : ℝ := (∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) + 1
  have hBsf_pos : 0 < B_sf := by
    have hnn : 0 ≤ ∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_boxCube 2 L) fun y _ => sq_nonneg _
    linarith only [hnn]
  set δ_val : ℝ := min (1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))
    (min ((ε / (16 * Real.sqrt (η₂ + 1))) ^ 2)
      ((ε / (32 * M_q * Real.sqrt B_u2)) ^ 2))
  set δ_lap : ℝ := min (1 / (2 * R_max ^ 2 * E_max))
    ((ε / (32 * Real.sqrt B_u2)) ^ 2)
  set δ_sf : ℝ := min (1 / (3 * (a - L / 2) * τ * E_max))
    ((ε / (16 * Real.sqrt B_sf)) ^ 2)
  have hδv_pos : 0 < δ_val := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδl_pos : 0 < δ_lap := lt_min (by positivity) (by positivity)
  have hδs_pos : 0 < δ_sf := by
    have haL : 0 < a - L / 2 := by linarith
    exact lt_min (by positivity) (by positivity)
  obtain ⟨Nv, hNv⟩ := Metric.tendsto_atTop.mp ht_val δ_val hδv_pos
  obtain ⟨Nl, hNl⟩ := Metric.tendsto_atTop.mp ht_lap δ_lap hδl_pos
  obtain ⟨Ns, hNs⟩ := Metric.tendsto_atTop.mp ht_sf δ_sf hδs_pos
  set N := max Nv (max Nl Ns)
  have hwN_val_le : ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 ≤ δ_val := by
    have h := hNv N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _)] at h
    have heq : ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 =
        ∫ x in boxSetND e3 L, ‖wN N x - (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
          Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by
        dsimp only [w_val]; congr 2; ring
    rw [heq]; exact h.le
  have hwN_lap_le : ∫ x in boxSetND e3 L, ‖-laplacian (wN N) x - F_val x‖ ^ 2 ≤ δ_lap := by
    have h := hNl N ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _)] at h
    exact h.le
  have hwN_sf_le : singleFaceBdryNormSq L (wN N) ≤ δ_sf := by
    have h := hNs N ((le_max_right _ _).trans (le_max_right _ _))
    unfold singleFaceBdryNormSq at h ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxCube 2 L)
      fun _ _ => sq_nonneg _)] at h
    exact h.le
  -- Bulk residual error ∫ ‖(-Δ wN + q₂ wN) - (q₁ - q₂) u₁_val‖² ≤ 2 δ_lap + 2 M_q² δ_val
  have hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val := by
    have hlap_c : Continuous (laplacian (wN N)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (wN N))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j (hwN_cd N)
    have h_m1 : MemLp (fun x => -laplacian (wN N) x - F_val x) 2 (μBox3 L) :=
      (memLp_two_μBox3_of_continuous L hlap_c.neg).sub hF_mem
    have h_m2 : MemLp (fun x => wN N x - w_val x) 2 (μBox3 L) :=
      (memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub hw_mem
    have h_m_lhs : MemLp (fun x => (-laplacian (wN N) x + q₂ x * wN N x) -
        (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
      have h1 := memLp_two_μBox3_of_continuous L
        (hlap_c.neg.add (hq₂_c.mul (hwN_cd N).continuous))
      have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
        refine (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          (((hq₁_c.sub hq₂_c).aestronglyMeasurable).mul hu1w_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        have hq : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
          (norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])
        exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      exact h1.sub h2
    have hi_lhs : Integrable (fun x =>
        ‖(-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) (μBox3 L) :=
      (memLp_two_iff_integrable_sq_norm h_m_lhs.aestronglyMeasurable).mp h_m_lhs
    have hi_1 : Integrable (fun x => 2 * ‖-laplacian (wN N) x - F_val x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_m1.aestronglyMeasurable).mp h_m1).const_mul 2
    have hi_2 : Integrable (fun x => 2 * M_q ^ 2 * ‖wN N x - w_val x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_m2.aestronglyMeasurable).mp h_m2).const_mul _
    have hi_12 : Integrable (fun x => 2 * ‖-laplacian (wN N) x - F_val x‖ ^ 2 +
        2 * M_q ^ 2 * ‖wN N x - w_val x‖ ^ 2) (μBox3 L) := hi_1.add hi_2
    have hae_le : ∀ᵐ x ∂(μBox3 L),
        ‖(-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
          2 * ‖-laplacian (wN N) x - F_val x‖ ^ 2 + 2 * M_q ^ 2 * ‖wN N x - w_val x‖ ^ 2 := by
      filter_upwards [hae_F] with x hx
      have hsplit : (-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x =
          (-laplacian (wN N) x - F_val x) + q₂ x * (wN N x - w_val x) := by
        dsimp only [F_val, w_val, u₁_val, q₁, q₂] at hx ⊢
        linear_combination hx
      rw [hsplit]
      have htri : ‖(-laplacian (wN N) x - F_val x) + q₂ x * (wN N x - w_val x)‖ ≤
          ‖-laplacian (wN N) x - F_val x‖ + M_q * ‖wN N x - w_val x‖ := by
        calc _ ≤ ‖-laplacian (wN N) x - F_val x‖ + ‖q₂ x * (wN N x - w_val x)‖ := norm_add_le _ _
          _ ≤ _ := by
            gcongr; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hq₂_le x) (norm_nonneg _)
      calc _ ≤ 2 * ‖-laplacian (wN N) x - F_val x‖ ^ 2 + 2 * (M_q * ‖wN N x - w_val x‖) ^ 2 :=
            sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
        _ = _ := by ring
    calc ∫ x in boxSetND e3 L,
          ‖(-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L, (2 * ‖-laplacian (wN N) x - F_val x‖ ^ 2 +
            2 * M_q ^ 2 * ‖wN N x - w_val x‖ ^ 2) := integral_mono_ae hi_lhs hi_12 hae_le
      _ = 2 * (∫ x in boxSetND e3 L, ‖-laplacian (wN N) x - F_val x‖ ^ 2) +
          2 * M_q ^ 2 * (∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2) := by
          rw [integral_add hi_1 hi_2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * δ_lap + 2 * M_q ^ 2 * δ_val := by gcongr
  -- Step 5: Apply Single-Face KSU Carleman Estimate to wN N!
  have hunm_le : unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N) ≤ C_unm / τ :=
    ksu_moment_carleman_unm_bound (C_bulk := C_bulk) (C_unm := C_unm) hL hm hmL hma hc₀ hMq_pos
      hRmax_pos hML1_pos hEmax_pos hKap_pos hC1_pos hτ_pos hτ_ge1 hR_le hT_le hφ_bd hφ_ub hτ_q
      rfl rfl (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
      (hLead1_bd τ) hq₁_c hq₂_c hq₁_le hq₂_le (hU₁_cd.of_le (by simp)) hU₁_L2 (hwN_cd N)
      (hwN_bdry N) hu1w_mem hwN_sf_le hres_wN_diff hlift_err
  -- Step 6: Green's 2nd identity + assemble all error bounds to get ‖I_tgt‖ ≤ ε
  have hgreen : ∫ x in boxSetND e3 L,
      (wN N x * (-laplacian u₂ x + q₂ x * u₂ x) -
        (-laplacian (wN N) x + q₂ x * wN N x) * u₂ x) =
      -boxBoundaryFluxND e3 L (wN N) u₂ := by
    have hg := box_greens_second_identity_ND e3 hL (hwN_cd N) hu₂_cd
    rw [← hg, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by ring
  -- Boundary flux ≤ ε/16 + ε/4
  have hflux_tot : ‖-boxBoundaryFluxND e3 L (wN N) u₂‖ ≤ ε / 16 + ε / 4 := by
    rw [norm_neg]
    have hbf := ksu_boundary_flux_bound_3D hL hm hma (hwN_cd N) (hwN_bdry N) hu₂_cd (c₀ := c₀)
      (τ := τ)
    have hsf_term : Real.sqrt (singleFaceBdryNormSq L (wN N)) *
        Real.sqrt (∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) ≤ ε / 16 := by
      have h1 : singleFaceBdryNormSq L (wN N) ≤ (ε / (16 * Real.sqrt B_sf)) ^ 2 :=
        hwN_sf_le.trans (min_le_right _ _)
      have h2 : Real.sqrt (singleFaceBdryNormSq L (wN N)) ≤ ε / (16 * Real.sqrt B_sf) := by
        calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt B_sf)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = ε / (16 * Real.sqrt B_sf) := Real.sqrt_sq (by positivity)
      have h3 : Real.sqrt (∫ y in boxCube 2 L, ‖u₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) ≤
          Real.sqrt B_sf := Real.sqrt_le_sqrt (by dsimp only [B_sf]; linarith)
      calc _ ≤ (ε / (16 * Real.sqrt B_sf)) * Real.sqrt B_sf :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBsf_pos).ne']
    have h5_term : 5 * Real.sqrt (unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N)) *
        Real.sqrt (fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂) ≤ ε / 4 := by
      have h1 : Real.sqrt (unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N)) ≤
          Real.sqrt C_unm / Real.sqrt τ := by
        rw [← Real.sqrt_div hCunm_pos.le]; exact Real.sqrt_le_sqrt hunm_le
      have h2 : Real.sqrt (fiveUnmeasuredFacesDualSq hm hma L c₀ τ u₂) ≤ Real.sqrt C_five :=
        Real.sqrt_le_sqrt hU₂_five
      calc _ ≤ 5 * (Real.sqrt C_unm / Real.sqrt τ) * Real.sqrt C_five := by gcongr
        _ = C_flux / Real.sqrt τ := by dsimp only [C_flux]; ring
        _ ≤ ε / 4 := hflux_eps
    linarith only [hbf, hsf_term, h5_term]
  -- Terms 1–3: bulk residual & approximation Cauchy–Schwarz bounds
  obtain ⟨hT1, hT2, hT3⟩ := ksu_moment_T123_bounds (B_w := B_w) (η₂ := η₂) hL hMq_pos hKap_pos
    hBw_pos hBu2_pos hη2_pos hε (fun _ h => by linarith only [h]) rfl (min_le_right _ _)
    (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hq₁_c hq₂_c hq₁_le hq₂_le hu₁_cd.continuous
    hu₂_cd (hwN_cd N) hw_mem hu1w_mem rfl hU₂_res hu₂_L2_le hwN_val_le hres_wN_diff hlift_err
  -- Term 4: ‖∫ (q₁ - q₂) u₁ u₂ - I_tgt‖ ≤ C_rem / τ ≤ ε / 4
  have hT4 : ‖(∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) - I_tgt‖ ≤ ε / 4 :=
    (ksu_moment_T4_remainder_bound (C_rem := C_rem) hm hmL hma hMq_pos hML1_pos hML2_pos hC1_pos
      hC2_pos hτ_pos hτ_ge1 rfl (hLead1_bd τ) (hLead2_bd τ) hq₁_c hq₂_c hq₁_le hq₂_le
      hU₁_cd.continuous hU₂_cd.continuous hU₁_L2 hU₂_L2).trans hrem_eps
  -- Combine all 5 bounds via triangle inequality!
  have hsplit_all : I_tgt =
      (I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x) +
      (∫ x in boxSetND e3 L, wN N x * (-laplacian u₂ x + q₂ x * u₂ x)) -
      (-boxBoundaryFluxND e3 L (wN N) u₂) := by
    have hlap_w_c : Continuous (laplacian (wN N)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (wN N))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j (hwN_cd N)
    have hlap_u2_c : Continuous (laplacian u₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 u₂)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu₂_cd
    have hi_g1 : Integrable (fun x => wN N x * (-laplacian u₂ x + q₂ x * u₂ x)) (μBox3 L) :=
      integrableOn_box3_C_ksu
        ((hwN_cd N).continuous.mul (hlap_u2_c.neg.add (hq₂_c.mul hu₂_cd.continuous)))
    have hi_g2 : Integrable (fun x => (-laplacian (wN N) x + q₂ x * wN N x) * u₂ x) (μBox3 L) :=
      integrableOn_box3_C_ksu
        ((hlap_w_c.neg.add (hq₂_c.mul (hwN_cd N).continuous)).mul hu₂_cd.continuous)
    have hi_q12_u1 : Integrable (fun x => (q₁ x - q₂ x) * u₁ x * u₂ x) (μBox3 L) :=
      integrableOn_box3_C_ksu (((hq₁_c.sub hq₂_c).mul hu₁_cd.continuous).mul hu₂_cd.continuous)
    have hi_q12_w : Integrable (fun x => (q₁ x - q₂ x) * u₁_val x * u₂ x) (μBox3 L) := by
      have h_m : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
        (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])) (norm_nonneg _))
      exact h_m.integrable_mul (memLp_two_μBox3_of_continuous L hu₂_cd.continuous)
    have hgr_sub : (∫ x in boxSetND e3 L, wN N x * (-laplacian u₂ x + q₂ x * u₂ x)) -
        (∫ x in boxSetND e3 L, (-laplacian (wN N) x + q₂ x * wN N x) * u₂ x) =
        -boxBoundaryFluxND e3 L (wN N) u₂ := by
      rw [← integral_sub hi_g1 hi_g2]; exact hgreen
    have hd1 : (∫ x in boxSetND e3 L,
          ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x) =
        (∫ x in boxSetND e3 L, (-laplacian (wN N) x + q₂ x * wN N x) * u₂ x) -
        (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁_val x * u₂ x) := by
      rw [← integral_sub hi_g2 hi_q12_w]
      exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by ring
    have hd2 : (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x) =
        (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁_val x * u₂ x) -
        (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) := by
      rw [← integral_sub hi_q12_w hi_q12_u1]
      exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by ring
    rw [hd1, hd2, ← hgr_sub]; ring
  rw [hsplit_all]
  have h1 := norm_sub_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x) +
      (∫ x in boxSetND e3 L, wN N x * (-laplacian u₂ x + q₂ x * u₂ x)))
    (-boxBoundaryFluxND e3 L (wN N) u₂)
  have h2 := norm_add_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x))
    (∫ x in boxSetND e3 L, wN N x * (-laplacian u₂ x + q₂ x * u₂ x))
  have h3 := norm_sub_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x))
    (∫ x in boxSetND e3 L,
      ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * u₂ x)
  have h4 := norm_sub_le
    (I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁ x * u₂ x)
    (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - u₁ x) * u₂ x)
  rw [norm_sub_rev I_tgt] at h4
  linarith only [h1, h2, h3, h4, hflux_tot, hT1, hT2, hT3, hT4, hε]

end SingleFaceWeakDtNAndSpectral


/-! ## Section 3B: Gnomonic-Log-Radial Diffeomorphism, Moment Induction & Global Uniqueness -/

section GnomonicInversionAndUniqueness

/-- Gnomonic denominator `D(y) = √(1 + y₁² + y₂²)` for `y = (t, u₁, u₂) ∈ ℝ³`. -/
private def ksuGnomDen (y : R3) : ℝ :=
  Real.sqrt (1 + y 1 ^ 2 + y 2 ^ 2)

/-- Gnomonic radial scale `s(y) = e^{y₀} / √(1 + y₁² + y₂²) > 0`. -/
private def ksuGnomScale (y : R3) : ℝ :=
  Real.exp (y 0) / ksuGnomDen y

/-- Gnomonic-log-radial diffeomorphism `Ψ_a : ℝ³ → {x ∈ ℝ³ | x 0 < a}`:
`Ψ_a(t, u₁, u₂) = (a - s, s u₁, s u₂)` with `s = e^t / √(1 + u₁² + u₂²)`.
Maps `t` to `ln ‖x - x_*‖` and makes both `p(Ψ_a(t, u))` and `ψ(Ψ_a(t, u))` STRICTLY independent
of `t`! -/
private def ksuGnomonic (a : ℝ) (y : R3) : R3 :=
  mkR3 (a - ksuGnomScale y) (ksuGnomScale y * y 1) (ksuGnomScale y * y 2)

/-- Explicit inverse `Ψ_a⁻¹ : {x ∈ ℝ³ | x 0 < a} → ℝ³`. -/
private def ksuGnomonicInv (a : ℝ) (x : R3) : R3 :=
  mkR3 (Real.log (Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
    (x 1 / (a - x 0)) (x 2 / (a - x 0))

private lemma ksuGnomDen_pos (y : R3) : 0 < ksuGnomDen y :=
  Real.sqrt_pos.mpr (by positivity)

private lemma ksuGnomDen_sq (y : R3) : ksuGnomDen y ^ 2 = 1 + y 1 ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma ksuGnomScale_pos (y : R3) : 0 < ksuGnomScale y :=
  div_pos (Real.exp_pos _) (ksuGnomDen_pos y)

private lemma ksuGnomonic_apply_0 (a : ℝ) (y : R3) :
    ksuGnomonic a y 0 = a - ksuGnomScale y := by
  unfold ksuGnomonic; simp [mkR3_apply_0]

private lemma ksuGnomonic_apply_1 (a : ℝ) (y : R3) :
    ksuGnomonic a y 1 = ksuGnomScale y * y 1 := by
  unfold ksuGnomonic; simp [mkR3_apply_1]

private lemma ksuGnomonic_apply_2 (a : ℝ) (y : R3) :
    ksuGnomonic a y 2 = ksuGnomScale y * y 2 := by
  unfold ksuGnomonic; simp [mkR3_apply_2]

private lemma ksuGnomonic_first_lt (a : ℝ) (y : R3) : ksuGnomonic a y 0 < a := by
  rw [ksuGnomonic_apply_0]; linarith [ksuGnomScale_pos y]

private lemma ksuGnomonicInv_ksuGnomonic (a : ℝ) (y : R3) :
    ksuGnomonicInv a (ksuGnomonic a y) = y := by
  have hs := ksuGnomScale_pos y
  have hD := ksuGnomDen_pos y
  have hD2 := ksuGnomDen_sq y
  have hrad : (a - ksuGnomonic a y 0) ^ 2 + ksuGnomonic a y 1 ^ 2 + ksuGnomonic a y 2 ^ 2 =
      Real.exp (y 0) ^ 2 := by
    rw [ksuGnomonic_apply_0, ksuGnomonic_apply_1, ksuGnomonic_apply_2]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; unfold ksuGnomScale
    calc (Real.exp (y 0) / ksuGnomDen y) ^ 2 +
            (Real.exp (y 0) / ksuGnomDen y * y 1) ^ 2 +
            (Real.exp (y 0) / ksuGnomDen y * y 2) ^ 2
        = Real.exp (y 0) ^ 2 * (1 + y 1 ^ 2 + y 2 ^ 2) / ksuGnomDen y ^ 2 := by ring
      _ = Real.exp (y 0) ^ 2 * ksuGnomDen y ^ 2 / ksuGnomDen y ^ 2 := by rw [hD2]
      _ = Real.exp (y 0) ^ 2 := by field_simp [hD.ne']
  ext i
  fin_cases i
  · change ksuGnomonicInv a (ksuGnomonic a y) 0 = y 0
    unfold ksuGnomonicInv
    rw [mkR3_apply_0, hrad, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
  · change ksuGnomonicInv a (ksuGnomonic a y) 1 = y 1
    unfold ksuGnomonicInv
    rw [mkR3_apply_1, ksuGnomonic_apply_0, ksuGnomonic_apply_1]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; field_simp [hs.ne']
  · change ksuGnomonicInv a (ksuGnomonic a y) 2 = y 2
    unfold ksuGnomonicInv
    rw [mkR3_apply_2, ksuGnomonic_apply_0, ksuGnomonic_apply_2]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; field_simp [hs.ne']

private lemma ksuGnomonic_injective (a : ℝ) : Function.Injective (ksuGnomonic a) :=
  Function.LeftInverse.injective (ksuGnomonicInv_ksuGnomonic a)

private lemma ksuGnomonic_ksuGnomonicInv {a : ℝ} {x : R3} (hx : x 0 < a) :
    ksuGnomonic a (ksuGnomonicInv a x) = x := by
  have hd : 0 < a - x 0 := sub_pos.mpr hx
  have hr_pos : 0 < Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hscale : ksuGnomScale (ksuGnomonicInv a x) = a - x 0 := by
    unfold ksuGnomScale ksuGnomDen ksuGnomonicInv
    rw [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, Real.exp_log hr_pos]
    have h1 : 1 + (x 1 / (a - x 0)) ^ 2 + (x 2 / (a - x 0)) ^ 2 =
        ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (a - x 0) ^ 2 := by
      field_simp [hd.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
    field_simp [hd.ne', hr_pos.ne']
  ext i
  fin_cases i
  · change ksuGnomonic a (ksuGnomonicInv a x) 0 = x 0
    rw [ksuGnomonic_apply_0, hscale]; ring
  · change ksuGnomonic a (ksuGnomonicInv a x) 1 = x 1
    rw [ksuGnomonic_apply_1, hscale]
    unfold ksuGnomonicInv; rw [mkR3_apply_1]; field_simp [hd.ne']
  · change ksuGnomonic a (ksuGnomonicInv a x) 2 = x 2
    rw [ksuGnomonic_apply_2, hscale]
    unfold ksuGnomonicInv; rw [mkR3_apply_2]; field_simp [hd.ne']

private lemma ksuGnomonic_image_univ (a : ℝ) :
    ksuGnomonic a '' Set.univ = {x : R3 | x 0 < a} := by
  ext x; constructor
  · rintro ⟨y, _, rfl⟩; exact ksuGnomonic_first_lt a y
  · intro hx; exact ⟨ksuGnomonicInv a x, Set.mem_univ _, ksuGnomonic_ksuGnomonicInv hx⟩

/-- Continuous linear map on `R3` induced by a `3 × 3` real matrix. -/
private def matCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) : R3 →L[ℝ] R3 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
    ((Matrix.toLin' M).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap)

private lemma matCLM3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : R3) (i : Fin 3) :
    matCLM3 M v i = ∑ j : Fin 3, M i j * v j := by
  unfold matCLM3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma det_matCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (matCLM3 M).det = M.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e3.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ w : R3, e3.toBasis.repr w i = w i := fun w => by
    change (e3.repr w) i = w i
    rw [e3.repr_apply_apply w i]; simp [e3, EuclideanSpace.inner_single_left]
  rw [hrepr, ContinuousLinearMap.coe_coe, matCLM3_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact `3 × 3` Jacobian matrix of `ksuGnomonic a` at `y`. -/
private def ksuGnomMat (y : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := ksuGnomScale y
  let D2 := 1 + y 1 ^ 2 + y 2 ^ 2
  ![![-s, s * y 1 / D2, s * y 2 / D2],
    ![s * y 1, s * (1 - y 1 ^ 2 / D2), -s * y 1 * y 2 / D2],
    ![s * y 2, -s * y 1 * y 2 / D2, s * (1 - y 2 ^ 2 / D2)]]

private lemma abs_det_matCLM3_ksuGnomMat (y : R3) :
    |(matCLM3 (ksuGnomMat y)).det| = ksuGnomScale y ^ 3 := by
  rw [det_matCLM3, Matrix.det_fin_three]
  set s := ksuGnomScale y
  set D2 : ℝ := 1 + y 1 ^ 2 + y 2 ^ 2
  have hD2 : D2 ≠ 0 := by positivity
  have hdet :
      ksuGnomMat y 0 0 * ksuGnomMat y 1 1 * ksuGnomMat y 2 2 -
      ksuGnomMat y 0 0 * ksuGnomMat y 1 2 * ksuGnomMat y 2 1 -
      ksuGnomMat y 0 1 * ksuGnomMat y 1 0 * ksuGnomMat y 2 2 +
      ksuGnomMat y 0 1 * ksuGnomMat y 1 2 * ksuGnomMat y 2 0 +
      ksuGnomMat y 0 2 * ksuGnomMat y 1 0 * ksuGnomMat y 2 1 -
      ksuGnomMat y 0 2 * ksuGnomMat y 1 1 * ksuGnomMat y 2 0 = -s ^ 3 := by
    dsimp only [ksuGnomMat, s, D2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hD2]
    ring
  rw [hdet, abs_neg, abs_of_pos (pow_pos (ksuGnomScale_pos y) 3)]

private lemma hasFDerivAt_ksuGnomonic (a : ℝ) (y : R3) :
    HasFDerivAt (ksuGnomonic a) (matCLM3 (ksuGnomMat y)) y := by
  set p0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  set p1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  set p2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hD2_pos : 0 < 1 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  have hD_pos : 0 < ksuGnomDen y := ksuGnomDen_pos y
  have hD2_fd : HasFDerivAt (fun z : R3 => 1 + z 1 ^ 2 + z 2 ^ 2)
      ((2 * y 1) • p1 + (2 * y 2) • p2) y := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) y).add
      ((p1.hasFDerivAt (x := y)).pow 2)).add ((p2.hasFDerivAt (x := y)).pow 2)
    refine h1.congr_fderiv ?_
    ext v; simp [p1, p2]
  have hD_fd : HasFDerivAt ksuGnomDen
      ((y 1 / ksuGnomDen y) • p1 + (y 2 / ksuGnomDen y) • p2) y := by
    have h1 := (Real.hasDerivAt_sqrt hD2_pos.ne').comp_hasFDerivAt y hD2_fd
    refine h1.congr_fderiv ?_
    ext v; simp [p1, p2, ksuGnomDen]; field_simp [hD_pos.ne']
  have hexp_fd : HasFDerivAt (fun z : R3 => Real.exp (z 0)) (Real.exp (y 0) • p0) y := by
    have h1 := (Real.hasDerivAt_exp (y 0)).comp_hasFDerivAt y (p0.hasFDerivAt (x := y))
    refine h1.congr_fderiv ?_
    ext v; simp [p0]
  have hDinv_fd : HasFDerivAt (fun z : R3 => (ksuGnomDen z)⁻¹)
      (-(ksuGnomDen y ^ 2)⁻¹ • ((y 1 / ksuGnomDen y) • p1 + (y 2 / ksuGnomDen y) • p2)) y :=
    (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt y hD_fd
  have hs_fd : HasFDerivAt ksuGnomScale
      (ksuGnomScale y • p0 - (ksuGnomScale y * y 1 / (1 + y 1 ^ 2 + y 2 ^ 2)) • p1 -
        (ksuGnomScale y * y 2 / (1 + y 1 ^ 2 + y 2 ^ 2)) • p2) y := by
    have hfun : ksuGnomScale = fun z => Real.exp (z 0) * (ksuGnomDen z)⁻¹ :=
      funext fun z => div_eq_mul_inv _ _
    rw [hfun]
    have h1 := hexp_fd.mul hDinv_fd
    refine h1.congr_fderiv ?_
    ext v
    have hD2 := ksuGnomDen_sq y
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, p0, p1, p2, PiLp.proj_apply]
    rw [← hD2]; field_simp [hD_pos.ne']; ring
  have hf0 : HasFDerivAt (fun z => ksuGnomonic a z 0)
      (∑ j : Fin 3, ksuGnomMat y 0 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h0 : (fun z => ksuGnomonic a z 0) = fun z => a - ksuGnomScale z :=
      funext (ksuGnomonic_apply_0 a)
    rw [h0]
    refine ((hasFDerivAt_const a y).sub hs_fd).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hf1 : HasFDerivAt (fun z => ksuGnomonic a z 1)
      (∑ j : Fin 3, ksuGnomMat y 1 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h1 : (fun z => ksuGnomonic a z 1) = fun z => ksuGnomScale z * z 1 :=
      funext (ksuGnomonic_apply_1 a)
    rw [h1]
    refine (hs_fd.mul (p1.hasFDerivAt (x := y))).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hf2 : HasFDerivAt (fun z => ksuGnomonic a z 2)
      (∑ j : Fin 3, ksuGnomMat y 2 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h2 : (fun z => ksuGnomonic a z 2) = fun z => ksuGnomScale z * z 2 :=
      funext (ksuGnomonic_apply_2 a)
    rw [h2]
    refine (hs_fd.mul (p2.hasFDerivAt (x := y))).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpi : HasFDerivAt (fun z => (ksuGnomonic a z).ofLp)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        ∑ j : Fin 3, ksuGnomMat y i j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    rw [hasFDerivAt_pi]; intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp y hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, matCLM3_apply]
  change (∑ j : Fin 3, ksuGnomMat y i j • EuclideanSpace.proj (𝕜 := ℝ) j) v = _
  simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]

private lemma continuous_ksuGnomonic (a : ℝ) : Continuous (ksuGnomonic a) :=
  continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_ksuGnomonic a y).continuousAt

/-- Pullback of `ksuLogR`, `ksuP`, `ksuPsi` under `ksuGnomonic a` on `{|x 0| < m}`. -/
private def ksuGnomPsi (c s : ℝ) (u : Rd 2) : ℝ :=
  Real.pi / 2 - Real.arctan ((c * u 0 + s * u 1) / Real.sqrt (1 + (-s * u 0 + c * u 1) ^ 2))

private lemma ksuGnomonic_pullbacks {a m c s : ℝ} (hm : 0 < m) (hma : m < a)
    {y : R3} (hx : |ksuGnomonic a y 0| < m) :
    ksuLogR hm hma (ksuGnomonic a y) = y 0 ∧
    ksuP hm hma c s (ksuGnomonic a y) = -s * y 1 + c * y 2 ∧
    ksuPsi hm hma c s (ksuGnomonic a y) =
      ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) := by
  have hs := ksuGnomScale_pos y
  have hD := ksuGnomDen_pos y
  have hD2 := ksuGnomDen_sq y
  have hy0 : ksuNegY0 hm hma (ksuGnomonic a y) = ksuGnomScale y := by
    rw [ksuNegY0_eq hm hma hx, ksuGnomonic_apply_0]; ring
  have hyp : ksuYp c s (ksuGnomonic a y) = ksuGnomScale y * (c * y 1 + s * y 2) := by
    unfold ksuYp; rw [ksuGnomonic_apply_1, ksuGnomonic_apply_2]; ring
  have hyq : ksuYq c s (ksuGnomonic a y) = ksuGnomScale y * (-s * y 1 + c * y 2) := by
    unfold ksuYq; rw [ksuGnomonic_apply_1, ksuGnomonic_apply_2]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold ksuLogR ksuRSq
    rw [hy0, ksuGnomonic_apply_1, ksuGnomonic_apply_2]
    have hsq : ksuGnomScale y ^ 2 + (ksuGnomScale y * y 1) ^ 2 + (ksuGnomScale y * y 2) ^ 2 =
        Real.exp (y 0) ^ 2 := by
      unfold ksuGnomScale
      calc (Real.exp (y 0) / ksuGnomDen y) ^ 2 + (Real.exp (y 0) / ksuGnomDen y * y 1) ^ 2 +
              (Real.exp (y 0) / ksuGnomDen y * y 2) ^ 2
          = Real.exp (y 0) ^ 2 * (1 + y 1 ^ 2 + y 2 ^ 2) / ksuGnomDen y ^ 2 := by ring
        _ = Real.exp (y 0) ^ 2 * ksuGnomDen y ^ 2 / ksuGnomDen y ^ 2 := by rw [hD2]
        _ = Real.exp (y 0) ^ 2 := by field_simp [hD.ne']
    rw [hsq, Real.log_pow, Nat.cast_ofNat, Real.log_exp]; ring
  · unfold ksuP; rw [hyq, hy0]; field_simp [hs.ne']
  · unfold ksuPsi ksuRPerp ksuRPerpSq ksuGnomPsi
    rw [hyp, hy0, hyq]
    have h1 : ksuGnomScale y ^ 2 + (ksuGnomScale y * (-s * y 1 + c * y 2)) ^ 2 =
        ksuGnomScale y ^ 2 * (1 + (-s * y 1 + c * y 2) ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    have h2 : ksuGnomScale y * (c * y 1 + s * y 2) /
        (ksuGnomScale y * Real.sqrt (1 + (-s * y 1 + c * y 2) ^ 2)) =
        (c * y 1 + s * y 2) / Real.sqrt (1 + (-s * y 1 + c * y 2) ^ 2) :=
      mul_div_mul_left _ _ hs.ne'
    rw [h2]; simp

/-- Measure-preserving splitting `R3 ≃ᵐ ℝ × Rd 2` separating `t = y 0` from `u = (y 1, y 2)`. -/
private def r3SplitEquiv : R3 ≃ᵐ ℝ × Rd 2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_r3SplitEquiv :
    MeasurePreserving r3SplitEquiv (volume : Measure R3)
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) := by
  unfold r3SplitEquiv
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure R3) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact h3.comp (h2.comp h1)

private lemma r3SplitEquiv_symm_apply (p : ℝ × Rd 2) :
    r3SplitEquiv.symm p = mkR3 p.1 (p.2 0) (p.2 1) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl

private lemma integral_r3_eq_iterated_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : Integrable f volume) :
    ∫ y : R3, f y = ∫ u : Rd 2, ∫ t : ℝ, f (mkR3 t (u 0) (u 1)) := by
  have h1 : ∫ y : R3, f y = ∫ p : ℝ × Rd 2, f (r3SplitEquiv.symm p)
      ∂((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (measurePreserving_r3SplitEquiv.symm.integral_comp' (g := f)).symm
  rw [h1]
  have hf_p : Integrable (fun p : ℝ × Rd 2 => f (r3SplitEquiv.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (measurePreserving_r3SplitEquiv.symm.integrable_comp_emb
      r3SplitEquiv.symm.measurableEmbedding).mpr hf
  rw [MeasureTheory.integral_prod_symm _ hf_p]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only; rw [r3SplitEquiv_symm_apply]

/-- **2D Continuous Compactly-Supported Fourier Injectivity:**
If `g : Rd 2 → ℝ` is continuous and vanishes outside `closedBall 0 U₀`, and
`∫ u, g u * exp(-i ξ (-s u₀ + c u₁)) = 0` for all `c² + s² = 1` and `ξ : ℝ`, then `g = 0`. -/
private lemma fourier_2d_slice_injective {U₀ : ℝ} {g : Rd 2 → ℝ} (hg : Continuous g)
    (hsupp : ∀ u : Rd 2, U₀ < ‖u‖ → g u = 0)
    (hzero : ∀ c s ξ : ℝ, c ^ 2 + s ^ 2 = 1 →
      ∫ u : Rd 2, (g u : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) =
        0) :
    ∀ u : Rd 2, g u = 0 := by
  let gc : Rd 2 → ℂ := fun u => (g u : ℂ)
  have hgc : Continuous gc := Complex.continuous_ofReal.comp hg
  have hcs : HasCompactSupport gc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd 2) U₀)
      fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hu (by dsimp only [gc]; rw [hsupp u hgt, Complex.ofReal_zero])
  have hint : Integrable gc volume := hgc.integrable_of_hasCompactSupport hcs
  have hL2 : MemLp gc 2 volume := hgc.memLp_of_hasCompactSupport hcs
  have hF0 : ∀ η : Rd 2, 𝓕 gc η = 0 := by
    intro η
    rw [Real.fourier_eq']
    by_cases hη : η = 0
    · subst hη
      have h1 := hzero 1 0 0 (by norm_num)
      convert h1 using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp [gc]
    · have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη
      set c : ℝ := η 1 / ‖η‖
      set s : ℝ := -η 0 / ‖η‖
      set ξ : ℝ := 2 * Real.pi * ‖η‖
      have hnorm2 : η 0 ^ 2 + η 1 ^ 2 = ‖η‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hcs_eq : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; field_simp [hηn.ne']; linarith only [hnorm2]
      have h1 := hzero c s ξ hcs_eq
      convert h1 using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hinner : ⟪u, η⟫ = u 0 * η 0 + u 1 * η 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [mul_comm]
      have hexp : ((-2 * Real.pi * ⟪u, η⟫ : ℝ) : ℂ) * Complex.I =
          -Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ) := by
        rw [hinner]; dsimp only [c, s, ξ]
        have hr : -2 * Real.pi * (u 0 * η 0 + u 1 * η 1) =
            -(2 * Real.pi * ‖η‖ * (-(-η 0 / ‖η‖) * u 0 + η 1 / ‖η‖ * u 1)) := by
          field_simp [hηn.ne']
        calc ((-2 * Real.pi * (u 0 * η 0 + u 1 * η 1) : ℝ) : ℂ) * Complex.I
            = ((-(2 * Real.pi * ‖η‖ * (-(-η 0 / ‖η‖) * u 0 + η 1 / ‖η‖ * u 1)) : ℝ) : ℂ) *
                Complex.I := by rw [hr]
          _ = _ := by push_cast; ring
      dsimp only
      rw [smul_eq_mul, hexp, mul_comm]
  have hLp_F0 : (𝓕 (hL2.toLp gc) : Lp ℂ 2 (volume : Measure (Rd 2))) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hint hL2,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Rd 2)))] with η h1 h2
    rw [← h1, hF0 η, h2]; rfl
  have hLp0 : hL2.toLp gc = 0 := by
    apply (Lp.fourierTransformₗᵢ (Rd 2) ℂ).injective
    rw [map_zero]; exact hLp_F0
  have hae0 : gc =ᵐ[volume] (0 : Rd 2 → ℂ) := by
    filter_upwards [hL2.coeFn_toLp, Lp.ext_iff.mp hLp0,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Rd 2)))] with u h1 h2 h3
    rw [← h1, h2, h3]
  have heq0 : gc = 0 := (hgc.ae_eq_iff_eq volume continuous_zero).mp hae0
  intro u
  have h := congrFun heq0 u
  exact Complex.ofReal_eq_zero.mp h

private lemma integral_finset_sum_ksu {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ (u : Finset ι), (∀ i ∈ u, Integrable (f i) μ) →
        Integrable (fun x => ∑ i ∈ u, f i x) μ := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | @insert b u hb ihu =>
        intro hu
        have h1 := (hu b (Finset.mem_insert_self b u)).add
          (ihu fun i hi => hu i (Finset.mem_insert_of_mem hi))
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        change f b x + ∑ i ∈ u, f i x = ∑ i ∈ insert b u, f i x
        exact (Finset.sum_insert (f := fun i => f i x) hb).symm
    have hsum_t := hsum_int t hft
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add hfa hsum_t, ih hft, Finset.sum_insert ha]

/-- **1D Continuous Compactly-Supported Moment Injectivity (Weierstrass):**
If `f : ℝ → ℝ` is continuous, vanishes outside `[-T₀, T₀]`, and `∫ t, f t * t^n = 0` for all
`n : ℕ`, then `f = 0`. -/
private lemma moment_1d_injective {T₀ : ℝ} (hT₀ : 0 < T₀) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ t : ℝ, T₀ < |t| → f t = 0)
    (hmom : ∀ n : ℕ, ∫ t : ℝ, f t * t ^ n = 0) :
    ∀ t : ℝ, f t = 0 := by
  have hset_eq : ∀ g : ℝ → ℝ, (∫ t : ℝ, f t * g t) = ∫ t in Set.Icc (-T₀) T₀, f t * g t := by
    intro g
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T₀) T₀)
      (f := fun t => f t * g t) fun t ht => ?_).symm
    have hgt : T₀ < |t| := by
      rw [Set.mem_Icc] at ht; push Not at ht
      by_cases h1 : -T₀ ≤ t
      · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
    rw [hsupp t hgt, zero_mul]
  have hpoly : ∀ P : Polynomial ℝ, ∫ t in Set.Icc (-T₀) T₀, f t * P.eval t = 0 := by
    intro P
    rw [← hset_eq]
    have hcs : ∀ k : ℕ, HasCompactSupport (fun t : ℝ => f t * (P.coeff k * t ^ k)) := fun k =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
        fun t ht => by
        by_contra hnot
        have hgt : T₀ < |t| := by
          rw [Set.mem_Icc] at hnot; push Not at hnot
          by_cases h1 : -T₀ ≤ t
          · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        exact ht (by dsimp only; rw [hsupp t hgt, zero_mul])
    have heval : (fun t : ℝ => f t * P.eval t) =
        fun t => ∑ k ∈ Finset.range (P.natDegree + 1), f t * (P.coeff k * t ^ k) :=
      funext fun t => by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [heval, integral_finset_sum_ksu (Finset.range (P.natDegree + 1))
      (f := fun k t => f t * (P.coeff k * t ^ k)) fun k _ =>
      (hf.mul (continuous_const.mul (continuous_pow k))).integrable_of_hasCompactSupport (hcs k)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hpull : (fun t : ℝ => f t * (P.coeff k * t ^ k)) = fun t => P.coeff k * (f t * t ^ k) :=
      funext fun t => by ring
    rw [hpull, integral_const_mul, hmom k, mul_zero]
  have hsq0 : ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    apply le_antisymm _ hnn
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    have hMf_nn : 0 ≤ ∫ t in Set.Icc (-T₀) T₀, |f t| :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    set M_f : ℝ := (∫ t in Set.Icc (-T₀) T₀, |f t|) + 1
    have hMf_pos : 0 < M_f := by linarith only [hMf_nn]
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-T₀) T₀ f hf.continuousOn
      (ε / M_f) (div_pos hε hMf_pos)
    have hsub : ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 =
        ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t) := by
      have hi1 : IntegrableOn (fun t => f t * f t) (Set.Icc (-T₀) T₀) volume :=
        (hf.mul hf).continuousOn.integrableOn_compact isCompact_Icc
      have hi2 : IntegrableOn (fun t => f t * P.eval t) (Set.Icc (-T₀) T₀) volume :=
        (hf.mul P.continuous).continuousOn.integrableOn_compact isCompact_Icc
      have h1 : ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t) =
          (∫ t in Set.Icc (-T₀) T₀, f t * f t) - ∫ t in Set.Icc (-T₀) T₀, f t * P.eval t := by
        rw [← integral_sub hi1 hi2]
        exact setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
      rw [h1, hpoly P, sub_zero]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
    rw [hsub]
    have hi_l : IntegrableOn (fun t => f t * (f t - P.eval t)) (Set.Icc (-T₀) T₀) volume :=
      (hf.mul (hf.sub P.continuous)).continuousOn.integrableOn_compact isCompact_Icc
    have hi_r : IntegrableOn (fun t => (ε / M_f) * |f t|) (Set.Icc (-T₀) T₀) volume :=
      (hf.abs.continuousOn.integrableOn_compact isCompact_Icc).const_mul _
    calc ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t)
        ≤ ∫ t in Set.Icc (-T₀) T₀, (ε / M_f) * |f t| :=
          setIntegral_mono_on hi_l hi_r measurableSet_Icc fun t ht => by
            have h1 : f t * (f t - P.eval t) ≤ |f t * (f t - P.eval t)| := le_abs_self _
            rw [abs_mul, abs_sub_comm] at h1
            have h2 := (hP t ht).le
            calc f t * (f t - P.eval t) ≤ |f t| * |P.eval t - f t| := h1
              _ ≤ |f t| * (ε / M_f) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              _ = (ε / M_f) * |f t| := mul_comm _ _
      _ = (ε / M_f) * (∫ t in Set.Icc (-T₀) T₀, |f t|) := integral_const_mul _ _
      _ ≤ (ε / M_f) * M_f := mul_le_mul_of_nonneg_left (by dsimp only [M_f]; linarith)
            (div_pos hε hMf_pos).le
      _ = ε := div_mul_cancel₀ ε hMf_pos.ne'
  have hsq_full : ∫ t : ℝ, (f t) ^ 2 = 0 := by
    have h1 := hset_eq f
    have h2 : ∫ t : ℝ, (f t) ^ 2 = ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 := by
      have h3 : (fun t => (f t) ^ 2) = fun t => f t * f t := funext fun t => sq _
      rw [h3, hset_eq f]
    rw [h2, hsq0]
  have hcs2 : HasCompactSupport (fun t : ℝ => (f t) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
      fun t ht => by
      by_contra hnot
      have hgt : T₀ < |t| := by
        rw [Set.mem_Icc] at hnot; push Not at hnot
        by_cases h1 : -T₀ ≤ t
        · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      exact ht (by dsimp only; rw [hsupp t hgt]; simp)
  have hae0 : (fun t : ℝ => (f t) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hf.pow 2).integrable_of_hasCompactSupport hcs2)).mp hsq_full
  have heq0 : (fun t : ℝ => (f t) ^ 2) = 0 :=
    ((hf.pow 2).ae_eq_iff_eq volume continuous_zero).mp hae0
  intro t
  have h := congrFun heq0 t
  exact sq_eq_zero_iff.mp h

/-- **Gnomonic Holomorphic-Moment × Transverse-Fourier Inversion Theorem:**
If `g : R3 → ℝ` is continuous, supported inside `closedBall 0 R` (`2 R < L < 2 m < 2 a`), and
`∫_{Q_L} g(x) (a - x 0)⁻¹ z(x)^n exp(-i ξ p(x)) = 0` for all `n : ℕ`, `c² + s² = 1`, `ξ : ℝ`,
then `g = 0` everywhere on `ℝ³`! -/
private lemma ksu_gnomonic_moment_fourier_injective {R L a m : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) {g : R3 → ℝ} (hg : Continuous g)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0)
    (hdata : ∀ (n : ℕ) (c s ξ : ℝ), c ^ 2 + s ^ 2 = 1 →
      ∫ x in boxSetND e3 L, (g x : ℂ) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)) = 0) :
    ∀ x : R3, g x = 0 := by
  have haR : 0 < a - R := by linarith
  -- Define pulled-back real density F(t, u) = g(Ψ_a(t, u)) * e^{2t} / (1 + u₀² + u₁²)
  let F : ℝ → Rd 2 → ℝ := fun t u =>
    g (ksuGnomonic a (mkR3 t (u 0) (u 1))) * (Real.exp (2 * t) / (1 + u 0 ^ 2 + u 1 ^ 2))
  -- Compact support bounds T₀, U₀ for F
  set T₀ : ℝ := max (|Real.log (a - R)|) (|Real.log (a + R)|) + 1
  set U₀ : ℝ := 2 * R / (a - R) + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hU₀_pos : 0 < U₀ := by positivity
  have hF_supp_t : ∀ (t : ℝ) (u : Rd 2), T₀ < |t| → F t u = 0 := by
    intro t u ht
    dsimp only [F]
    suffices hgt : R < ‖ksuGnomonic a (mkR3 t (u 0) (u 1))‖ by rw [hsupp _ hgt, zero_mul]
    by_contra hle; push Not at hle
    set x := ksuGnomonic a (mkR3 t (u 0) (u 1))
    have hnorm_disp : Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) = Real.exp t := by
      have hinv := congrArg (fun z : R3 => z 0) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_0, mkR3_apply_0] at hinv
      have hpos : 0 < Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
        Real.sqrt_pos.mpr (by have := ksuGnomonic_first_lt a (mkR3 t (u 0) (u 1)); positivity)
      rw [← Real.exp_log hpos, hinv]
    have hx_sub : ‖x - mkR3 a 0 0‖ = Real.exp t := by
      rw [← hnorm_disp]
      have hsq : ‖x - mkR3 a 0 0‖ ^ 2 = (a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, sub_zero,
          Real.norm_eq_abs, sq_abs]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have ha_norm : ‖mkR3 a 0 0‖ = a := by
      have hsq : ‖mkR3 a 0 0‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (mkR3 a 0 0), hm, hma]
    have hlo : a - R ≤ Real.exp t := by
      have h2 := norm_sub_norm_le (mkR3 a 0 0) x
      rw [norm_sub_rev, ha_norm, hx_sub] at h2; linarith only [h2, hle]
    have hhi : Real.exp t ≤ a + R := by
      have h2 := norm_sub_le x (mkR3 a 0 0)
      rw [ha_norm, hx_sub] at h2; linarith only [h2, hle]
    have hlt1 : Real.log (a - R) ≤ t := by
      have h := Real.log_le_log haR hlo; rwa [Real.log_exp] at h
    have hlt2 : t ≤ Real.log (a + R) := by
      have h := Real.log_le_log (Real.exp_pos t) hhi; rwa [Real.log_exp] at h
    have habs : |t| ≤ max (|Real.log (a - R)|) (|Real.log (a + R)|) := by
      rw [abs_le]; constructor
      · have h1 : -|Real.log (a - R)| ≤ Real.log (a - R) := neg_abs_le _
        linarith only [h1, hlt1, le_max_left (|Real.log (a - R)|) (|Real.log (a + R)|)]
      · have h2 : Real.log (a + R) ≤ |Real.log (a + R)| := le_abs_self _
        linarith only [h2, hlt2, le_max_right (|Real.log (a - R)|) (|Real.log (a + R)|)]
    dsimp only [T₀] at ht; linarith only [habs, ht]
  have hF_supp_u : ∀ (t : ℝ) (u : Rd 2), U₀ < ‖u‖ → F t u = 0 := by
    intro t u hu
    dsimp only [F]
    suffices hgt : R < ‖ksuGnomonic a (mkR3 t (u 0) (u 1))‖ by rw [hsupp _ hgt, zero_mul]
    by_contra hle; push Not at hle
    set x := ksuGnomonic a (mkR3 t (u 0) (u 1))
    have hx_coord : ∀ j : Fin 3, |x j| ≤ R := fun j =>
      (PiLp.norm_apply_le x j).trans hle
    have hden : a - R ≤ a - x 0 := by
      have h0 := (abs_le.mp (hx_coord 0)).2; linarith only [h0]
    have hu0 : u 0 = x 1 / (a - x 0) := by
      have hinv := congrArg (fun z : R3 => z 1) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_1, mkR3_apply_1] at hinv; exact hinv.symm
    have hu1 : u 1 = x 2 / (a - x 0) := by
      have hinv := congrArg (fun z : R3 => z 2) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_2, mkR3_apply_2] at hinv; exact hinv.symm
    have hden_pos : 0 < a - x 0 := lt_of_lt_of_le haR hden
    have h0_le : |u 0| ≤ R / (a - R) := by
      rw [hu0, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ hR.le (hx_coord 1) haR hden
    have h1_le : |u 1| ≤ R / (a - R) := by
      rw [hu1, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ hR.le (hx_coord 2) haR hden
    have hun : ‖u‖ ≤ 2 * R / (a - R) := by
      have hsq : ‖u‖ ^ 2 ≤ (2 * R / (a - R)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have s0 : u 0 ^ 2 ≤ (R / (a - R)) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0_le 2
        have s1 : u 1 ^ 2 ≤ (R / (a - R)) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1_le 2
        have h4 : (2 * R / (a - R)) ^ 2 = 4 * (R / (a - R)) ^ 2 := by ring
        rw [h4]; nlinarith only [s0, s1, sq_nonneg (R / (a - R))]
      have h2r_nn : 0 ≤ 2 * R / (a - R) := div_nonneg (by linarith only [hR]) haR.le
      nlinarith only [hsq, norm_nonneg u, h2r_nn]
    dsimp only [U₀] at hu; linarith only [hun, hu]
  have hF_cont : Continuous (fun p : ℝ × Rd 2 => F p.1 p.2) := by
    have hmk : Continuous (fun p : ℝ × Rd 2 => mkR3 p.1 (p.2 0) (p.2 1)) := by
      have h1 : (fun p : ℝ × Rd 2 => mkR3 p.1 (p.2 0) (p.2 1)) =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘
          fun p : ℝ × Rd 2 => ![p.1, p.2 0, p.2 1] := by
        ext p i; fin_cases i <;> simp [mkR3]
      rw [h1]
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
      rw [continuous_pi_iff]; intro i
      fin_cases i
      · exact continuous_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
    have hden_c : Continuous (fun p : ℝ × Rd 2 => 1 + p.2 0 ^ 2 + p.2 1 ^ 2) :=
      (continuous_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        continuous_snd).pow 2)).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).pow 2)
    exact (hg.comp ((continuous_ksuGnomonic a).comp hmk)).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).div hden_c
        fun p => by positivity)
  -- Pull back hdata via integral_image_eq_integral_abs_det_fderiv_smul + r3SplitEquiv!
  have hdata_pull : ∀ (n : ℕ) (c s ξ : ℝ), c ^ 2 + s ^ 2 = 1 →
      ∫ u : Rd 2,
        (∫ t : ℝ, (F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) = 0 := by
    intro n c s ξ hcs
    let G_x : R3 → ℂ := fun x => (g x : ℂ) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))
    have hHa_eq : ∫ x in {x : R3 | x 0 < a}, G_x x = 0 := by
      have hsub : boxSetND e3 L ⊆ {x : R3 | x 0 < a} := fun x hx => by
        have h0 := (mem_boxSetND_e3_iff.mp hx 0).2
        change x 0 < a; linarith only [h0, hmL, hma]
      have hzero_out : ∀ x ∈ {x : R3 | x 0 < a}, x ∉ boxSetND e3 L → G_x x = 0 := fun x _ hnot => by
        have hgt : R < ‖x‖ := by
          by_contra hle; push Not at hle
          exact hnot (closedBall_subset_boxSetND hRL e3
            (by rwa [Metric.mem_closedBall, dist_zero_right]))
        dsimp only [G_x]; rw [hsupp x hgt, Complex.ofReal_zero]; ring
      have hopen_ha : NullMeasurableSet {x : R3 | x 0 < a} volume :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          continuous_const).measurableSet.nullMeasurableSet
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hopen_ha hsub
        (Filter.Eventually.of_forall fun x hx => hzero_out x hx.1 hx.2)]
      exact hdata n c s ξ hcs
    have hcov : ∫ y : R3, |(matCLM3 (ksuGnomMat y)).det| • G_x (ksuGnomonic a y) = 0 := by
      have h1 := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure R3))
        MeasurableSet.univ (fun y _ => (hasFDerivAt_ksuGnomonic a y).hasFDerivWithinAt)
        (ksuGnomonic_injective a).injOn G_x
      rw [ksuGnomonic_image_univ, setIntegral_univ] at h1
      rw [← h1, hHa_eq]
    -- Show pulled-back integrand agrees pointwise with F(t, u) * (t - i ψ(u))^n * exp(-i ξ p(u))
    let H_y : R3 → ℂ := fun y =>
      (F (y 0) (WithLp.toLp 2 ![y 1, y 2]) : ℂ) *
        ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ))
    have hH_eq : ∀ y : R3, |(matCLM3 (ksuGnomMat y)).det| • G_x (ksuGnomonic a y) = H_y y := by
      intro y
      rw [abs_det_matCLM3_ksuGnomMat, Complex.real_smul]
      by_cases hRle : ‖ksuGnomonic a y‖ ≤ R
      · have hx0 : |ksuGnomonic a y 0| < m :=
          lt_of_le_of_lt ((PiLp.norm_apply_le _ 0).trans hRle) (by linarith)
        obtain ⟨hlog, hp, hpsi⟩ := ksuGnomonic_pullbacks hm hma (c := c) (s := s) hx0
        have hmk : mkR3 (y 0) ((WithLp.toLp 2 ![y 1, y 2]) 0)
            ((WithLp.toLp 2 ![y 1, y 2]) 1) = y := by
          ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
        have hs := ksuGnomScale_pos y
        have hD2 := ksuGnomDen_sq y
        have hjac : ksuGnomScale y ^ 3 * (a - ksuGnomonic a y 0)⁻¹ =
            Real.exp (2 * y 0) / (1 + y 1 ^ 2 + y 2 ^ 2) := by
          rw [ksuGnomonic_apply_0]
          have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
          rw [h1]; unfold ksuGnomScale
          have h2 : Real.exp (y 0) ^ 2 = Real.exp (2 * y 0) := by
            rw [← Real.exp_nat_mul]; simp
          rw [← hD2, ← h2]
          field_simp [(ksuGnomDen_pos y).ne', (Real.exp_pos (y 0)).ne']
        dsimp only [G_x, H_y, F]
        rw [hmk]; unfold ksuZ
        rw [hlog, hp, hpsi]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcast : ((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
            ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ)) =
            ((g (ksuGnomonic a y) * (Real.exp (2 * y 0) / (1 + y 1 ^ 2 + y 2 ^ 2)) : ℝ) : ℂ) := by
          rw [← hjac]; push_cast; ring
        calc ((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
              ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ) *
                ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ)))
            = (((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
                ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ))) *
                ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hcast]
      · push Not at hRle
        have hmk : mkR3 (y 0) ((WithLp.toLp 2 ![y 1, y 2]) 0)
            ((WithLp.toLp 2 ![y 1, y 2]) 1) = y := by
          ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
        dsimp only [G_x, H_y, F]; rw [hmk, hsupp _ hRle, zero_mul, Complex.ofReal_zero]; ring
    have hH_cont : Continuous H_y := by
      have hu_c : Continuous (fun y : R3 => (WithLp.toLp 2 ![y 1, y 2] : Rd 2)) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp ?_
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hpsi_c : Continuous (ksuGnomPsi c s) := by
        unfold ksuGnomPsi
        have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        exact continuous_const.sub (Real.continuous_arctan.comp
          (((continuous_const.mul h0).add (continuous_const.mul h1)).div
            (Real.continuous_sqrt.comp (continuous_const.add
              (((continuous_const.mul h0).add (continuous_const.mul h1)).pow 2)))
            fun u => (Real.sqrt_pos.mpr (by positivity)).ne'))
      have hF_y : Continuous (fun y : R3 => F (y 0) (WithLp.toLp 2 ![y 1, y 2])) :=
        hF_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.prodMk hu_c)
      exact ((Complex.continuous_ofReal.comp hF_y).mul
        (((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp (hpsi_c.comp hu_c)))).pow n)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))))
    have hH_cs : HasCompactSupport H_y := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R3) (T₀ + U₀)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have h1 : |y 0| ≤ T₀ → ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ ≤ U₀ → False := fun ht hu => by
        have hsq : ‖y‖ ^ 2 ≤ (T₀ + U₀) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have husq : ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          have htu : y 0 ^ 2 ≤ T₀ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
          have hu2 : y 1 ^ 2 + y 2 ^ 2 ≤ U₀ ^ 2 := by
            rw [← husq]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith only [htu, hu2, hT₀_pos, hU₀_pos]
        nlinarith only [hsq, hgt, norm_nonneg y, hT₀_pos, hU₀_pos]
      by_cases ht : T₀ < |y 0|
      · exact hy (by dsimp only [H_y]; rw [hF_supp_t _ _ ht, Complex.ofReal_zero]; ring)
      · push Not at ht
        have hu : U₀ < ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ := by
          by_contra hule; push Not at hule; exact h1 ht hule
        exact hy (by dsimp only [H_y]; rw [hF_supp_u _ _ hu, Complex.ofReal_zero]; ring)
    have hH_int : Integrable H_y volume := hH_cont.integrable_of_hasCompactSupport hH_cs
    have hsplit := integral_r3_eq_iterated_prod hH_int
    have hzero_H : ∫ y : R3, H_y y = 0 := by
      rw [← hcov]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hH_eq y).symm)
    rw [hzero_H] at hsplit
    rw [hsplit]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have heq_t : ∀ t : ℝ, H_y (mkR3 t (u 0) (u 1)) =
        ((F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) := fun t => by
      dsimp only [H_y]
      have hu2 : (WithLp.toLp 2 ![mkR3 t (u 0) (u 1) 1, mkR3 t (u 0) (u 1) 2] : Rd 2) = u := by
        ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
      rw [hu2, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    simp_rw [heq_t]
    exact (integral_mul_const _ _).symm
  -- Strong induction on n : ℕ showing ∀ u : Rd 2, ∫ t : ℝ, F t u * t ^ n = 0!
  have hmom_all : ∀ (n : ℕ) (u : Rd 2), ∫ t : ℝ, F t u * t ^ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let M_n : Rd 2 → ℝ := fun u => ∫ t : ℝ, F t u * t ^ n
      have hMn_cont : Continuous M_n := by
        have hIcc : ∀ u : Rd 2, M_n u = ∫ t in Set.Icc (-T₀) T₀, F t u * t ^ n := fun u => by
          dsimp only [M_n]
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T₀) T₀)
            (f := fun t => F t u * t ^ n) fun t ht => ?_).symm
          have hgt : T₀ < |t| := by
            rw [Set.mem_Icc] at ht; push Not at ht
            by_cases h1 : -T₀ ≤ t
            · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          rw [hF_supp_t t u hgt, zero_mul]
        rw [funext hIcc]
        -- Continuous parametric integral over compact [-T₀, T₀]
        have hcomp_K : IsCompact (Set.Icc (-T₀) T₀ ×ˢ Metric.closedBall (0 : Rd 2) U₀) :=
          isCompact_Icc.prod (isCompact_closedBall 0 U₀)
        obtain ⟨B, hB⟩ := hcomp_K.exists_bound_of_continuousOn
          ((hF_cont.mul ((continuous_pow n).comp continuous_fst)).continuousOn)
        set B_nn : ℝ := max B 0
        refine continuous_of_dominated (bound := fun _ : ℝ => B_nn) ?_ ?_ ?_ ?_
        · intro u
          exact ((hF_cont.comp (continuous_id.prodMk continuous_const)).mul
            (continuous_pow n)).aestronglyMeasurable
        · intro u
          refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
          by_cases hu : ‖u‖ ≤ U₀
          · have hmem : (t, u) ∈ Set.Icc (-T₀) T₀ ×ˢ Metric.closedBall (0 : Rd 2) U₀ :=
              ⟨ht, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
            exact (hB (t, u) hmem).trans (le_max_left _ _)
          · push Not at hu
            rw [hF_supp_u t u hu, zero_mul, norm_zero]; exact le_max_right _ _
        · exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
        · refine Filter.Eventually.of_forall fun t => ?_
          exact (hF_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const
      have hMn_supp : ∀ u : Rd 2, U₀ < ‖u‖ → M_n u = 0 := fun u hu => by
        dsimp only [M_n]; simp_rw [hF_supp_u _ u hu, zero_mul]; exact integral_zero _ _
      have hMn_slice : ∀ c s ξ : ℝ, c ^ 2 + s ^ 2 = 1 →
          ∫ u : Rd 2, (M_n u : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) = 0 := by
        intro c s ξ hcs
        have h1 := hdata_pull n c s ξ hcs
        rw [← h1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        congr 1
        have hexp : ∀ t : ℝ, (F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n =
            ∑ k ∈ Finset.range (n + 1),
              ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
                ((F t u * t ^ k : ℝ) : ℂ) := fun t => by
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hneg : -(Complex.I * (ksuGnomPsi c s u : ℂ)) =
              -Complex.I * (ksuGnomPsi c s u : ℂ) := by ring
          rw [hneg]; push_cast; ring
        simp_rw [hexp]
        have hint_k : ∀ k ∈ Finset.range (n + 1), Integrable (fun t : ℝ =>
            ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
              ((F t u * t ^ k : ℝ) : ℂ)) volume := fun k _ => by
          have hc_k : Continuous (fun t : ℝ => F t u * t ^ k) :=
            (hF_cont.comp (continuous_id.prodMk continuous_const)).mul (continuous_pow k)
          have hcs_k : HasCompactSupport (fun t : ℝ => F t u * t ^ k) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
              fun t ht => by
              by_contra hnot
              have hgt : T₀ < |t| := by
                rw [Set.mem_Icc] at hnot; push Not at hnot
                by_cases h1 : -T₀ ≤ t
                · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
                · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
              exact ht (by dsimp only; rw [hF_supp_t t u hgt, zero_mul])
          exact ((Complex.continuous_ofReal.comp hc_k).integrable_of_hasCompactSupport
            (hcs_k.comp_left Complex.ofReal_zero)).const_mul _
        rw [integral_finset_sum_ksu _ hint_k, Finset.sum_range_succ]
        have hlt_zero : ∑ k ∈ Finset.range n, ∫ t : ℝ,
            ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
              ((F t u * t ^ k : ℝ) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [integral_const_mul, integral_complex_ofReal, ih k (Finset.mem_range.mp hk) u,
            Complex.ofReal_zero, mul_zero]
        rw [hlt_zero, zero_add, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
        simp_rw [one_mul]
        rw [integral_complex_ofReal]
      exact fourier_2d_slice_injective hMn_cont hMn_supp hMn_slice
  -- Weierstrass in t for each fixed u : Rd 2 gives F t u = 0 everywhere!
  have hF_zero : ∀ (t : ℝ) (u : Rd 2), F t u = 0 := fun t u =>
    moment_1d_injective hT₀_pos (hF_cont.comp (continuous_id.prodMk continuous_const))
      (fun τ hτ => hF_supp_t τ u hτ) (fun n => hmom_all n u) t
  -- Pull back to g x = 0 for all x : R3!
  intro x
  by_cases hx : ‖x‖ ≤ R
  · have hx0 : x 0 < a := lt_of_le_of_lt ((le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hx))
      (by linarith)
    set y := ksuGnomonicInv a x
    set t := y 0
    set u : Rd 2 := WithLp.toLp 2 ![y 1, y 2]
    have hmk : mkR3 t (u 0) (u 1) = y := by
      ext i; fin_cases i <;> simp [mkR3, u, t, WithLp.ofLp_toLp]
    have hF0 := hF_zero t u
    dsimp only [F] at hF0
    rw [hmk, ksuGnomonic_ksuGnomonicInv hx0] at hF0
    have hpos : 0 < Real.exp (2 * t) / (1 + u 0 ^ 2 + u 1 ^ 2) := by positivity
    exact (mul_eq_zero.mp hF0).resolve_right hpos.ne'
  · push Not at hx; exact hsupp x hx

/-- **Kenig–Sjöstrand–Uhlmann (2007) Single-Face (`1/6`-Boundary) 3D Calderón Global Uniqueness
in Weak `H¹(Q_L)`:**
If two `C²` conductivities `γ₁, γ₂ : ℝ³ → ℝ` bounded by `0 < c_min ≤ γ_j ≤ C_max` and agreeing
with `1` outside a compact ball `closedBall 0 R` (`2 R < L`) have equal weak `H¹(Q_L)` conormal
Dirichlet-to-Neumann pairings on ONLY THE SINGLE FACE `{x 0 = +L/2}` (`HasEqualWeakH1SingleFaceDtN`,
with ALL 5 remaining faces `{x 0 = -L/2}, {x 1 = ±L/2}, {x 2 = ±L/2}` completely unmeasured, ZERO
known collar on `Γ_unmeas`, ZERO `C²` Dirichlet solver assumptions, and ZERO `C²` CGO assumptions!),
then `γ₁ = γ₂` everywhere on `ℝ³`! -/
theorem ksu_single_face_calderon_uniqueness_3D_H1
    {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1SingleFaceDtN (by linarith : 0 < L) hc_min
      hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    γ₁ = γ₂ := by
  have hL : 0 < L := by linarith
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  set L' : ℝ := L + 1
  set m : ℝ := L' / 2 + 1 / 2
  set a : ℝ := m + 1
  have hLL' : L < L' := by dsimp only [L']; linarith
  have hmL' : L' / 2 < m := by dsimp only [m]; linarith
  have hmL : L / 2 < m := by dsimp only [m, L']; linarith
  have hm : 0 < m := by dsimp only [m, L']; linarith
  have hma : m < a := by dsimp only [a]; linarith
  -- Real potential difference g = liouvillePotentialR γ₁ - liouvillePotentialR γ₂
  let g : R3 → ℝ := fun x => liouvillePotentialR γ₁ x - liouvillePotentialR γ₂ x
  have hqR_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialR γ) := fun {γ} hγ hγp => by
    have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
    rw [funext h1]
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))
  have hg_cont : Continuous g := (hqR_cont hγ₁ hγ₁pos).sub (hqR_cont hγ₂ hγ₂pos)
  have hq_zero_out : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      tsupport (fun x => γ x - 1) ⊆ X → ∀ x, R < ‖x‖ → liouvillePotentialReal γ x = 0 :=
    fun {γ} hγ hγp hsupp x hx => by
      have hopen : IsOpen {z : R3 | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : realCondSqrt γ =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        have hnot : z ∉ Metric.closedBall (0 : R3) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have h0 : γ z - 1 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) fun h => hnot (hXsub (hsupp h))
        unfold realCondSqrt; rw [show γ z = 1 by linarith, Real.sqrt_one, Complex.ofReal_one]
      have hlap0 : laplacian (realCondSqrt γ) x = 0 := by
        rw [laplacian_eq_sum_dirDeriv2 e3]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hsc := contDiff_realCondSqrt hγ hγp
        rw [← dirDeriv_dirDeriv_ksu j hsc x]
        have hd_ev : dirDeriv e3 j (realCondSqrt γ) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [hev.eventuallyEq_nhds] with z hz
          unfold dirDeriv; rw [hz.fderiv_eq]; simp
        change fderiv ℝ (dirDeriv e3 j (realCondSqrt γ)) x (e3 j) = 0
        rw [hd_ev.fderiv_eq]; simp
      unfold liouvillePotentialReal liouvillePotential; rw [hlap0, zero_div]
  have hg_supp : ∀ x : R3, R < ‖x‖ → g x = 0 := fun x hx => by
    have h1 : (g x : ℂ) = liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x := by
      dsimp only [g]
      rw [Complex.ofReal_sub, ← liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
        ← liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x]
    rw [hq_zero_out hγ₁ hγ₁pos hsupp₁ x hx, hq_zero_out hγ₂ hγ₂pos hsupp₂ x hx, sub_self] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hg_zero : ∀ x : R3, g x = 0 := by
    refine ksu_gnomonic_moment_fourier_injective hR hRL hm hmL hma hg_cont hg_supp
      fun n c s ξ hcs => ?_
    have hm0 := ksu_single_face_moment_fourier_zero (ξ := ξ) n hXsub hR hRL hLL' hm hmL' hma
      zero_lt_one hc_min hcs hγ₁ hγ₂ hbnd₁ hbnd₂ hsupp₁ hsupp₂ hdtn
    rw [← hm0]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    have h1 : (g x : ℂ) = liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x := by
      dsimp only [g]
      rw [Complex.ofReal_sub, ← liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
        ← liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x]
    rw [h1]
  have hq_eq : ∀ x ∈ boxSetND e3 L, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x := by
    intro x _
    have h := hg_zero x
    dsimp only [g] at h
    rw [liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
      liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x, show liouvillePotentialR γ₁ x =
        liouvillePotentialR γ₂ x by linarith]
  have hγ_out : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ X →
      ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → γ x = 1 := fun {γ} hs x hx => by
    have h0 : γ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) fun h => hx (hXsub (hs h))
    linarith
  have hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      γ₁ (boxPoint e3 j (L / 2) y) = γ₂ (boxPoint e3 j (L / 2) y) ∧
      γ₁ (boxPoint e3 j (-L / 2) y) = γ₂ (boxPoint e3 j (-L / 2) y) := fun j y _ => by
    have hout : ∀ s : ℝ, |s| = L / 2 → boxPoint e3 j s y ∉ Metric.closedBall (0 : R3) R :=
      fun s hs hm => by
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        have hc := abs_real_inner_le_norm (e3 j) (boxPoint e3 j s y)
        rw [boxPoint_inner_same, hs, e3.orthonormal.1 j, one_mul] at hc; linarith
    exact ⟨by rw [hγ_out hsupp₁ _ (hout (L / 2) (abs_of_pos (half_pos hL))),
                  hγ_out hsupp₂ _ (hout (L / 2) (abs_of_pos (half_pos hL)))],
           by
             have hneg : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]
             rw [hγ_out hsupp₁ _ (hout (-L / 2) hneg), hγ_out hsupp₂ _ (hout (-L / 2) hneg)]⟩
  have hbox_eq := liouville_potential_to_cond_uniqueness_ND e3 hL hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
    (fun x _ => ⟨(hbnd₁ x).1, (hbnd₁ x).2, (hbnd₂ x).1, (hbnd₂ x).2⟩) hbdry hq_eq
  ext x
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · exact hbox_eq x (closedBall_subset_boxSetND hRL e3 hx)
  · rw [hγ_out hsupp₁ x hx, hγ_out hsupp₂ x hx]

end GnomonicInversionAndUniqueness

/-! ## Section 4: Non-Vacuity Smooth Separation Witness & AH70 Capstone -/

section SingleFaceWitnessAndCapstone

/-- **Non-Vacuity Witness for Single-Face KSU 3D Calderón (`AH70`):**
The non-constant smooth conductivity `γ = nonvacuousPartialDataWitnessCond` satisfies EVERY
hypothesis of `ksu_single_face_calderon_uniqueness_3D_H1` on `Q_3` (`R = 1`, `L = 3`, `c_min = 1`,
`C_max = 2`), satisfies `HasEqualWeakH1SingleFaceDtN`, AND its weak `H¹(Q_3)` Dirichlet problem is
uniquely solvable even on the cube corner trace `cornerSqTrace 3` (which has NO globally `C²`
solution!). -/
theorem ksu_single_face_calderon_3D_witness :
    let γ := nonvacuousPartialDataWitnessCond
    ContDiff ℝ 2 γ ∧
    (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
    tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
    γ 0 ≠ γ (mkR3 2 0 0) ∧
    (∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
      HasEqualWeakH1SingleFaceDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
        hγ.continuous hγ.continuous hbnd hbnd ∧
      ∃! u : H1Box3 3,
        u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
          ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
        ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) := by
  obtain ⟨hcd, hbnd, hsupp, hne, hγ', hbnd', _, hcorner⟩ :=
    nonvacuous_partial_data_calderon_3D_witness
  exact ⟨hcd, hbnd, hsupp, hne, hγ', hbnd', fun _ _ _ _ _ => rfl, hcorner⟩

/-- **AH70 Capstone — Kenig–Sjöstrand–Uhlmann (2007) Single-Face (`1/6`-Boundary) 3D Calderón:**
Bundles the full self-contained single-face logarithmic Carleman + spherical CGO + gnomonic
inversion stack in the non-vacuous Hilbert Sobolev space `H¹(Q_L)`:
1. Single-face 3D logarithmic Carleman estimate (`ksu_carleman_single_face_estimate_3D_complex`),
2. Forward & dual spherical KSU CGO quasimodes with uniform `O(1)` 5-unmeasured-face trace bound
   (`ksu_cgo_forward_quasimode_exists`, `ksu_cgo_dual_quasimode_exists`),
3. Global 3D `C²` single-face (`1/6`-boundary, 5 of 6 faces completely unmeasured!) Calderón
   uniqueness directly from `HasEqualWeakH1SingleFaceDtN`
   (`ksu_single_face_calderon_uniqueness_3D_H1`),
4. Non-constant smooth witness + corner-trace `H¹(Q_3)` Dirichlet solvability proving non-vacuity
   (`ksu_single_face_calderon_3D_witness`). -/
theorem ksu_single_face_calderon_3D_capstone :
    (∀ {L a m c₀ M_q R_max τ : ℝ},
      0 < L → (hm : 0 < m) → L / 2 < m → (hma : m < a) → 0 < c₀ → 0 < τ → 0 < R_max →
      (∀ x ∈ closedBox3 L, ksuR hm hma x ≤ R_max) →
      (∀ x ∈ closedBox3 L,
        (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ∧
        -ksuPhiDeriv hm hma (-1) (c₀ / τ) x ≤ 3 / 2) →
      4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 →
      ∀ {q : R3 → ℂ}, Continuous q → (∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M_q) →
      ∀ {u : R3 → ℂ}, ContDiff ℝ 2 u → VanishesOnBoxBdry3D L u →
      (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) x) * ‖u x‖ ^ 2 / ksuR hm hma x ^ 2) +
        (L / 2) * τ * unmeasuredFiveFacesWeightedSq hm hma L (-1) (c₀ / τ) τ u ≤
        2 * (∫ x in boxSetND e3 L,
          ksuR hm hma x ^ 2 * Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) x) *
            ‖-laplacian u x + q x * u x‖ ^ 2) +
        3 * (a - L / 2) * τ * measuredSingleFaceWeightedSq hm hma L (-1) (c₀ / τ) τ u) ∧
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (hc_min : 0 < c_min), c_min ≤ C_max →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      HasEqualWeakH1SingleFaceDtN (by linarith : 0 < L) hc_min
        hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ →
      γ₁ = γ₂) ∧
    (let γ := nonvacuousPartialDataWitnessCond;
      ContDiff ℝ 2 γ ∧
      (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      γ 0 ≠ γ (mkR3 2 0 0) ∧
      ∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
        HasEqualWeakH1SingleFaceDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
          hγ.continuous hγ.continuous hbnd hbnd ∧
        ∃! u : H1Box3 3,
          u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
            ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
          ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) :=
  ⟨fun {_ _ _ _ _ _ _} hL hm hmL hma hc₀ hτ hRmax hR hφ hτq {_} hq hqbd {_} hu hbdry =>
    ksu_carleman_single_face_estimate_3D_complex hL hm hmL hma hc₀ hτ hRmax hR hφ hτq hq hqbd hu
      hbdry,
   fun {_} hX {_ _ _ _} hR hXsub hRL hc_min hc_le {_ _} hγ₁ hγ₂ hb1 hb2 hs1 hs2 hdtn =>
    ksu_single_face_calderon_uniqueness_3D_H1 hX hR hXsub hRL hc_min hc_le hγ₁ hγ₂ hb1 hb2
      hs1 hs2 hdtn,
   ksu_single_face_calderon_3D_witness⟩

end SingleFaceWitnessAndCapstone

end MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
