/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.ComplexHessian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wirtinger calculus, weighted `∂̄` integration by parts, and Bochner–Kodaira–Hörmander identity

This module develops the smooth (`C_c^2`) core of Hörmander's `L²` `∂̄` method on `ℂᵈ`:

1. **Wirtinger derivatives and formal weighted adjoint** (`wirtingerZ`, `wirtingerZBar`,
   `dbarAdj`): linearity, conjugation laws, product rules, Schwarz symmetry (`∂_j ∂̄_k = ∂̄_k ∂_j`),
   exact identification with `MetaMathlibExt.complexHessian`, commutator identity
   `[δ_j, ∂̄_k] f = (∂²φ / ∂z_j ∂z̄_k) f`, and the Cauchy–Riemann criterion for complex
   differentiability (`differentiableAt_complex_of_wirtingerZBar_eq_zero`).
2. **Coordinate integration by parts on `ℂᵈ`** (`realCoordsEquiv`, `integral_fderiv_coord_eq_zero`,
   `integral_wirtingerZBar_eq_zero`, `integral_wirtingerZ_eq_zero`, and weighted `∂̄` adjointness
   `integral_conj_wirtingerZBar_mul_exp`, `integral_conj_dbarAdj_mul_exp`).
3. **Exact Bochner–Kodaira–Hörmander identity and inequality** (`bochner_kodaira_identity`,
   `bochner_kodaira_inequality`) for compactly supported `C²` `(0, 1)`-forms on `ℂᵈ`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.HormanderBochner

open MeasureTheory Metric Real Set Topology Filter
open scoped ComplexConjugate

variable {d : ℕ}

local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Wirtinger derivatives, formal adjoint, commutator, and Cauchy–Riemann -/

/-- Standard `j`-th real basis vector `e_j ∈ ℂᵈ`. -/
noncomputable def stdBasis (j : Fin d) : ℂᵈ :=
  EuclideanSpace.single j (1 : ℂ)

/-- Standard `j`-th imaginary basis vector `i e_j ∈ ℂᵈ`. -/
noncomputable def stdIBasis (j : Fin d) : ℂᵈ :=
  Complex.I • EuclideanSpace.single j (1 : ℂ)

/-- Holomorphic Wirtinger derivative `∂f / ∂z_j = (∂_{x_j} f - i ∂_{y_j} f) / 2`. -/
noncomputable def wirtingerZ (j : Fin d) (f : ℂᵈ → ℂ) (z : ℂᵈ) : ℂ :=
  (fderiv ℝ f z (stdBasis j) - Complex.I * fderiv ℝ f z (stdIBasis j)) / 2

/-- Antiholomorphic Wirtinger derivative `∂f / ∂z̄_j = (∂_{x_j} f + i ∂_{y_j} f) / 2`. -/
noncomputable def wirtingerZBar (j : Fin d) (f : ℂᵈ → ℂ) (z : ℂᵈ) : ℂ :=
  (fderiv ℝ f z (stdBasis j) + Complex.I * fderiv ℝ f z (stdIBasis j)) / 2

/-- Formal negative adjoint `δ_j f = e^φ ∂/∂z_j (e^{-φ} f) = ∂_j f - (∂_j φ) f` of `∂̄_j` in
`L²(ℂᵈ, e^{-φ} dz)`. -/
noncomputable def dbarAdj (φ : ℂᵈ → ℝ) (j : Fin d) (f : ℂᵈ → ℂ) (z : ℂᵈ) : ℂ :=
  wirtingerZ j f z - wirtingerZ j (fun w ↦ (φ w : ℂ)) z * f z

lemma wirtingerZ_add {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZ j (fun w ↦ f w + g w) z = wirtingerZ j f z + wirtingerZ j g z := by
  unfold wirtingerZ
  rw [fderiv_fun_add hf hg]
  simp only [add_apply]
  ring

lemma wirtingerZBar_add {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZBar j (fun w ↦ f w + g w) z = wirtingerZBar j f z + wirtingerZBar j g z := by
  unfold wirtingerZBar
  rw [fderiv_fun_add hf hg]
  simp only [add_apply]
  ring

lemma wirtingerZ_sub {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZ j (fun w ↦ f w - g w) z = wirtingerZ j f z - wirtingerZ j g z := by
  unfold wirtingerZ
  rw [fderiv_fun_sub hf hg]
  simp only [sub_apply]
  ring

lemma wirtingerZBar_sub {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZBar j (fun w ↦ f w - g w) z = wirtingerZBar j f z - wirtingerZBar j g z := by
  unfold wirtingerZBar
  rw [fderiv_fun_sub hf hg]
  simp only [sub_apply]
  ring

lemma wirtingerZ_const_mul {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (c : ℂ) (j : Fin d) :
    wirtingerZ j (fun w ↦ c * f w) z = c * wirtingerZ j f z := by
  unfold wirtingerZ
  have h : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
    simpa using (hf.hasFDerivAt.const_mul c).fderiv
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma wirtingerZBar_const_mul {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (c : ℂ) (j : Fin d) :
    wirtingerZBar j (fun w ↦ c * f w) z = c * wirtingerZBar j f z := by
  unfold wirtingerZBar
  have h : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
    simpa using (hf.hasFDerivAt.const_mul c).fderiv
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma wirtingerZ_mul {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZ j (fun w ↦ f w * g w) z =
      wirtingerZ j f z * g z + f z * wirtingerZ j g z := by
  unfold wirtingerZ
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma wirtingerZBar_mul {f g : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerZBar j (fun w ↦ f w * g w) z =
      wirtingerZBar j f z * g z + f z * wirtingerZBar j g z := by
  unfold wirtingerZBar
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma wirtingerZBar_conj {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z) (j : Fin d) :
    wirtingerZBar j (fun w ↦ starRingEnd ℂ (f w)) z = starRingEnd ℂ (wirtingerZ j f z) := by
  unfold wirtingerZBar wirtingerZ
  have hfd : fderiv ℝ (fun w ↦ starRingEnd ℂ (f w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  ring

lemma wirtingerZ_conj {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : DifferentiableAt ℝ f z) (j : Fin d) :
    wirtingerZ j (fun w ↦ starRingEnd ℂ (f w)) z = starRingEnd ℂ (wirtingerZBar j f z) := by
  unfold wirtingerZ wirtingerZBar
  have hfd : fderiv ℝ (fun w ↦ starRingEnd ℂ (f w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
  ring

lemma wirtingerZ_ofReal_eq_conj_wirtingerZBar {φ : ℂᵈ → ℝ} {z : ℂᵈ}
    (hφ : DifferentiableAt ℝ φ z) (j : Fin d) :
    wirtingerZBar j (fun w ↦ (φ w : ℂ)) z =
      starRingEnd ℂ (wirtingerZ j (fun w ↦ (φ w : ℂ)) z) := by
  have hcd : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hφ
  have hconj : (fun w ↦ starRingEnd ℂ (φ w : ℂ)) = fun w ↦ (φ w : ℂ) := by
    ext w; simp
  simpa [hconj] using wirtingerZBar_conj hcd j

private lemma fderiv_exp_neg_ofReal {φ : ℂᵈ → ℝ} {z : ℂᵈ} (hφ : DifferentiableAt ℝ φ z)
    (v : ℂᵈ) :
    fderiv ℝ (fun w ↦ (Real.exp (-φ w) : ℂ)) z v =
      -(fderiv ℝ (fun w ↦ (φ w : ℂ)) z v) * (Real.exp (-φ z) : ℂ) := by
  have hre : HasFDerivAt (fun w ↦ Real.exp (-φ w))
      (Real.exp (-φ z) • (-fderiv ℝ φ z)) z := by
    have h1 := (Real.hasDerivAt_exp (-φ z)).comp_hasFDerivAt z hφ.hasFDerivAt.neg
    convert h1 using 1
    ext u
    simp
  have hof : HasFDerivAt (fun w ↦ (Real.exp (-φ w) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (-φ z) • (-fderiv ℝ φ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hre
  have hφC : fderiv ℝ (fun w ↦ (φ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [hof.fderiv, hφC]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

lemma wirtingerZ_exp_neg_ofReal {φ : ℂᵈ → ℝ} {z : ℂᵈ} (hφ : DifferentiableAt ℝ φ z) (j : Fin d) :
    wirtingerZ j (fun w ↦ (Real.exp (-φ w) : ℂ)) z =
      -wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (Real.exp (-φ z) : ℂ) := by
  unfold wirtingerZ
  rw [fderiv_exp_neg_ofReal hφ, fderiv_exp_neg_ofReal hφ]
  ring

lemma wirtingerZBar_exp_neg_ofReal {φ : ℂᵈ → ℝ} {z : ℂᵈ} (hφ : DifferentiableAt ℝ φ z)
    (j : Fin d) :
    wirtingerZBar j (fun w ↦ (Real.exp (-φ w) : ℂ)) z =
      -wirtingerZBar j (fun w ↦ (φ w : ℂ)) z * (Real.exp (-φ z) : ℂ) := by
  unfold wirtingerZBar
  rw [fderiv_exp_neg_ofReal hφ, fderiv_exp_neg_ofReal hφ]
  ring

lemma contDiff_wirtingerZ {n : WithTop ℕ∞} {f : ℂᵈ → ℂ} (hf : ContDiff ℝ (n + 1) f) (j : Fin d) :
    ContDiff ℝ n (wirtingerZ j f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact ((hfd.clm_apply contDiff_const).sub
    (contDiff_const.mul (hfd.clm_apply contDiff_const))).div_const 2

lemma contDiff_wirtingerZBar {n : WithTop ℕ∞} {f : ℂᵈ → ℂ} (hf : ContDiff ℝ (n + 1) f)
    (j : Fin d) :
    ContDiff ℝ n (wirtingerZBar j f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact ((hfd.clm_apply contDiff_const).add
    (contDiff_const.mul (hfd.clm_apply contDiff_const))).div_const 2

lemma contDiff_dbarAdj {n : WithTop ℕ∞} {φ : ℂᵈ → ℝ} {f : ℂᵈ → ℂ}
    (hφ : ContDiff ℝ (n + 1) φ) (hf : ContDiff ℝ (n + 1) f) (j : Fin d) :
    ContDiff ℝ n (dbarAdj φ j f) := by
  have hφC : ContDiff ℝ (n + 1) (fun w ↦ (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  exact (contDiff_wirtingerZ hf j).sub
    ((contDiff_wirtingerZ hφC j).mul (hf.of_le le_self_add))

lemma hasCompactSupport_wirtingerZ {f : ℂᵈ → ℂ} (hf : HasCompactSupport f) (j : Fin d) :
    HasCompactSupport (wirtingerZ j f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact fun z hz ↦ ?_
  by_contra hnot
  have hev : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hfd : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  exact hz (by simp [wirtingerZ, hfd])

lemma hasCompactSupport_wirtingerZBar {f : ℂᵈ → ℂ} (hf : HasCompactSupport f) (j : Fin d) :
    HasCompactSupport (wirtingerZBar j f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact fun z hz ↦ ?_
  by_contra hnot
  have hev : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hfd : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  exact hz (by simp [wirtingerZBar, hfd])

lemma hasCompactSupport_dbarAdj (φ : ℂᵈ → ℝ) {f : ℂᵈ → ℂ} (hf : HasCompactSupport f) (j : Fin d) :
    HasCompactSupport (dbarAdj φ j f) :=
  (hasCompactSupport_wirtingerZ hf j).sub (hf.mul_left)

private lemma fderiv_apply_deriv {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : ContDiffAt ℝ 2 f z)
    (v w : ℂᵈ) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hfd.hasFDerivAt).fderiv
  have h2 := congrArg (fun L : ℂᵈ →L[ℝ] ℂ ↦ L w) h1
  simpa [Function.comp_def] using h2

private lemma fderiv_fderiv_symm {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : ContDiffAt ℝ 2 f z)
    (v w : ℂᵈ) :
    fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v :=
  hf.isSymmSndFDerivAt (by simp) v w

/-- **Schwarz commutation of Wirtinger derivatives:** `∂_j ∂̄_k f = ∂̄_k ∂_j f` for `C²` `f`. -/
theorem wirtingerZ_wirtingerZBar_comm {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : ContDiffAt ℝ 2 f z)
    (j k : Fin d) :
    wirtingerZ j (wirtingerZBar k f) z = wirtingerZBar k (wirtingerZ j f) z := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ : ∀ v : ℂᵈ, DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x v) z := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hfd_diff
  have h1 : ∀ u : ℂᵈ, fderiv ℝ (wirtingerZBar k f) z u =
      (fderiv ℝ (fderiv ℝ f) z u (stdBasis k) +
        Complex.I * fderiv ℝ (fderiv ℝ f) z u (stdIBasis k)) / 2 := by
    intro u
    have hdiv : wirtingerZBar k f = fun x ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ f x (stdBasis k) + Complex.I * fderiv ℝ f x (stdIBasis k)) := by
      ext x; simp [wirtingerZBar, div_eq_inv_mul]
    rw [hdiv]
    have hsum := ((happ (stdBasis k)).hasFDerivAt.fun_add
      ((happ (stdIBasis k)).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [hsum.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, fderiv_apply_deriv hf]
    ring
  have h2 : ∀ u : ℂᵈ, fderiv ℝ (wirtingerZ j f) z u =
      (fderiv ℝ (fderiv ℝ f) z u (stdBasis j) -
        Complex.I * fderiv ℝ (fderiv ℝ f) z u (stdIBasis j)) / 2 := by
    intro u
    have hdiv : wirtingerZ j f = fun x ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ f x (stdBasis j) - Complex.I * fderiv ℝ f x (stdIBasis j)) := by
      ext x; simp [wirtingerZ, div_eq_inv_mul]
    rw [hdiv]
    have hsub := ((happ (stdBasis j)).hasFDerivAt.fun_sub
      ((happ (stdIBasis j)).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [hsub.fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul, fderiv_apply_deriv hf]
    ring
  conv_lhs => rw [wirtingerZ]
  conv_rhs => rw [wirtingerZBar]
  rw [h1 (stdBasis j), h1 (stdIBasis j), h2 (stdBasis k), h2 (stdIBasis k),
    fderiv_fderiv_symm hf (stdBasis k) (stdBasis j),
    fderiv_fderiv_symm hf (stdBasis k) (stdIBasis j),
    fderiv_fderiv_symm hf (stdIBasis k) (stdBasis j),
    fderiv_fderiv_symm hf (stdIBasis k) (stdIBasis j)]
  ring

/-- Exact identification `∂̄_k ∂_j φ = MetaMathlibExt.complexHessian φ z j k`. -/
theorem wirtingerZBar_wirtingerZ_eq_complexHessian {φ : ℂᵈ → ℝ} {z : ℂᵈ}
    (hφ : ContDiffAt ℝ 2 φ z) (j k : Fin d) :
    wirtingerZBar k (wirtingerZ j (fun w ↦ (φ w : ℂ))) z =
      MetaMathlibExt.complexHessian φ z j k := by
  have hφC : ContDiffAt ℝ 2 (fun w ↦ (φ w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hfd_eq : ∀ u v : ℂᵈ,
      fderiv ℝ (fderiv ℝ (fun w ↦ (φ w : ℂ))) z u v =
        (MetaMathlibExt.realHessian φ z u v : ℂ) := by
    intro u v
    have h1 : fderiv ℝ (fun w ↦ (φ w : ℂ)) =
        fun w ↦ Complex.ofRealCLM.comp (fderiv ℝ φ w) := by
      ext w x
      by_cases hd : DifferentiableAt ℝ φ w
      · exact congrArg (fun L : ℂᵈ →L[ℝ] ℂ ↦ L x)
          (Complex.ofRealCLM.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
      · have hnot : ¬DifferentiableAt ℝ (fun w' ↦ (φ w' : ℂ)) w := fun hc ↦
          hd (Complex.reCLM.differentiableAt.comp w hc)
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnot]
        simp
    rw [h1]
    have hcomp_lin : (fun w ↦ Complex.ofRealCLM.comp (fderiv ℝ φ w)) =
        (ContinuousLinearMap.compL ℝ ℂᵈ ℝ ℂ Complex.ofRealCLM) ∘ (fderiv ℝ φ) := rfl
    rw [hcomp_lin]
    have hfdφ : DifferentiableAt ℝ (fderiv ℝ φ) z :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h2 := ((ContinuousLinearMap.compL ℝ ℂᵈ ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
      hfdφ.hasFDerivAt).fderiv
    rw [h2]
    rfl
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ (φ w : ℂ))) z :=
    (hφC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ : ∀ v : ℂᵈ, DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun w ↦ (φ w : ℂ)) x v) z := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hfd_diff
  have h2 : ∀ u : ℂᵈ, fderiv ℝ (wirtingerZ j (fun w ↦ (φ w : ℂ))) z u =
      ((MetaMathlibExt.realHessian φ z u (stdBasis j) : ℂ) -
        Complex.I * (MetaMathlibExt.realHessian φ z u (stdIBasis j) : ℂ)) / 2 := by
    intro u
    have hdiv : wirtingerZ j (fun w ↦ (φ w : ℂ)) = fun x ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdBasis j) -
          Complex.I * fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdIBasis j)) := by
      ext x; simp [wirtingerZ, div_eq_inv_mul]
    rw [hdiv]
    have hsub := ((happ (stdBasis j)).hasFDerivAt.fun_sub
      ((happ (stdIBasis j)).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [hsub.fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul, fderiv_apply_deriv hφC, hfd_eq]
    ring
  rw [wirtingerZBar, h2 (stdBasis k), h2 (stdIBasis k), MetaMathlibExt.complexHessian_apply]
  have hsymm : ∀ a b : ℂᵈ, MetaMathlibExt.realHessian φ z a b =
      MetaMathlibExt.realHessian φ z b a := fun a b ↦ hφ.isSymmSndFDerivAt (by simp) a b
  rw [hsymm (stdBasis k) (stdBasis j), hsymm (stdBasis k) (stdIBasis j),
    hsymm (stdIBasis k) (stdBasis j), hsymm (stdIBasis k) (stdIBasis j)]
  simp only [stdBasis, stdIBasis, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Commutator identity** `[δ_j, ∂̄_k] f = (∂²φ / ∂z_j ∂z̄_k) · f` for `C²` `φ, f`. -/
theorem dbarAdj_wirtingerZBar_comm {φ : ℂᵈ → ℝ} {f : ℂᵈ → ℂ} {z : ℂᵈ}
    (hφ : ContDiffAt ℝ 2 φ z) (hf : ContDiffAt ℝ 2 f z) (j k : Fin d) :
    dbarAdj φ j (wirtingerZBar k f) z - wirtingerZBar k (dbarAdj φ j f) z =
      MetaMathlibExt.complexHessian φ z j k * f z := by
  have hφC : ContDiffAt ℝ 2 (fun w ↦ (φ w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hZφ_diff : DifferentiableAt ℝ (wirtingerZ j (fun w ↦ (φ w : ℂ))) z := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ (φ w : ℂ))) z :=
      (hφC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdBasis j)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).differentiableAt.comp z hfd
    have h2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdIBasis j)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (stdIBasis j)).differentiableAt.comp z hfd
    have hdiv : wirtingerZ j (fun w ↦ (φ w : ℂ)) = fun x ↦
        (fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdBasis j) -
          Complex.I * fderiv ℝ (fun w ↦ (φ w : ℂ)) x (stdIBasis j)) * (2 : ℂ)⁻¹ := by
      ext x; simp [wirtingerZ, div_eq_mul_inv]
    rw [hdiv]
    exact (h1.fun_sub (h2.const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
  have hZf_diff : DifferentiableAt ℝ (wirtingerZ j f) z := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x (stdBasis j)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).differentiableAt.comp z hfd
    have h2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x (stdIBasis j)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (stdIBasis j)).differentiableAt.comp z hfd
    have hdiv : wirtingerZ j f = fun x ↦
        (fderiv ℝ f x (stdBasis j) - Complex.I * fderiv ℝ f x (stdIBasis j)) * (2 : ℂ)⁻¹ := by
      ext x; simp [wirtingerZ, div_eq_mul_inv]
    rw [hdiv]
    exact (h1.fun_sub (h2.const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
  have hf_diff : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  unfold dbarAdj
  rw [wirtingerZBar_sub hZf_diff (hZφ_diff.fun_mul hf_diff),
    wirtingerZBar_mul hZφ_diff hf_diff,
    wirtingerZ_wirtingerZBar_comm hf j k,
    wirtingerZBar_wirtingerZ_eq_complexHessian hφ j k]
  ring

/-- **Schwarz commutation of antiholomorphic Wirtinger derivatives:** `∂̄_j ∂̄_k f = ∂̄_k ∂̄_j f`
for `C²` `f`. -/
theorem wirtingerZBar_wirtingerZBar_comm {f : ℂᵈ → ℂ} {z : ℂᵈ} (hf : ContDiffAt ℝ 2 f z)
    (j k : Fin d) :
    wirtingerZBar j (wirtingerZBar k f) z = wirtingerZBar k (wirtingerZBar j f) z := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ : ∀ v : ℂᵈ, DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x v) z := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hfd_diff
  have h1 : ∀ (m : Fin d) (u : ℂᵈ), fderiv ℝ (wirtingerZBar m f) z u =
      (fderiv ℝ (fderiv ℝ f) z u (stdBasis m) +
        Complex.I * fderiv ℝ (fderiv ℝ f) z u (stdIBasis m)) / 2 := by
    intro m u
    have hdiv : wirtingerZBar m f = fun x ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ f x (stdBasis m) + Complex.I * fderiv ℝ f x (stdIBasis m)) := by
      ext x; simp [wirtingerZBar, div_eq_inv_mul]
    rw [hdiv]
    have hsum := ((happ (stdBasis m)).hasFDerivAt.fun_add
      ((happ (stdIBasis m)).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [hsum.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, fderiv_apply_deriv hf]
    ring
  conv_lhs => rw [wirtingerZBar]
  conv_rhs => rw [wirtingerZBar]
  rw [h1 k (stdBasis j), h1 k (stdIBasis j), h1 j (stdBasis k), h1 j (stdIBasis k),
    fderiv_fderiv_symm hf (stdBasis k) (stdBasis j),
    fderiv_fderiv_symm hf (stdBasis k) (stdIBasis j),
    fderiv_fderiv_symm hf (stdIBasis k) (stdBasis j),
    fderiv_fderiv_symm hf (stdIBasis k) (stdIBasis j)]
  ring

/-- Exact cancellation `δ_j (e^φ η) = e^φ (∂_j η)` for `C¹` `φ, η`. -/
theorem dbarAdj_exp_mul {φ : ℂᵈ → ℝ} {η : ℂᵈ → ℂ} {z : ℂᵈ} (hφ : DifferentiableAt ℝ φ z)
    (hη : DifferentiableAt ℝ η z) (j : Fin d) :
    dbarAdj φ j (fun w ↦ (Real.exp (φ w) : ℂ) * η w) z =
      (Real.exp (φ z) : ℂ) * wirtingerZ j η z := by
  have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (φ w) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (Real.differentiableAt_exp.comp z hφ)
  have hZexp : wirtingerZ j (fun w ↦ (Real.exp (φ w) : ℂ)) z =
      wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (Real.exp (φ z) : ℂ) := by
    have hneg := wirtingerZ_exp_neg_ofReal (φ := fun w ↦ -φ w) hφ.neg j
    have heq1 : (fun w ↦ (Real.exp (- -φ w) : ℂ)) = fun w ↦ (Real.exp (φ w) : ℂ) := by
      ext w; simp
    have heq2 : (fun w ↦ ((-φ w : ℝ) : ℂ)) = fun w ↦ (-1 : ℂ) * (φ w : ℂ) := by
      ext w; simp
    have hφC : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z hφ
    rw [heq1, heq2, wirtingerZ_const_mul hφC] at hneg
    simpa using hneg
  unfold dbarAdj
  rw [wirtingerZ_mul hexp_d hη j, hZexp]
  ring

/-- **Cauchy–Riemann criterion on `ℂᵈ`:** a real-differentiable function whose antiholomorphic
Wirtinger derivatives all vanish at `z` is complex-differentiable at `z`. -/
theorem differentiableAt_complex_of_wirtingerZBar_eq_zero {f : ℂᵈ → ℂ} {z : ℂᵈ}
    (hf : DifferentiableAt ℝ f z) (hcr : ∀ j : Fin d, wirtingerZBar j f z = 0) :
    DifferentiableAt ℂ f z := by
  let L : ℂᵈ →L[ℝ] ℂ := fderiv ℝ f z
  have hLI : ∀ j : Fin d, L (stdIBasis j) = Complex.I * L (stdBasis j) := by
    intro j
    have hj := hcr j
    unfold wirtingerZBar at hj
    have hsum : L (stdBasis j) + Complex.I * L (stdIBasis j) = 0 := by
      have h2 : (L (stdBasis j) + Complex.I * L (stdIBasis j)) / 2 = 0 := hj
      exact (div_eq_zero_iff.mp h2).resolve_right (by norm_num)
    have hmul := congrArg (fun c : ℂ ↦ (-Complex.I) * c) hsum
    simp only [mul_zero, mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    linear_combination hmul
  let Lc : ℂᵈ →L[ℂ] ℂ :=
    ∑ j : Fin d, L (stdBasis j) • (EuclideanSpace.proj (𝕜 := ℂ) j : ℂᵈ →L[ℂ] ℂ)
  have hLeq : Lc.restrictScalars ℝ = L := by
    ext w
    have hw : w = ∑ j : Fin d, ((w j).re • stdBasis j + (w j).im • stdIBasis j) := by
      ext i
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, stdBasis, stdIBasis, EuclideanSpace.single, PiLp.single_apply,
        Finset.sum_add_distrib, Complex.real_smul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (Complex.re_add_im (w i)).symm
    conv_rhs => rw [hw]
    rw [map_sum]
    change Lc w = _
    simp only [Lc, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, map_add, map_smul, hLI]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]
    have hri := (Complex.re_add_im (w j)).symm
    calc L (stdBasis j) * w j
        = L (stdBasis j) * ((w j).re + (w j).im * Complex.I) := by rw [← hri]
      _ = (w j).re * L (stdBasis j) + (w j).im * (Complex.I * L (stdBasis j)) := by ring
  have hfdR : HasFDerivAt f (Lc.restrictScalars ℝ) z := by
    rw [hLeq]; exact hf.hasFDerivAt
  have hfdC : HasFDerivAt f Lc z :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ).mp hfdR)
  exact hfdC.differentiableAt

/-! ### 2. Coordinate integration by parts on `ℂᵈ` -/

/-- Real-linear isometry `ℂᵈ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2)` separating real and
imaginary coordinates. -/
noncomputable def realCoordsEquiv : ℂᵈ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : Fin d × Fin 2 ↦
    if p.2 = 0 then (z p.1).re else (z p.1).im
  map_add' z w := by
    ext p; cases p with | mk j b => fin_cases b <;> simp
  map_smul' r z := by
    ext p; cases p with | mk j b => fin_cases b <;> simp
  invFun x := WithLp.toLp 2 fun j : Fin d ↦
    (⟨x (j, 0), x (j, 1)⟩ : ℂ)
  left_inv z := by
    ext j; exact Complex.eta (z j)
  right_inv x := by
    ext p; cases p with | mk j b => fin_cases b <;> rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    change (z j).re ^ 2 + (z j).im ^ 2 = (z j).re * (z j).re + (z j).im * (z j).im
    ring

lemma realCoordsEquiv_symm_apply (x : EuclideanSpace ℝ (Fin d × Fin 2)) (j : Fin d) :
    (realCoordsEquiv.symm x) j = ⟨x (j, 0), x (j, 1)⟩ := rfl

lemma realCoordsEquiv_symm_add_single (p₀ : Fin d × Fin 2) (x : EuclideanSpace ℝ (Fin d × Fin 2))
    (t : ℝ) :
    realCoordsEquiv.symm (x + t • EuclideanSpace.single p₀ (1 : ℝ)) =
      realCoordsEquiv.symm x + t • (if p₀.2 = 0 then stdBasis p₀.1 else stdIBasis p₀.1) := by
  ext j
  rw [PiLp.add_apply, PiLp.smul_apply, realCoordsEquiv_symm_apply, realCoordsEquiv_symm_apply]
  rcases p₀ with ⟨j₀, b⟩
  fin_cases b
  · by_cases hj : j = j₀
    · subst hj
      apply Complex.ext <;>
        simp [stdBasis, EuclideanSpace.single, Complex.real_smul]
    · apply Complex.ext <;>
        simp [stdBasis, EuclideanSpace.single, hj]
  · by_cases hj : j = j₀
    · subst hj
      apply Complex.ext <;>
        simp [stdIBasis, EuclideanSpace.single, Complex.real_smul]
    · apply Complex.ext <;>
        simp [stdIBasis, EuclideanSpace.single, hj]

/-- Divergence theorem in a single real coordinate direction on `ℂᵈ`: for every compactly supported
`C¹` function `F : ℂᵈ → ℂ` and every coordinate direction `e_j` or `i e_j`,
`∫ z : ℂᵈ, fderiv ℝ F z e = 0`. -/
theorem integral_fderiv_coord_eq_zero {F : ℂᵈ → ℂ} (hF : ContDiff ℝ 1 F)
    (hF_cs : HasCompactSupport F) (p₀ : Fin d × Fin 2) :
    (∫ z : ℂᵈ, fderiv ℝ F z (if p₀.2 = 0 then stdBasis p₀.1 else stdIBasis p₀.1)) = 0 := by
  let e : ℂᵈ := if p₀.2 = 0 then stdBasis p₀.1 else stdIBasis p₀.1
  let G : ℂᵈ → ℂ := fun z ↦ fderiv ℝ F z e
  let ι := Fin d × Fin 2
  let split1 : (ι → ℝ) ≃ᵐ ({p : ι // p = p₀} → ℝ) × ({p : ι // p ≠ p₀} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun p ↦ p = p₀)
  let uniq : ({p : ι // p = p₀} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : {p : ι // p = p₀} ↦ ℝ)
  let Φ : ℂᵈ ≃ᵐ ℝ × ({p : ι // p ≠ p₀} → ℝ) :=
    ((realCoordsEquiv (d := d)).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm).trans
      (split1.trans (uniq.prodCongr (MeasurableEquiv.refl _)))
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
    have h1 : MeasurePreserving (realCoordsEquiv (d := d)).toHomeomorph.toMeasurableEquiv
        volume volume :=
      (realCoordsEquiv (d := d)).measurePreserving
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
    have h3 : MeasurePreserving split1 volume (volume.prod volume) := by
      have h3' := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun p ↦ p = p₀)
      rw [Measure.volume_eq_prod] at h3'
      convert h3' using 1
      congr 1
      have hfin : (Subtype.fintype fun p : ι ↦ p = p₀) = Fintype.subtypeEq p₀ :=
        Subsingleton.elim _ _
      rw [hfin]
    have h4 : MeasurePreserving (uniq.prodCongr (MeasurableEquiv.refl _))
        (volume.prod (volume : Measure ({p : ι // p ≠ p₀} → ℝ)))
        (volume.prod (volume : Measure ({p : ι // p ≠ p₀} → ℝ))) :=
      (volume_preserving_piUnique (fun _ : {p : ι // p = p₀} ↦ ℝ)).prod
        (MeasurePreserving.id (volume : Measure ({p : ι // p ≠ p₀} → ℝ)))
    exact h4.comp (h3.comp (h2.comp h1))
  have hG_cont : Continuous G :=
    (ContinuousLinearMap.apply ℝ ℂ e).continuous.comp (hF.continuous_fderiv one_ne_zero)
  have hG_cs : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hF_cs.isCompact fun z hz ↦ ?_
    by_contra hnot
    have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      have hopen : IsOpen (tsupport F)ᶜ := isClosed_tsupport F |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hfd : fderiv ℝ F z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    exact hz (by simp [G, hfd])
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hpush : (∫ z : ℂᵈ, G z) =
      ∫ q : ℝ × ({p : ι // p ≠ p₀} → ℝ), G (Φ.symm q) ∂(volume.prod volume) := by
    rw [← hΦ_mp.symm.integral_comp']
  rw [hpush]
  have hprod_int : Integrable (fun q : ℝ × ({p : ι // p ≠ p₀} → ℝ) ↦ G (Φ.symm q))
      (volume.prod volume) :=
    (hΦ_mp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hG_int
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  -- For fixed transverse coordinates `y`, `t ↦ F (Φ.symm (t, y))` is `C_c¹` on `ℝ` with
  -- derivative `G (Φ.symm (t, y))`.
  have hline : ∀ t : ℝ, Φ.symm (t, y) = Φ.symm (0, y) + t • e := by
    intro t
    have hcoord : ∀ p : ι,
        (split1.symm (uniq.symm t, y)) p =
          (split1.symm (uniq.symm 0, y)) p + t * (if p = p₀ then 1 else 0) := by
      intro p
      by_cases hp : p = p₀
      · subst hp
        simp [split1, uniq]
      · simp [split1, hp]
    have hlp : WithLp.toLp 2 (split1.symm (uniq.symm t, y)) =
        WithLp.toLp 2 (split1.symm (uniq.symm 0, y)) + t • EuclideanSpace.single p₀ (1 : ℝ) := by
      ext p
      simpa [EuclideanSpace.single, PiLp.single_apply, eq_comm] using hcoord p
    change realCoordsEquiv.symm (WithLp.toLp 2 (split1.symm (uniq.symm t, y))) =
      realCoordsEquiv.symm (WithLp.toLp 2 (split1.symm (uniq.symm 0, y))) + t • e
    rw [hlp, realCoordsEquiv_symm_add_single p₀]
  obtain ⟨R, hR⟩ := hF_cs.isCompact.isBounded.subset_closedBall (0 : ℂᵈ)
  let M : ℝ := max R 0 + ‖Φ.symm (0, y)‖ + 1
  have hM_pos : 0 < M := by positivity
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rcases p₀ with ⟨j₀, b⟩
    fin_cases b
    · simp [stdBasis]
    · simp [stdIBasis, norm_smul]
  have hvan_F : ∀ t : ℝ, M ≤ |t| → F (Φ.symm (0, y) + t • e) = 0 := by
    intro t ht
    by_contra hne
    have hmem : Φ.symm (0, y) + t • e ∈ closedBall (0 : ℂᵈ) R := hR (subset_tsupport F hne)
    rw [mem_closedBall_zero_iff] at hmem
    have htri : |t| - ‖Φ.symm (0, y)‖ ≤ ‖Φ.symm (0, y) + t • e‖ := by
      have h1 := norm_add_le (Φ.symm (0, y) + t • e) (-Φ.symm (0, y))
      rw [add_neg_cancel_comm, norm_neg, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at h1
      linarith
    linarith [le_max_left R 0]
  have hvan_G : ∀ t : ℝ, M < |t| → G (Φ.symm (0, y) + t • e) = 0 := by
    intro t ht
    have hnorm_gt : R < ‖Φ.symm (0, y) + t • e‖ := by
      have htri : |t| - ‖Φ.symm (0, y)‖ ≤ ‖Φ.symm (0, y) + t • e‖ := by
        have h1 := norm_add_le (Φ.symm (0, y) + t • e) (-Φ.symm (0, y))
        rw [add_neg_cancel_comm, norm_neg, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at h1
        linarith
      linarith [le_max_left R 0]
    have hev : F =ᶠ[𝓝 (Φ.symm (0, y) + t • e)] fun _ ↦ (0 : ℂ) := by
      filter_upwards
        [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖Φ.symm (0, y) + t • e‖ - R))]
        with w hw
      have hdist : ‖w - (Φ.symm (0, y) + t • e)‖ < ‖Φ.symm (0, y) + t • e‖ - R :=
        mem_ball_iff_norm.mp hw
      have hgt : R < ‖w‖ := by
        have := norm_sub_norm_le (Φ.symm (0, y) + t • e) w
        rw [norm_sub_rev] at this
        linarith
      by_contra hne
      have hmem := hR (subset_tsupport F hne)
      rw [mem_closedBall_zero_iff] at hmem
      linarith
    have hfd : fderiv ℝ F (Φ.symm (0, y) + t • e) = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    dsimp only [G]
    rw [hfd]
    simp
  dsimp only [Pi.zero_apply]
  have hcongr : (fun t : ℝ ↦ G (Φ.symm (t, y))) = fun t : ℝ ↦ G (Φ.symm (0, y) + t • e) :=
    funext fun t ↦ congrArg G (hline t)
  rw [hcongr]
  have hInt : (∫ t : ℝ, G (Φ.symm (0, y) + t • e)) =
      ∫ t in (-(M + 1))..(M + 1), G (Φ.symm (0, y) + t • e) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    refine hvan_G t ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [hInt]
  have hderiv : ∀ t ∈ uIcc (-(M + 1)) (M + 1),
      HasDerivAt (fun s : ℝ ↦ F (Φ.symm (0, y) + s • e)) (G (Φ.symm (0, y) + t • e)) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ Φ.symm (0, y) + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add (Φ.symm (0, y))
    exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t harg
  have hcont_line : Continuous (fun t : ℝ ↦ G (Φ.symm (0, y) + t • e)) := by
    let L : ℝ →L[ℝ] ℂᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e
    exact hG_cont.comp (continuous_const.add L.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_line.intervalIntegrable (-(M + 1)) (M + 1)),
    hvan_F (M + 1) (by rw [abs_of_pos (by linarith)]; linarith),
    hvan_F (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self]

lemma integral_wirtingerZBar_eq_zero {F : ℂᵈ → ℂ} (hF : ContDiff ℝ 1 F)
    (hF_cs : HasCompactSupport F) (j : Fin d) :
    (∫ z : ℂᵈ, wirtingerZBar j F z) = 0 := by
  have h1 := integral_fderiv_coord_eq_zero hF hF_cs (j, 0)
  have h2 := integral_fderiv_coord_eq_zero hF hF_cs (j, 1)
  simp only [↓reduceIte, one_ne_zero] at h1 h2
  have hint : ∀ e : ℂᵈ, Integrable (fun z : ℂᵈ ↦ fderiv ℝ F z e) volume := fun e ↦ by
    have hc : Continuous (fun z : ℂᵈ ↦ fderiv ℝ F z e) :=
      (ContinuousLinearMap.apply ℝ ℂ e).continuous.comp (hF.continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ fderiv ℝ F z e) :=
      HasCompactSupport.of_support_subset_isCompact hF_cs.isCompact fun z hz ↦ by
        by_contra hnot
        have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd : fderiv ℝ F z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        exact hz (by simp [hfd])
    exact hc.integrable_of_hasCompactSupport hcs
  have heq : (fun z : ℂᵈ ↦ wirtingerZBar j F z) =
      fun z : ℂᵈ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ F z (stdBasis j) +
        Complex.I * fderiv ℝ F z (stdIBasis j)) := by
    ext z; simp [wirtingerZBar, div_eq_inv_mul]
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hint (stdBasis j)) ((hint (stdIBasis j)).const_mul Complex.I),
    MeasureTheory.integral_const_mul, h1, h2]
  simp

lemma integral_wirtingerZ_eq_zero {F : ℂᵈ → ℂ} (hF : ContDiff ℝ 1 F)
    (hF_cs : HasCompactSupport F) (j : Fin d) :
    (∫ z : ℂᵈ, wirtingerZ j F z) = 0 := by
  have h1 := integral_fderiv_coord_eq_zero hF hF_cs (j, 0)
  have h2 := integral_fderiv_coord_eq_zero hF hF_cs (j, 1)
  simp only [↓reduceIte, one_ne_zero] at h1 h2
  have hint : ∀ e : ℂᵈ, Integrable (fun z : ℂᵈ ↦ fderiv ℝ F z e) volume := fun e ↦ by
    have hc : Continuous (fun z : ℂᵈ ↦ fderiv ℝ F z e) :=
      (ContinuousLinearMap.apply ℝ ℂ e).continuous.comp (hF.continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ fderiv ℝ F z e) :=
      HasCompactSupport.of_support_subset_isCompact hF_cs.isCompact fun z hz ↦ by
        by_contra hnot
        have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd : fderiv ℝ F z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        exact hz (by simp [hfd])
    exact hc.integrable_of_hasCompactSupport hcs
  have heq : (fun z : ℂᵈ ↦ wirtingerZ j F z) =
      fun z : ℂᵈ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ F z (stdBasis j) -
        Complex.I * fderiv ℝ F z (stdIBasis j)) := by
    ext z; simp [wirtingerZ, div_eq_inv_mul]
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (hint (stdBasis j)) ((hint (stdIBasis j)).const_mul Complex.I),
    MeasureTheory.integral_const_mul, h1, h2]
  simp

/-- Weighted `∂̄` integration by parts:
`∫ conj(∂̄_j u) · v · e^{-φ} = - ∫ conj(u) · (δ_j v) · e^{-φ}` for `C_c¹` `u, v`. -/
theorem integral_conj_wirtingerZBar_mul_exp {φ : ℂᵈ → ℝ} {u v : ℂᵈ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_cs : HasCompactSupport u) (j : Fin d) :
    (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar j u z) * v z * (Real.exp (-φ z) : ℂ)) =
      -(∫ z : ℂᵈ, starRingEnd ℂ (u z) * dbarAdj φ j v z * (Real.exp (-φ z) : ℂ)) := by
  let eφ : ℂᵈ → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  have heφ_c1 : ContDiff ℝ 1 eφ :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have hu_conj_c1 : ContDiff ℝ 1 (fun z ↦ starRingEnd ℂ (u z)) :=
    Complex.conjCLE.contDiff.comp hu
  let F : ℂᵈ → ℂ := fun z ↦ starRingEnd ℂ (u z) * (v z * eφ z)
  have hF_c1 : ContDiff ℝ 1 F := hu_conj_c1.mul (hv.mul heφ_c1)
  have hF_cs : HasCompactSupport F := by
    refine (HasCompactSupport.comp_left hu_cs (map_zero _)).mul_right
  have hZ_F : ∀ z : ℂᵈ, wirtingerZ j F z =
      starRingEnd ℂ (wirtingerZBar j u z) * v z * eφ z +
        starRingEnd ℂ (u z) * dbarAdj φ j v z * eφ z := by
    intro z
    have h1 := hu_conj_c1.differentiable one_ne_zero z
    have h2 := hv.differentiable one_ne_zero z
    have h3 := heφ_c1.differentiable one_ne_zero z
    have h4 := hu.differentiable one_ne_zero z
    have h5 := hφ.differentiable one_ne_zero z
    change wirtingerZ j (fun w ↦ starRingEnd ℂ (u w) * (v w * eφ w)) z = _
    rw [wirtingerZ_mul h1 (h2.fun_mul h3), wirtingerZ_mul h2 h3,
      wirtingerZ_conj h4, wirtingerZ_exp_neg_ofReal h5]
    unfold dbarAdj
    dsimp only [eφ]
    ring
  have hint1 : Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar j u z) * v z * eφ z) volume := by
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar j u z) * v z * eφ z) :=
      ((Complex.continuous_conj.comp (contDiff_wirtingerZBar (n := 0) hu j).continuous).mul
        hv.continuous).mul heφ_c1.continuous
    have hcs : HasCompactSupport
        (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar j u z) * v z * eφ z) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_wirtingerZBar hu_cs j).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (u z) * dbarAdj φ j v z * eφ z) volume := by
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (u z) * dbarAdj φ j v z * eφ z) :=
      ((Complex.continuous_conj.comp hu.continuous).mul
        (contDiff_dbarAdj (n := 0) hφ hv j).continuous).mul heφ_c1.continuous
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (u z) * dbarAdj φ j v z * eφ z) :=
      HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hzero := integral_wirtingerZ_eq_zero hF_c1 hF_cs j
  simp_rw [hZ_F] at hzero
  rw [MeasureTheory.integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Dual weighted integration by parts:
`∫ conj(δ_j u) · v · e^{-φ} = - ∫ conj(u) · (∂̄_j v) · e^{-φ}` for `C_c¹` `u, v`. -/
theorem integral_conj_dbarAdj_mul_exp {φ : ℂᵈ → ℝ} {u v : ℂᵈ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hv_cs : HasCompactSupport v) (j : Fin d) :
    (∫ z : ℂᵈ, starRingEnd ℂ (dbarAdj φ j u z) * v z * (Real.exp (-φ z) : ℂ)) =
      -(∫ z : ℂᵈ, starRingEnd ℂ (u z) * wirtingerZBar j v z * (Real.exp (-φ z) : ℂ)) := by
  have h := integral_conj_wirtingerZBar_mul_exp hφ hv hu hv_cs j
  have hconj := congrArg (starRingEnd ℂ) h
  rw [← integral_conj, map_neg, ← integral_conj] at hconj
  have h1 : (fun z : ℂᵈ ↦ starRingEnd ℂ (starRingEnd ℂ (wirtingerZBar j v z) * u z *
      (Real.exp (-φ z) : ℂ))) =
      fun z : ℂᵈ ↦ starRingEnd ℂ (u z) * wirtingerZBar j v z * (Real.exp (-φ z) : ℂ) := by
    ext z
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have h2 : (fun z : ℂᵈ ↦ starRingEnd ℂ (starRingEnd ℂ (v z) * dbarAdj φ j u z *
      (Real.exp (-φ z) : ℂ))) =
      fun z : ℂᵈ ↦ starRingEnd ℂ (dbarAdj φ j u z) * v z * (Real.exp (-φ z) : ℂ) := by
    ext z
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [h1, h2] at hconj
  exact neg_eq_iff_eq_neg.mp hconj.symm

/-! ### 3. Exact Bochner–Kodaira–Hörmander identity and inequality on `C_c²(ℂᵈ, ℂ)^d` -/

private lemma norm_sq_complex_eq_re (c : ℂ) : ‖c‖ ^ 2 = (starRingEnd ℂ c * c).re := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Exact Bochner–Kodaira–Hörmander identity** for compactly supported `C²` `(0, 1)`-forms
`α : Fin d → ℂᵈ → ℂ` and `C²` real weights `φ : ℂᵈ → ℝ`:
`‖∂̄*_φ α‖²_φ + (1/2) ‖∂̄ α‖²_φ = ∑_{j,k} ‖∂̄_k α_j‖²_φ + ∫ ⟨(∂²φ) α, α⟩ e^{-φ}`. -/
theorem bochner_kodaira_identity {φ : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {α : Fin d → ℂᵈ → ℂ} (hα : ∀ j : Fin d, ContDiff ℝ 2 (α j))
    (hα_cs : ∀ j : Fin d, HasCompactSupport (α j)) :
    (∫ z : ℂᵈ, ‖∑ j : Fin d, dbarAdj φ j (α j) z‖ ^ 2 * Real.exp (-φ z)) +
      (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
        ∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z - wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z) =
    (∑ j : Fin d, ∑ k : Fin d,
        ∫ z : ℂᵈ, ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) +
      ∫ z : ℂᵈ, (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
          Real.exp (-φ z) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hα1 : ∀ j : Fin d, ContDiff ℝ 1 (α j) := fun j ↦ (hα j).of_le (by norm_num)
  have heφ_cont : Continuous (fun z : ℂᵈ ↦ (Real.exp (-φ z) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hpair : ∀ j k : Fin d,
      (∫ z : ℂᵈ, starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
          (Real.exp (-φ z) : ℂ)) =
      (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
          (Real.exp (-φ z) : ℂ)) +
      (∫ z : ℂᵈ, starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
          (Real.exp (-φ z) : ℂ)) := by
    intro j k
    have hdk_c1 : ContDiff ℝ 1 (dbarAdj φ k (α k)) := contDiff_dbarAdj (n := 1) hφ (hα k) k
    have hdk_cs : HasCompactSupport (dbarAdj φ k (α k)) := hasCompactSupport_dbarAdj φ (hα_cs k) k
    have hZbar_c1 : ContDiff ℝ 1 (wirtingerZBar j (α k)) :=
      contDiff_wirtingerZBar (n := 1) (hα k) j
    have h1 := integral_conj_dbarAdj_mul_exp hφ1 (hα1 j) hdk_c1 hdk_cs j
    have h2 := integral_conj_wirtingerZBar_mul_exp hφ1 (hα1 j) hZbar_c1 (hα_cs j) k
    have hcomm : ∀ z : ℂᵈ,
        -(starRingEnd ℂ (α j z) * wirtingerZBar j (dbarAdj φ k (α k)) z *
            (Real.exp (-φ z) : ℂ)) =
        -(starRingEnd ℂ (α j z) * dbarAdj φ k (wirtingerZBar j (α k)) z *
            (Real.exp (-φ z) : ℂ)) +
          starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
            (Real.exp (-φ z) : ℂ) := by
      intro z
      have hc := dbarAdj_wirtingerZBar_comm hφ.contDiffAt (hα k).contDiffAt k j (z := z)
      linear_combination (starRingEnd ℂ (α j z) * (Real.exp (-φ z) : ℂ)) * hc
    have hint_a : Integrable
        (fun z : ℂᵈ ↦ -(starRingEnd ℂ (α j z) * dbarAdj φ k (wirtingerZBar j (α k)) z *
          (Real.exp (-φ z) : ℂ))) volume := by
      have hc : Continuous (fun z : ℂᵈ ↦ -(starRingEnd ℂ (α j z) *
          dbarAdj φ k (wirtingerZBar j (α k)) z * (Real.exp (-φ z) : ℂ))) :=
        (((Complex.continuous_conj.comp (hα j).continuous).mul
          (contDiff_dbarAdj (n := 0) hφ1 hZbar_c1 k).continuous).mul heφ_cont).neg
      have hcs : HasCompactSupport (fun z : ℂᵈ ↦ -(starRingEnd ℂ (α j z) *
          dbarAdj φ k (wirtingerZBar j (α k)) z * (Real.exp (-φ z) : ℂ))) :=
        HasCompactSupport.of_support_subset_isCompact (hα_cs j).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hc.integrable_of_hasCompactSupport hcs
    have hint_b : Integrable
        (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
          (Real.exp (-φ z) : ℂ)) volume := by
      have hH_cont : Continuous (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) := by
        have heq : (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) =
            wirtingerZBar j (wirtingerZ k (fun w ↦ (φ w : ℂ))) :=
          funext fun z ↦ (wirtingerZBar_wirtingerZ_eq_complexHessian hφ.contDiffAt k j).symm
        rw [heq]
        have hφC : ContDiff ℝ 2 (fun w ↦ (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
        exact (contDiff_wirtingerZBar (n := 0) (contDiff_wirtingerZ (n := 1) hφC k) j).continuous
      have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) *
          MetaMathlibExt.complexHessian φ z k j * α k z * (Real.exp (-φ z) : ℂ)) :=
        (((Complex.continuous_conj.comp (hα j).continuous).mul hH_cont).mul
          (hα k).continuous).mul heφ_cont
      have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) *
          MetaMathlibExt.complexHessian φ z k j * α k z * (Real.exp (-φ z) : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (hα_cs j).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hc.integrable_of_hasCompactSupport hcs
    rw [h1, ← MeasureTheory.integral_neg]
    have hneg_fn : (fun z : ℂᵈ ↦ -(starRingEnd ℂ (α j z) *
        wirtingerZBar j (dbarAdj φ k (α k)) z * (Real.exp (-φ z) : ℂ))) =
        fun z : ℂᵈ ↦ -(starRingEnd ℂ (α j z) * dbarAdj φ k (wirtingerZBar j (α k)) z *
          (Real.exp (-φ z) : ℂ)) +
          starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
            (Real.exp (-φ z) : ℂ) := funext hcomm
    rw [hneg_fn, MeasureTheory.integral_add hint_a hint_b, MeasureTheory.integral_neg, ← h2]
  -- Expand `‖∑_j δ_j α_j‖² e^{-φ}` as the real part of the double sum.
  have hint_adj : ∀ j k : Fin d, Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
        (Real.exp (-φ z) : ℂ)) volume := fun j k ↦ by
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (dbarAdj φ j (α j) z) *
        dbarAdj φ k (α k) z * (Real.exp (-φ z) : ℂ)) :=
      ((Complex.continuous_conj.comp (contDiff_dbarAdj (n := 0) hφ1 (hα1 j) j).continuous).mul
        (contDiff_dbarAdj (n := 0) hφ1 (hα1 k) k).continuous).mul heφ_cont
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (dbarAdj φ j (α j) z) *
        dbarAdj φ k (α k) z * (Real.exp (-φ z) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_dbarAdj φ (hα_cs j) j).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_cross : ∀ j k : Fin d, Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
        (Real.exp (-φ z) : ℂ)) volume := fun j k ↦ by
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar k (α j) z) *
        wirtingerZBar j (α k) z * (Real.exp (-φ z) : ℂ)) :=
      ((Complex.continuous_conj.comp (contDiff_wirtingerZBar (n := 0) (hα1 j) k).continuous).mul
        (contDiff_wirtingerZBar (n := 0) (hα1 k) j).continuous).mul heφ_cont
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar k (α j) z) *
        wirtingerZBar j (α k) z * (Real.exp (-φ z) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_wirtingerZBar (hα_cs j) k).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_diag : ∀ j k : Fin d, Integrable
      (fun z : ℂᵈ ↦ ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) volume := fun j k ↦ by
    have hc : Continuous (fun z : ℂᵈ ↦ ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) :=
      ((contDiff_wirtingerZBar (n := 0) (hα1 j) k).continuous.norm.pow 2).mul
        (Real.continuous_exp.comp hφ.continuous.neg)
    have hcs : HasCompactSupport
        (fun z : ℂᵈ ↦ ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_wirtingerZBar (hα_cs j) k).isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_hess : ∀ j k : Fin d, Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
        (Real.exp (-φ z) : ℂ)) volume := fun j k ↦ by
    have hH_cont : Continuous (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) := by
      have heq : (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) =
          wirtingerZBar j (wirtingerZ k (fun w ↦ (φ w : ℂ))) :=
        funext fun z ↦ (wirtingerZBar_wirtingerZ_eq_complexHessian hφ.contDiffAt k j).symm
      rw [heq]
      have hφC : ContDiff ℝ 2 (fun w ↦ (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
      exact (contDiff_wirtingerZBar (n := 0) (contDiff_wirtingerZ (n := 1) hφC k) j).continuous
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) *
        MetaMathlibExt.complexHessian φ z k j * α k z * (Real.exp (-φ z) : ℂ)) :=
      (((Complex.continuous_conj.comp (hα j).continuous).mul hH_cont).mul
        (hα k).continuous).mul heφ_cont
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (α j z) *
        MetaMathlibExt.complexHessian φ z k j * α k z * (Real.exp (-φ z) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (hα_cs j).isCompact fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hLHS1 : (∫ z : ℂᵈ, ‖∑ j : Fin d, dbarAdj φ j (α j) z‖ ^ 2 * Real.exp (-φ z)) =
      ∑ j : Fin d, ∑ k : Fin d,
        (∫ z : ℂᵈ, starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
          (Real.exp (-φ z) : ℂ)).re := by
    have hpt : (fun z : ℂᵈ ↦ ‖∑ j : Fin d, dbarAdj φ j (α j) z‖ ^ 2 * Real.exp (-φ z)) =
        fun z : ℂᵈ ↦ ∑ j : Fin d, ∑ k : Fin d,
          (starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
            (Real.exp (-φ z) : ℂ)).re := by
      ext z
      rw [norm_sq_complex_eq_re, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hint_adj_re : ∀ j k : Fin d, Integrable (fun z : ℂᵈ ↦
        (starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
          (Real.exp (-φ z) : ℂ)).re) volume := fun j k ↦
      Complex.reCLM.integrable_comp (hint_adj j k)
    rw [hpt, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_adj_re j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_adj_re j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Complex.reCLM.integral_comp_comm (hint_adj j k)
  have hLHS2 : ∑ j : Fin d, ∑ k : Fin d,
      (∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z - wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) =
      2 * (∑ j : Fin d, ∑ k : Fin d, ∫ z : ℂᵈ, ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) -
      2 * (∑ j : Fin d, ∑ k : Fin d,
        (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
          (Real.exp (-φ z) : ℂ)).re) := by
    have hpt : ∀ j k : Fin d,
        (∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z - wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) =
        (∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z‖ ^ 2 * Real.exp (-φ z)) +
          (∫ z : ℂᵈ, ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) -
          2 * (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
            (Real.exp (-φ z) : ℂ)).re := by
      intro j k
      have halg : (fun z : ℂᵈ ↦ ‖wirtingerZBar j (α k) z - wirtingerZBar k (α j) z‖ ^ 2 *
            Real.exp (-φ z)) =
          fun z : ℂᵈ ↦ (‖wirtingerZBar j (α k) z‖ ^ 2 * Real.exp (-φ z) +
            ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) -
            2 * (starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
              (Real.exp (-φ z) : ℂ)).re := by
        ext z
        rw [norm_sq_complex_eq_re, norm_sq_complex_eq_re, norm_sq_complex_eq_re]
        have h1 : (starRingEnd ℂ (wirtingerZBar j (α k) z - wirtingerZBar k (α j) z) *
              (wirtingerZBar j (α k) z - wirtingerZBar k (α j) z)).re =
            (starRingEnd ℂ (wirtingerZBar j (α k) z) * wirtingerZBar j (α k) z).re +
              (starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar k (α j) z).re -
              2 * (starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z).re := by
          have hre_symm : (starRingEnd ℂ (wirtingerZBar j (α k) z) * wirtingerZBar k (α j) z).re =
              (starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z).re := by
            simp [mul_comm]
          simp only [map_sub, sub_mul, mul_sub, Complex.sub_re]
          linarith
        rw [h1]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      have hint_sum : Integrable (fun z : ℂᵈ ↦
          ‖wirtingerZBar j (α k) z‖ ^ 2 * Real.exp (-φ z) +
            ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z)) volume :=
        (hint_diag k j).add (hint_diag j k)
      have hint_re : Integrable (fun z : ℂᵈ ↦
          2 * (starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
            (Real.exp (-φ z) : ℂ)).re) volume :=
        (Complex.reCLM.integrable_comp (hint_cross j k)).const_mul 2
      have hcomm_re : (∫ z : ℂᵈ, (starRingEnd ℂ (wirtingerZBar k (α j) z) *
            wirtingerZBar j (α k) z * (Real.exp (-φ z) : ℂ)).re) =
          (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
            (Real.exp (-φ z) : ℂ)).re :=
        Complex.reCLM.integral_comp_comm (hint_cross j k)
      rw [halg, MeasureTheory.integral_sub hint_sum hint_re,
        MeasureTheory.integral_add (hint_diag k j) (hint_diag j k),
        MeasureTheory.integral_const_mul, hcomm_re]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : (∑ j : Fin d, ∑ k : Fin d,
        ∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z‖ ^ 2 * Real.exp (-φ z)) =
        ∑ j : Fin d, ∑ k : Fin d, ∫ z : ℂᵈ, ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z) :=
      Finset.sum_comm
    rw [hswap]
    ring
  have hRHS2 : (∫ z : ℂᵈ, (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
          Real.exp (-φ z)) =
      ∑ j : Fin d, ∑ k : Fin d,
        (∫ z : ℂᵈ, starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
          (Real.exp (-φ z) : ℂ)).re := by
    have hpt : (fun z : ℂᵈ ↦ (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
            Real.exp (-φ z)) =
        fun z : ℂᵈ ↦ ∑ j : Fin d, ∑ k : Fin d,
          (starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
            (Real.exp (-φ z) : ℂ)).re := by
      ext z
      simp only [Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hint_hess_re : ∀ j k : Fin d, Integrable (fun z : ℂᵈ ↦
        (starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
          (Real.exp (-φ z) : ℂ)).re) volume := fun j k ↦
      Complex.reCLM.integrable_comp (hint_hess j k)
    rw [hpt, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_hess_re j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_hess_re j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Complex.reCLM.integral_comp_comm (hint_hess j k)
  rw [hLHS1, hLHS2, hRHS2]
  have hsum_pair : (∑ j : Fin d, ∑ k : Fin d,
      (∫ z : ℂᵈ, starRingEnd ℂ (dbarAdj φ j (α j) z) * dbarAdj φ k (α k) z *
        (Real.exp (-φ z) : ℂ)).re) =
      (∑ j : Fin d, ∑ k : Fin d,
        (∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar k (α j) z) * wirtingerZBar j (α k) z *
          (Real.exp (-φ z) : ℂ)).re) +
      (∑ j : Fin d, ∑ k : Fin d,
        (∫ z : ℂᵈ, starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z *
          (Real.exp (-φ z) : ℂ)).re) := by
    simp_rw [hpair, Complex.add_re, Finset.sum_add_distrib]
  linarith

/-- **Bochner–Kodaira–Hörmander inequality on `C_c²(ℂᵈ, ℂ)^d`:**
if the Levi form of `φ` is bounded below by `c(z) · I` (`c : ℂᵈ → ℝ` continuous), then
`∫ c(z) ∑ |α_j(z)|² e^{-φ(z)} ≤ ‖∂̄*_φ α‖²_φ + (1/2) ‖∂̄ α‖²_φ`. -/
theorem bochner_kodaira_inequality {φ c : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : Continuous c)
    (hlevi : ∀ (z : ℂᵈ) (w : Fin d → ℂ),
      c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
        (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian φ z k j * w k).re)
    {α : Fin d → ℂᵈ → ℂ} (hα : ∀ j : Fin d, ContDiff ℝ 2 (α j))
    (hα_cs : ∀ j : Fin d, HasCompactSupport (α j)) :
    (∫ z : ℂᵈ, c z * (∑ j : Fin d, ‖α j z‖ ^ 2) * Real.exp (-φ z)) ≤
      (∫ z : ℂᵈ, ‖∑ j : Fin d, dbarAdj φ j (α j) z‖ ^ 2 * Real.exp (-φ z)) +
        (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          ∫ z : ℂᵈ, ‖wirtingerZBar j (α k) z - wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z) := by
  rw [bochner_kodaira_identity hφ hα hα_cs]
  have hnn : 0 ≤ ∑ j : Fin d, ∑ k : Fin d,
      ∫ z : ℂᵈ, ‖wirtingerZBar k (α j) z‖ ^ 2 * Real.exp (-φ z) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      MeasureTheory.integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  let K : Set ℂᵈ := ⋃ j : Fin d, tsupport (α j)
  have hK_comp : IsCompact K := isCompact_iUnion fun j ↦ (hα_cs j).isCompact
  have hzero_off_K : ∀ z ∉ K, ∀ j : Fin d, α j z = 0 := by
    intro z hz j
    have hnot : z ∉ tsupport (α j) := fun hmem ↦ hz (Set.mem_iUnion.mpr ⟨j, hmem⟩)
    exact image_eq_zero_of_notMem_tsupport hnot
  have hint_l : Integrable
      (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖α j z‖ ^ 2) * Real.exp (-φ z)) volume := by
    have hcont : Continuous (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖α j z‖ ^ 2) * Real.exp (-φ z)) :=
      (hc.mul (continuous_finsetSum _ fun j _ ↦ (hα j).continuous.norm.pow 2)).mul
        (Real.continuous_exp.comp hφ.continuous.neg)
    have hcs : HasCompactSupport
        (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖α j z‖ ^ 2) * Real.exp (-φ z)) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz ↦ by
        by_contra hnot
        have h0 : ∑ j : Fin d, ‖α j z‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hzero_off_K z hnot j]
        exact hz (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_r : Integrable (fun z : ℂᵈ ↦ (∑ j : Fin d, ∑ k : Fin d,
      starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
        Real.exp (-φ z)) volume := by
    have hH_cont : ∀ j k : Fin d,
        Continuous (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) := fun j k ↦ by
      have heq : (fun z : ℂᵈ ↦ MetaMathlibExt.complexHessian φ z k j) =
          wirtingerZBar j (wirtingerZ k (fun w ↦ (φ w : ℂ))) :=
        funext fun z ↦ (wirtingerZBar_wirtingerZ_eq_complexHessian hφ.contDiffAt k j).symm
      rw [heq]
      have hφC : ContDiff ℝ 2 (fun w ↦ (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
      exact (contDiff_wirtingerZBar (n := 0) (contDiff_wirtingerZ (n := 1) hφC k) j).continuous
    have hcont : Continuous (fun z : ℂᵈ ↦ (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
          Real.exp (-φ z)) :=
      (Complex.continuous_re.comp (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun k _ ↦
          ((Complex.continuous_conj.comp (hα j).continuous).mul (hH_cont j k)).mul
            (hα k).continuous)).mul (Real.continuous_exp.comp hφ.continuous.neg)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
          Real.exp (-φ z)) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz ↦ by
        by_contra hnot
        have h0 : ∑ j : Fin d, ∑ k : Fin d,
            starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
            simp [hzero_off_K z hnot j]
        exact hz (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hmono : (∫ z : ℂᵈ, c z * (∑ j : Fin d, ‖α j z‖ ^ 2) * Real.exp (-φ z)) ≤
      ∫ z : ℂᵈ, (∑ j : Fin d, ∑ k : Fin d,
        starRingEnd ℂ (α j z) * MetaMathlibExt.complexHessian φ z k j * α k z).re *
          Real.exp (-φ z) :=
    MeasureTheory.integral_mono hint_l hint_r fun z ↦
      mul_le_mul_of_nonneg_right (hlevi z (fun j ↦ α j z)) (Real.exp_pos _).le
  linarith

end MathlibExt.Analysis.Complex.HormanderBochner
