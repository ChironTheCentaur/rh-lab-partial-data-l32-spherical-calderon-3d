/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

/-!
# Curved-Manifold DKSU (2009) 3D Anisotropic Calderón & Exact 2D Pestov Identity (AH34)

Formalizes the curved-manifold Dos Santos Ferreira–Kenig–Salo–Uhlmann (*Invent. Math.* 2009)
3D anisotropic Calderón theorem on conformally transversally anisotropic (CTA) product manifolds
`g = dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²)` (isothermal coordinates covering every 2D transversal
Riemannian surface `(M₀, g₀)`), together with the exact 2D Pestov identity and attenuated geodesic
X-ray injectivity under non-positive Gaussian curvature `K = -e^{-2μ} Δμ ≤ 0`:

1. **Section 1 (3D CTA curved metric, exact Liouville conjugation & conformal uniqueness):**
   `ctaAnisoMat`, `ctaLaplacian`, `ctaPotential`, `divAnisoOpND_cta_unit_eq` (2D conformal
   invariance miracle: zero `∇μ` drift terms), `cta_liouville_eq`, and
   `cta_conformal_uniqueness_3D`.
2. **Section 2 (Exact zero-commutator curved Carleman estimate & weak `L²` CGO solvability):**
   `ctaCarlemanOp`, `ctaCarlemanOp_conj_eq`, exact Pythagoras identity `cta_carleman_pythagoras_3D`
   with ZERO curvature restriction, `cta_carleman_L2_est_3D` (`L / (4 |τ|)`), potential estimate
   `cta_carleman_potential_L2_est_3D` (`L / (2 |τ|)`), abstract Hilbert Hahn–Banach + Riesz
   solvability `hilbert_carleman_weak_sol_exists`, and unconditional curved weak `L²` CGO existence
   `cta_carleman_weak_cgo_exists_3D`.
3. **Section 3 (Curved Jacobi/Riccati Gaussian beam quasimodes & attenuated X-ray limit):**
   complex Jacobi Wronskian conservation `jacobi_wronskian_eq_one`, global non-vanishing
   `jacobi_ne_zero`, Riccati imaginary-part positivity `riccati_im_eq_inv_norm_sq` and ODE
   `riccati_ode_of_jacobi`, constructive transport amplitude `gbAmp` with exact norm-squared law
   `gbAmp_norm_sq_eq`, exact Gaussian cross-section cancellation
   `gaussian_beam_cross_section_cancel`, curved Fermi-coordinate `O(τ^{1/2})` `L²` residual bound
   `fermi_gaussian_beam_L2_residual`, and `τ → ∞` attenuated geodesic X-ray limit
   `dksu_cgo_pair_to_attenuated_xray_limit`.
4. **Section 4 (Exact 2D Pestov identity on `(M₀, e^{2μ} I₂)` & attenuated X-ray injectivity):**
   exact Schwarz symmetry `dirDeriv_comm`, isothermal frame vector fields `vfV`, `vfX`, `vfXperp`,
   exact commutator identities `[V, X] = X_⊥`, `[V, X_⊥] = -X`, `[X, X_⊥] = K V` where
   `K = -e^{-2μ} (∂₀² μ + ∂₁² μ)`, exact Liouville skew-adjointness, the exact 2D Pestov identity
   `pestov_identity_2D`, unattenuated X-ray injectivity `geodesic_xray_injective_nonpos_curv_2D`,
   and small-attenuation X-ray injectivity `attenuated_xray_injective_small_param_2D`.
5. **Section 5 (Paley–Wiener entire analyticity in `λ` & curved DKSU capstone):**
   `partialFourierX0_analytic` (power-series entire analyticity in `λ ∈ ℝ`),
   `partialFourierX0_eq_zero_of_small_interval` (small-interval vanishing ⇒ `f = 0` via
   `Continuous.fourierInv_fourier_eq`), `dksu_curved_anisotropic_calderon_3D_uniqueness`, and
   `dksu_curved_anisotropic_calderon_3D_capstone`.

> **Honest mathematical scope:** This theorem proves global uniqueness of the conformal factor `c`
> on curved 3D CTA manifolds `g_c = c² (dx₀² + e^{2μ(x₁, x₂)}(dx₁² + dx₂²))` with `K ≤ 0` (the
> curved-manifold DKSU 2009 setting). General smooth (non-analytic) 3D anisotropic Calderón
> without CTA/product structure remains an open problem.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

private lemma contDiff_dirDeriv_of_succ {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {n : ℕ} {f : Rd d → ℂ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ (n : ℕ) (dirDeriv b j f) := by
  have hf1 : ContDiff ℝ (n : ℕ) (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp hf1

private lemma continuous_dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {n : WithTop ℕ∞} {f : Rd d → ℂ} (hf : ContDiff ℝ n f)
    (hn : (1 : WithTop ℕ∞) ≤ n := by norm_num) :
    Continuous (dirDeriv b j f) :=
  (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
    ((hf.of_le hn).continuous_fderiv one_ne_zero)

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact hfd.comp_hasDerivAt 0 hl

/-! ## Section 1: 3D CTA curved metric, exact Liouville conjugation & conformal uniqueness -/

section CTACurvedMetricAndLiouville

/-- Construct a point `x = (a, b, c) ∈ ℝ³`. -/
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]

/-- Construct a point `y = (a, b) ∈ ℝ²`. -/
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]

/-- Transversal coordinates `(x₁, x₂)` of `x ∈ ℝ³` (orthogonal to the Carleman axis `x₀`). -/
def yz2 (x : R3) : R2 := mk2 (x 1) (x 2)

@[simp] lemma mk3_apply_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_apply_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_apply_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl
@[simp] lemma mk2_apply_0 (a b : ℝ) : mk2 a b 0 = a := rfl
@[simp] lemma mk2_apply_1 (a b : ℝ) : mk2 a b 1 = b := rfl
@[simp] lemma yz2_apply_0 (x : R3) : yz2 x 0 = x 1 := rfl
@[simp] lemma yz2_apply_1 (x : R3) : yz2 x 1 = x 2 := rfl

lemma contDiff_yz2 : ContDiff ℝ (⊤ : WithTop ℕ∞) yz2 := by
  have h : yz2 = fun x : R3 => x 1 • e2 0 + x 2 • e2 1 := by
    funext x; ext j; fin_cases j <;> simp [yz2, mk2, e2_apply_00, e2_apply_01,
      e2_apply_10, e2_apply_11]
  rw [h]
  exact ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const)

lemma contDiff_mk3 {n : WithTop ℕ∞} {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun t => mk3 (f t) (g t) (h t)) := by
  have heq : (fun t => mk3 (f t) (g t) (h t)) =
      fun t => f t • b3 0 + g t • b3 1 + h t • b3 2 := by
    funext t; ext j
    fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

lemma contDiff_mk2 {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t => mk2 (f t) (g t)) := by
  have heq : (fun t => mk2 (f t) (g t)) = fun t => f t • e2 0 + g t • e2 1 := by
    funext t; ext j; fin_cases j <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
  rw [heq]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- Exact real 3D anisotropic conductivity tensor `√|g_c| g_c⁻¹ = c · diag(e^{2μ(x₁, x₂)}, 1, 1)`
associated to the curved CTA metric `g_c = c(x)² (dx₀² + e^{2μ(x₁, x₂)} (dx₁² + dx₂²))`. -/
noncomputable def ctaAnisoMatR (μ : R2 → ℝ) (c : R3 → ℝ) : AnisoMatR 3 :=
  fun x => Matrix.of fun i j =>
    c x * match i, j with
      | 0, 0 => Real.exp (2 * μ (yz2 x))
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0

/-- Complexified 3D CTA anisotropic conductivity tensor `c · diag(e^{2μ(x₁, x₂)}, 1, 1)`. -/
noncomputable def ctaAnisoMat (μ : R2 → ℝ) (c : R3 → ℝ) : AnisoMat 3 :=
  anisoRealToC (ctaAnisoMatR μ c)

/-- Curved 3D CTA Laplace–Beltrami operator `Δ_g v = ∂₀² v + e^{-2μ(x₁, x₂)} (∂₁² v + ∂₂² v)`
for `g = dx₀² + e^{2μ(x₁, x₂)} (dx₁² + dx₂²)`. -/
noncomputable def ctaLaplacian (μ : R2 → ℝ) (v : R3 → ℂ) (x : R3) : ℂ :=
  dirDeriv b3 0 (dirDeriv b3 0 v) x +
    ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
      (dirDeriv b3 1 (dirDeriv b3 1 v) x + dirDeriv b3 2 (dirDeriv b3 2 v) x)

/-- Curved 3D CTA Liouville potential `q_c = Δ_g(√c) / √c`. -/
noncomputable def ctaPotential (μ : R2 → ℝ) (c : R3 → ℝ) (x : R3) : ℂ :=
  ctaLaplacian μ (realCondSqrt c) x / realCondSqrt c x

lemma contDiff_ctaAnisoMatR {n : WithTop ℕ∞} {μ : R2 → ℝ} {c : R3 → ℝ}
    (hμ : ContDiff ℝ n μ) (hc : ContDiff ℝ n c) (i j : Fin 3) :
    ContDiff ℝ n (fun x => ctaAnisoMatR μ c x i j) := by
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ n (fun x => c x * Real.exp (2 * μ (yz2 x)))
    exact hc.mul ((contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp)
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 1)
    simp only [mul_one]; exact hc
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 0)
    simp only [mul_zero]; exact contDiff_const
  · change ContDiff ℝ n (fun x => c x * 1)
    simp only [mul_one]; exact hc

lemma contDiff_ctaAnisoMat {n : WithTop ℕ∞} {μ : R2 → ℝ} {c : R3 → ℝ}
    (hμ : ContDiff ℝ n μ) (hc : ContDiff ℝ n c) (i j : Fin 3) :
    ContDiff ℝ n (fun x => ctaAnisoMat μ c x i j) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_ctaAnisoMatR hμ hc i j)

private lemma dirDeriv_yz2_comp_zero {f : R2 → ℂ} (x : R3) :
    dirDeriv b3 0 (fun y => f (yz2 y)) x = 0 := by
  have hev : (fun t : ℝ => f (yz2 (x + t • b3 0))) = fun _ => f (yz2 x) := by
    funext t; congr 1; ext j
    fin_cases j <;> simp [yz2, mk2, b3, EuclideanSpace.basisFun_apply]
  have h1 : HasDerivAt (fun t : ℝ => f (yz2 (x + t • b3 0))) 0 0 := by
    rw [hev]; exact hasDerivAt_const 0 _
  by_cases hd : DifferentiableAt ℝ (fun y => f (yz2 y)) x
  · exact (hasDerivAt_comp_line (v := b3 0) hd).unique h1
  · unfold dirDeriv; rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- **2D Conformal Invariance Miracle:**
for `A₀(x) = diag(e^{2μ(x₁, x₂)}, 1, 1)` (`c ≡ 1`), `div(A₀ ∇v) = e^{2μ(x₁, x₂)} Δ_g v` with
**zero** first-order `∇μ` drift terms. -/
theorem divAnisoOpND_cta_unit_eq {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (ctaAnisoMat μ (fun _ => 1)) v x =
      ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x := by
  unfold divAnisoOpND
  rw [Fin.sum_univ_three]
  have h0 : (fun y : R3 => ∑ j : Fin 3, ctaAnisoMat μ (fun _ => 1) y 0 j * dirDeriv b3 j v y) =
      fun y => ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ) * dirDeriv b3 0 v y := by
    funext y; rw [Fin.sum_univ_three]
    simp [ctaAnisoMat, anisoRealToC, ctaAnisoMatR]
  have h1 : (fun y : R3 => ∑ j : Fin 3, ctaAnisoMat μ (fun _ => 1) y 1 j * dirDeriv b3 j v y) =
      fun y => dirDeriv b3 1 v y := by
    funext y; rw [Fin.sum_univ_three]
    simp [ctaAnisoMat, anisoRealToC, ctaAnisoMatR]
  have h2 : (fun y : R3 => ∑ j : Fin 3, ctaAnisoMat μ (fun _ => 1) y 2 j * dirDeriv b3 j v y) =
      fun y => dirDeriv b3 2 v y := by
    funext y; rw [Fin.sum_univ_three]
    simp [ctaAnisoMat, anisoRealToC, ctaAnisoMatR]
  rw [h0, h1, h2]
  have hexp_d : DifferentiableAt ℝ (fun y : R3 => ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp)).differentiable
      one_ne_zero x
  have hdv0_d : DifferentiableAt ℝ (dirDeriv b3 0 v) x :=
    (contDiff_dirDeriv b3 0 hv).differentiable one_ne_zero x
  rw [dirDeriv_mul b3 0 hexp_d hdv0_d]
  have hzero : dirDeriv b3 0 (fun y : R3 => ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ)) x = 0 :=
    dirDeriv_yz2_comp_zero (f := fun z => ((Real.exp (2 * μ z) : ℝ) : ℂ)) x
  rw [hzero, zero_mul, zero_add]
  unfold ctaLaplacian
  have hmul_exp : ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have : 2 * μ (yz2 x) + -2 * μ (yz2 x) = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one]
  linear_combination -(dirDeriv b3 1 (dirDeriv b3 1 v) x +
    dirDeriv b3 2 (dirDeriv b3 2 v) x) * hmul_exp

/-- **Exact Curved 3D CTA Liouville Conjugation (`A_c = c · diag(e^{2μ}, 1, 1)`):**
for `u = v / √c`, `div(c A₀ ∇(v / √c)) = √c · e^{2μ(x₁, x₂)} · (Δ_g v - q_c v)`. -/
theorem cta_liouville_eq {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (ctaAnisoMat μ c) (fun y => v y / realCondSqrt c y) x =
      realCondSqrt c x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ v x - ctaPotential μ c x * v x) := by
  let A₀ := ctaAnisoMat μ (fun _ => 1)
  let s := realCondSqrt c
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hc hcpos
  have hsne : ∀ y, s y ≠ 0 := realCondSqrt_ne_zero hcpos
  have hA₀_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y => A₀ y i j) :=
    contDiff_ctaAnisoMat hμ contDiff_const
  have hA₀_sym : ∀ y i j, A₀ y i j = A₀ y j i := fun y i j => by
    fin_cases i <;> fin_cases j <;> simp [A₀, ctaAnisoMat, anisoRealToC, ctaAnisoMatR]
  have hsc : ∀ y, s y * s y = (c y : ℂ) := fun y => by
    rw [← sq]; exact realCondSqrt_sq hcpos y
  have hstep : ∀ i : Fin 3,
      (fun y => ∑ j : Fin 3, ctaAnisoMat μ c y i j *
          dirDeriv b3 j (fun z => v z / s z) y) =
      fun y => s y * (∑ j : Fin 3, A₀ y i j * dirDeriv b3 j v y) -
        v y * (∑ j : Fin 3, A₀ y i j * dirDeriv b3 j s y) := fun i => by
    funext y
    have hq : ∀ j : Fin 3, dirDeriv b3 j (fun z => v z / s z) y =
        (dirDeriv b3 j v y * s y - v y * dirDeriv b3 j s y) / s y ^ 2 := fun j => by
      have hdiv_f : DifferentiableAt ℝ (fun z => v z / s z) y := by
        have heq : (fun z => v z / s z) = fun z => v z * (s z)⁻¹ :=
          funext fun _ => div_eq_mul_inv _ _
        rw [heq]
        exact (hv.differentiable (by norm_num) y).mul
          ((hs.differentiable (by norm_num) y).inv (hsne y))
      have hprod : (fun z => s z * (v z / s z)) = v :=
        funext fun z => mul_div_cancel₀ (v z) (hsne z)
      have hmul := dirDeriv_mul b3 j (f := s) (g := fun z => v z / s z)
        (hs.differentiable (by norm_num) y) hdiv_f
      rw [hprod] at hmul
      have hsn := hsne y
      have hmul' : dirDeriv b3 j v y * s y =
          dirDeriv b3 j s y * v y + s y ^ 2 * dirDeriv b3 j (fun z => v z / s z) y := by
        rw [hmul]; field_simp [hsn]
      field_simp [hsn]; linear_combination -hmul'
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmat : ctaAnisoMat μ c y i j = (c y : ℂ) * A₀ y i j := by
      fin_cases i <;> fin_cases j <;> simp [ctaAnisoMat, A₀, anisoRealToC, ctaAnisoMatR]
    rw [hmat, ← hsc y, hq j]
    have hsn := hsne y; field_simp [hsn]
  have hdiv_eq : divAnisoOpND b3 (ctaAnisoMat μ c) (fun y => v y / s y) x =
      s x * divAnisoOpND b3 A₀ v x - v x * divAnisoOpND b3 A₀ s x := by
    unfold divAnisoOpND
    simp_rw [hstep]
    have hdiff : ∑ i : Fin 3, dirDeriv b3 i
        (fun y => s y * (∑ j : Fin 3, A₀ y i j * dirDeriv b3 j v y) -
          v y * (∑ j : Fin 3, A₀ y i j * dirDeriv b3 j s y)) x =
        ∑ i : Fin 3,
          (dirDeriv b3 i s x * (∑ j : Fin 3, A₀ x i j * dirDeriv b3 j v x) +
            s x * dirDeriv b3 i (fun y => ∑ j : Fin 3, A₀ y i j * dirDeriv b3 j v y) x -
            (dirDeriv b3 i v x * (∑ j : Fin 3, A₀ x i j * dirDeriv b3 j s x) +
              v x * dirDeriv b3 i (fun y => ∑ j : Fin 3, A₀ y i j * dirDeriv b3 j s y) x)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let fv : R3 → ℂ := fun y => ∑ j : Fin 3, A₀ y i j * dirDeriv b3 j v y
      let fs : R3 → ℂ := fun y => ∑ j : Fin 3, A₀ y i j * dirDeriv b3 j s y
      have hfv : DifferentiableAt ℝ fv x :=
        (ContDiff.sum fun j _ => ((hA₀_c2 i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j hv)).differentiable one_ne_zero x
      have hfs : DifferentiableAt ℝ fs x :=
        (ContDiff.sum fun j _ => ((hA₀_c2 i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j hs)).differentiable one_ne_zero x
      have hsx : DifferentiableAt ℝ s x := hs.differentiable (by norm_num) x
      have hvx : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
      have hsfv : DifferentiableAt ℝ (fun y => s y * fv y) x := hsx.mul hfv
      have hvfs : DifferentiableAt ℝ (fun y => v y * fs y) x := hvx.mul hfs
      change dirDeriv b3 i (fun y => s y * fv y - v y * fs y) x = _
      rw [dirDeriv_sub b3 i hsfv hvfs,
        dirDeriv_mul b3 i hsx hfv, dirDeriv_mul b3 i hvx hfs]
    rw [hdiff]
    have hcross : ∑ i : Fin 3, dirDeriv b3 i s x * (∑ j : Fin 3, A₀ x i j * dirDeriv b3 j v x) =
        ∑ i : Fin 3, dirDeriv b3 i v x * (∑ j : Fin 3, A₀ x i j * dirDeriv b3 j s x) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA₀_sym x j i]; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross]; ring
  change divAnisoOpND b3 (ctaAnisoMat μ c) (fun y => v y / s y) x = _
  rw [hdiv_eq, divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hv x,
    divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hs x]
  unfold ctaPotential
  have hsn := hsne x
  change s x * (((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x) -
      v x * (((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ s x) =
    s x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaLaplacian μ v x - ctaLaplacian μ s x / s x * v x)
  field_simp [hsn]

/-- **Curved 3D CTA Conformal-Factor Uniqueness from Equal Liouville Potential:**
if `c₁, c₂ > 0` are `C²`, agree on `∂Q_L`, and have equal curved Liouville potentials
`ctaPotential μ c₁ = ctaPotential μ c₂` on `Q_L`, then `c₁ = c₂` identically on `Q_L`. -/
theorem cta_conformal_uniqueness_3D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y))
    (hq_eq : ∀ x ∈ boxSetND b3 L, ctaPotential μ c₁ x = ctaPotential μ c₂ x) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  -- Use r = √c₁ / √c₂ - 1 vanishing on ∂Q_L, solving div(c₂ A₀ ∇r) = 0, + box coercivity.
  let s₁ := realCondSqrt c₁
  let s₂ := realCondSqrt c₂
  have hs₁ : ContDiff ℝ 2 s₁ := contDiff_realCondSqrt hc₁ hc₁pos
  have hs₂ : ContDiff ℝ 2 s₂ := contDiff_realCondSqrt hc₂ hc₂pos
  let r : R3 → ℝ := fun x => Real.sqrt (c₁ x) / Real.sqrt (c₂ x) - 1
  have hr_c2 : ContDiff ℝ 2 r :=
    ((hc₁.sqrt fun x => (hc₁pos x).ne').div (hc₂.sqrt fun x => (hc₂pos x).ne')
      fun x => (Real.sqrt_pos.mpr (hc₂pos x)).ne').sub contDiff_const
  have hrc : ContDiff ℝ 2 (fun x => (r x : ℂ)) := Complex.ofRealCLM.contDiff.comp hr_c2
  have hr_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      r (boxPoint b3 j (L / 2) y) = 0 ∧ r (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy
    exact ⟨by dsimp [r]; rw [hp, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self],
      by dsimp [r]; rw [hn, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self]⟩
  have hpde_r : ∀ x ∈ boxSetND b3 L,
      divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => (r y : ℂ)) x = 0 := fun x hx => by
    have heq : (fun y : R3 => (r y : ℂ)) = fun y => s₁ y / s₂ y - 1 := by
      funext y; simp [r, s₁, s₂, realCondSqrt]
    rw [heq]
    have hdrop1 : divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => s₁ y / s₂ y - 1) x =
        divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => s₁ y / s₂ y) x := by
      unfold divAnisoOpND
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfn : (fun y : R3 => ∑ j : Fin 3, ctaAnisoMat μ c₂ y i j *
            dirDeriv b3 j (fun z => s₁ z / s₂ z - 1) y) =
          fun y => ∑ j : Fin 3, ctaAnisoMat μ c₂ y i j *
            dirDeriv b3 j (fun z => s₁ z / s₂ z) y := by
        funext y; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hdd : DifferentiableAt ℝ (fun z => s₁ z / s₂ z) y := by
          have h1 : (fun z => s₁ z / s₂ z) = fun z => s₁ z * (s₂ z)⁻¹ :=
            funext fun _ => div_eq_mul_inv _ _
          rw [h1]
          exact (hs₁.differentiable (by norm_num) y).mul
            ((hs₂.differentiable (by norm_num) y).inv (realCondSqrt_ne_zero hc₂pos y))
        rw [dirDeriv_sub b3 j hdd (differentiableAt_const _)]
        have hc0 : dirDeriv b3 j (fun _ : R3 => (1 : ℂ)) y = 0 := by
          unfold dirDeriv; simp
        rw [hc0, sub_zero]
      rw [hfn]
    rw [hdrop1, cta_liouville_eq hμ hc₂ hc₂pos hs₁ x, ← hq_eq x hx]
    unfold ctaPotential
    have hsn1 : s₁ x ≠ 0 := realCondSqrt_ne_zero hc₁pos x
    change s₂ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaLaplacian μ s₁ x - ctaLaplacian μ s₁ x / s₁ x * s₁ x) = 0
    rw [div_mul_cancel₀ _ hsn1, sub_self, mul_zero]
  have hgreen := box_aniso_greens_first_identity_ND b3 hL (contDiff_ctaAnisoMat hμ hc₂) hrc hrc
  have hfl0 : boxAnisoOutwardFluxND b3 L (ctaAnisoMat μ c₂) (fun y => (r y : ℂ))
      (fun y => (r y : ℂ)) = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) (g := fun _ => (0 : ℂ)) fun y hy => by
      obtain ⟨hp, hn⟩ := hr_bdry j y hy; simp [hp, hn]]
    simp
  rw [hfl0] at hgreen
  have hen0 : ∫ x in boxSetND b3 L,
      ∑ i : Fin 3, ∑ j : Fin 3,
        ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
          dirDeriv b3 j (fun y => (r y : ℂ)) x = 0 := by
    rw [← hgreen]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
      rw [hpde_r x hx, mul_zero, zero_add]
  have hdir_r : ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j (fun y => (r y : ℂ)) x = ((fderiv ℝ r x (b3 j) : ℝ) : ℂ) := fun j x => by
    unfold dirDeriv
    have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
      (hr_c2.differentiable (by norm_num) x).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ r) x (b3 j) = _; rw [hfd.fderiv]; rfl
  have hreal_en0 : ∫ x in boxSetND b3 L,
      (c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2) = 0 := by
    have hpt : ∀ x : R3, (∑ i : Fin 3, ∑ j : Fin 3,
        ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
          dirDeriv b3 j (fun y => (r y : ℂ)) x) =
        (((c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2 : ℝ)) : ℂ) :=
      fun x => by
        simp only [Fin.sum_univ_three, ctaAnisoMat, anisoRealToC, ctaAnisoMatR, hdir_r,
          Matrix.of_apply, mul_zero, mul_one]
        push_cast; ring
    have hcont : Continuous (fun x : R3 =>
        c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2) := by
      have hd : ∀ j : Fin 3, Continuous (fun x : R3 => fderiv ℝ r x (b3 j)) := fun j =>
        (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hr_c2.continuous_fderiv (by norm_num))
      have he : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
        Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
      exact (((hc₂.continuous.mul he).mul ((hd 0).pow 2)).add
        (hc₂.continuous.mul ((hd 1).pow 2))).add (hc₂.continuous.mul ((hd 2).pow 2))
    have hint : IntegrableOn (fun x : R3 =>
        c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2)
        (boxSetND b3 L) volume := by
      have hcb : IsCompact (Metric.closedBall (0 : R3) (2 * L)) :=
        isCompact_closedBall _ _
      refine (hcont.continuousOn.integrableOn_compact hcb).mono_set fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    have hre := congrArg Complex.re hen0
    simp_rw [hpt] at hre
    have hc_eq : (∫ x in boxSetND b3 L,
        ((c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2 : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ x in boxSetND b3 L,
          (c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
            c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2)) :=
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint
    rw [hc_eq, Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  -- Uniform lower bound on c₂(x) * exp(2μ) and c₂(x) on compact closedBall 0 (2*L)
  have hlow_ex : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ boxSetND b3 L,
      m₀ * (fderiv ℝ r x (b3 0)) ^ 2 ≤
        c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2 := by
    let w : R3 → ℝ := fun x => c₂ x * Real.exp (2 * μ (yz2 x))
    have hw_c : Continuous w :=
      hc₂.continuous.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
    have hne : (Metric.closedBall (0 : R3) (2 * L)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨x_m, _, hxm⟩ :=
      (isCompact_closedBall (0 : R3) (2 * L)).exists_isMinOn hne hw_c.continuousOn
    refine ⟨w x_m, mul_pos (hc₂pos x_m) (Real.exp_pos _), fun x hx => ?_⟩
    have hx_cl : x ∈ Metric.closedBall (0 : R3) (2 * L) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    have hle : w x_m ≤ w x := hxm hx_cl
    have h1 : 0 ≤ c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 := mul_nonneg (hc₂pos x).le (sq_nonneg _)
    have h2 : 0 ≤ c₂ x * (fderiv ℝ r x (b3 2)) ^ 2 := mul_nonneg (hc₂pos x).le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (fderiv ℝ r x (b3 0)))]
  obtain ⟨m₀, hm₀, hlow⟩ := hlow_ex
  have hgrad0 : ∫ x in boxSetND b3 L, (fderiv ℝ r x (b3 0)) ^ 2 = 0 := by
    have hd0_c : Continuous (fun x : R3 => (fderiv ℝ r x (b3 0)) ^ 2) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp
        (hr_c2.continuous_fderiv (by norm_num))).pow 2
    have htot_c : Continuous (fun x : R3 =>
        c₂ x * Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        c₂ x * (fderiv ℝ r x (b3 1)) ^ 2 + c₂ x * (fderiv ℝ r x (b3 2)) ^ 2) := by
      have hd : ∀ j : Fin 3, Continuous (fun x : R3 => fderiv ℝ r x (b3 j)) := fun j =>
        (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hr_c2.continuous_fderiv (by norm_num))
      have he : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
        Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
      exact (((hc₂.continuous.mul he).mul ((hd 0).pow 2)).add
        (hc₂.continuous.mul ((hd 1).pow 2))).add (hc₂.continuous.mul ((hd 2).pow 2))
    have hint_box : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) volume :=
      fun hf => (hf.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : R3) (2 * L))).mono_set fun x hx => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
              have hk := hx k
              have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
              rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
            have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
            have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
            have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
            nlinarith only [h0, h1, h2, hL]
          exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    have hle := setIntegral_mono_on ((hint_box hd0_c).const_mul m₀) (hint_box htot_c)
      (measurableSet_boxSetND b3 L) hlow
    rw [integral_const_mul, hreal_en0] at hle
    have hnn : 0 ≤ ∫ x in boxSetND b3 L, (fderiv ℝ r x (b3 0)) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
    nlinarith
  -- Direct 1D FTC along b3 0: r(x) = 0 on Q_L from ∂₀ r = 0 on Q_L and r(-L/2, x₁, x₂) = 0!
  have hd0_zero : ∀ x ∈ boxSetND b3 L, fderiv ℝ r x (b3 0) = 0 := by
    have hd0_c : Continuous (fun x : R3 => (fderiv ℝ r x (b3 0)) ^ 2) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp
        (hr_c2.continuous_fderiv (by norm_num))).pow 2
    -- Use iterated integral along axis 0 + strict positivity on open box interior
    have hbox_int : ∀ x : R3, (∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)) →
        (fderiv ℝ r x (b3 0)) ^ 2 = 0 := fun x hx => by
      by_contra hne
      have hpos : 0 < (fderiv ℝ r x (b3 0)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hopen : IsOpen {z : R3 | ∀ j : Fin 3, z j ∈ Set.Ioo (-L / 2) (L / 2)} := by
        have heq : {z : R3 | ∀ j : Fin 3, z j ∈ Set.Ioo (-L / 2) (L / 2)} =
            ⋂ j : Fin 3, (fun z : R3 => z j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by ext z; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_Ioo.preimage (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous
      obtain ⟨r₁, hr₁, hs₁_sub⟩ := Metric.isOpen_iff.mp hopen x hx
      obtain ⟨r₂, hr₂, hs₂_near⟩ :=
        Metric.continuousAt_iff.mp hd0_c.continuousAt ((fderiv ℝ r x (b3 0)) ^ 2 / 2) (by linarith)
      set ρ := min r₁ r₂
      have hρ : 0 < ρ := lt_min hr₁ hr₂
      have hsub : Metric.ball x ρ ⊆ boxSetND b3 L := fun z hz j => by
        have hi : ⟪b3 j, z⟫ = z j := by simp [b3, EuclideanSpace.inner_single_left]
        rw [hi]
        exact Set.Ioo_subset_Ioc_self (hs₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz) j)
      have hlb : ∀ z ∈ Metric.ball x ρ, (fderiv ℝ r x (b3 0)) ^ 2 / 2 ≤
          (fderiv ℝ r z (b3 0)) ^ 2 := fun z hz => by
        have hd := hs₂_near (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz))
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      have hint_d0 : IntegrableOn (fun z : R3 => (fderiv ℝ r z (b3 0)) ^ 2)
          (boxSetND b3 L) volume :=
        (hd0_c.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : R3) (2 * L))).mono_set fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖z‖ ^ 2 ≤ (2 * L) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hc : ∀ k : Fin 3, |z k| ≤ L / 2 := fun k => by
                have hk := hz k
                have hi : ⟪b3 k, z⟫ = z k := by simp [b3, EuclideanSpace.inner_single_left]
                rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
              simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
              have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
              have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
              have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
              nlinarith only [h0, h1, h2, hL]
            exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsq
      have hm1 : ∫ z in Metric.ball x ρ, (fderiv ℝ r z (b3 0)) ^ 2 ≤
          ∫ z in boxSetND b3 L, (fderiv ℝ r z (b3 0)) ^ 2 :=
        setIntegral_mono_set hint_d0 (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hsub)
      have hm2 : ∫ _z in Metric.ball x ρ, ((fderiv ℝ r x (b3 0)) ^ 2 / 2) ≤
          ∫ z in Metric.ball x ρ, (fderiv ℝ r z (b3 0)) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hint_d0.mono_set hsub) Metric.isOpen_ball.measurableSet hlb
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hm2
      have hvp : 0 < (volume (Metric.ball x ρ)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
      have hpp : 0 < (volume (Metric.ball x ρ)).toReal * ((fderiv ℝ r x (b3 0)) ^ 2 / 2) :=
        mul_pos hvp (by linarith)
      linarith
    intro x hx
    have hcl : x ∈ closure {z : R3 | ∀ j : Fin 3, z j ∈ Set.Ioo (-L / 2) (L / 2)} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      set τ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
      have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
      have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - τ) • x, fun j => ?_, ?_⟩
      · have hj := hx j
        have hi : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
        rw [hi] at hj; simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Ioo]
        constructor <;> nlinarith [hj.1, hj.2]
      · rw [dist_eq_norm, show x - (1 - τ) • x = τ • x by module, norm_smul, Real.norm_eq_abs,
          abs_of_pos hτ]
        have h1 : τ * ‖x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
        have h2 : ε / (2 * (‖x‖ + 1)) * ‖x‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x‖ + 1))]
          nlinarith [norm_nonneg x]
        linarith
    have hsq0 : (fderiv ℝ r x (b3 0)) ^ 2 = 0 :=
      (isClosed_eq hd0_c (continuous_const (y := (0 : ℝ)))).closure_subset_iff.mpr
        (fun z hz => hbox_int z hz) hcl
    exact sq_eq_zero_iff.mp hsq0
  -- Integrate ∂₀ r = 0 from -L/2 to x 0 to conclude r(x) = 0, hence c₁(x) = c₂(x)!
  intro x hx
  have hcx : ∀ k : Fin 3, x k ∈ Set.Ioc (-L / 2) (L / 2) := fun k => by
    have hk := hx k
    have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
    rwa [hi] at hk
  let y : Fin 2 → ℝ := ![x 1, x 2]
  have hy_cube : y ∈ boxCube 2 L := fun j _ => by
    fin_cases j
    · simpa [y] using hcx 1
    · simpa [y] using hcx 2
  have hbp_eq : ∀ t : ℝ, boxPoint b3 0 t y = mk3 t (x 1) (x 2) := fun t => by
    ext j
    have hi : boxPoint b3 0 t y j = ⟪b3 j, boxPoint b3 0 t y⟫ := by
      simp [b3, EuclideanSpace.inner_single_left]
    rw [hi]
    fin_cases j
    · simpa [mk3] using boxPoint_inner_same b3 0 t y
    · simpa [mk3, y, Fin.succAbove] using boxPoint_inner_succAbove b3 0 t y 0
    · simpa [mk3, y, Fin.succAbove] using boxPoint_inner_succAbove b3 0 t y 1
  have hftc : r (boxPoint b3 0 (x 0) y) - r (boxPoint b3 0 (-L / 2) y) =
      ∫ t in (-L / 2)..(x 0), fderiv ℝ r (boxPoint b3 0 t y) (b3 0) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => r (boxPoint b3 0 s y)) (fun t _ => ?_) ?_).symm
    · have hline : HasDerivAt (fun s : ℝ => boxPoint b3 0 s y) (b3 0) t :=
        hasDerivAt_boxPoint b3 0 y t
      exact (hr_c2.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
    · have hcont : Continuous (fun t : ℝ => fderiv ℝ r (boxPoint b3 0 t y) (b3 0)) := by
        have hbp_c : Continuous (fun t : ℝ => boxPoint b3 0 t y) := by
          simp_rw [hbp_eq]
          exact (contDiff_mk3 (n := 0) contDiff_id contDiff_const contDiff_const).continuous
        exact ((ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp
          (hr_c2.continuous_fderiv (by norm_num))).comp hbp_c
      exact hcont.intervalIntegrable _ _
  have hint_zero : ∫ t in (-L / 2)..(x 0), fderiv ℝ r (boxPoint b3 0 t y) (b3 0) = 0 := by
    have hcongr : Set.EqOn (fun t : ℝ => fderiv ℝ r (boxPoint b3 0 t y) (b3 0)) (fun _ => 0)
        (Set.Ioc (-L / 2) (x 0)) := fun t ht => by
      apply hd0_zero
      intro k
      have hi : ⟪b3 k, boxPoint b3 0 t y⟫ = boxPoint b3 0 t y k := by
        simp [b3, EuclideanSpace.inner_single_left]
      rw [hi, hbp_eq]
      fin_cases k
      · exact ⟨ht.1, ht.2.trans (hcx 0).2⟩
      · exact hcx 1
      · exact hcx 2
    rw [intervalIntegral.integral_of_le (hcx 0).1.le,
      setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
  have hrx0 : r (boxPoint b3 0 (x 0) y) = 0 := by
    rw [hint_zero, (hr_bdry 0 y hy_cube).2, sub_zero] at hftc; exact hftc
  have hx_eq : boxPoint b3 0 (x 0) y = x := by
    rw [hbp_eq]; ext j; fin_cases j <;> simp [mk3]
  rw [hx_eq] at hrx0
  have hsqrt_eq : Real.sqrt (c₁ x) = Real.sqrt (c₂ x) := by
    dsimp [r] at hrx0
    have hdiv1 : Real.sqrt (c₁ x) / Real.sqrt (c₂ x) = 1 := sub_eq_zero.mp hrx0
    exact (div_eq_one_iff_eq (Real.sqrt_pos.mpr (hc₂pos x)).ne').mp hdiv1
  have hsq := congrArg (fun z : ℝ => z ^ 2) hsqrt_eq
  rwa [Real.sq_sqrt (hc₁pos x).le, Real.sq_sqrt (hc₂pos x).le] at hsq

end CTACurvedMetricAndLiouville

/-! ## Section 2: Exact zero-commutator curved Carleman estimate & weak `L²` CGO solvability -/

section CurvedCarlemanAndWeakCGO

/-- Conjugated curved CTA Carleman operator
`P_τ w = e^{-τ x₀} Δ_g (e^{τ x₀} w) = (Δ_g w + τ² w) + 2 τ ∂₀ w`. -/
noncomputable def ctaCarlemanOp (μ : R2 → ℝ) (τ : ℝ) (w : R3 → ℂ) (x : R3) : ℂ :=
  ctaLaplacian μ w x + ((τ ^ 2 : ℝ) : ℂ) * w x + ((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x

/-- Self-adjoint part `S_τ w = Δ_g w + τ² w` of `ctaCarlemanOp`. -/
noncomputable def ctaCarlemanSym (μ : R2 → ℝ) (τ : ℝ) (w : R3 → ℂ) (x : R3) : ℂ :=
  ctaLaplacian μ w x + ((τ ^ 2 : ℝ) : ℂ) * w x

private lemma dirDeriv_exp_x0_mul {τ : ℝ} {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (j : Fin 3)
    (x : R3) :
    dirDeriv b3 j (fun y => Complex.exp (((τ * y 0 : ℝ) : ℂ)) * w y) x =
      Complex.exp (((τ * x 0 : ℝ) : ℂ)) *
        (dirDeriv b3 j w x + (if j = 0 then ((τ : ℝ) : ℂ) * w x else 0)) := by
  let E : R3 → ℂ := fun y => Complex.exp (((τ * y 0 : ℝ) : ℂ))
  have hE_c : ContDiff ℝ (⊤ : ℕ∞) E :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff))
  have hE_d : dirDeriv b3 j E x =
      if j = 0 then ((τ : ℝ) : ℂ) * E x else 0 := by
    have h1 : HasDerivAt (fun t : ℝ => E (x + t • b3 j)) (dirDeriv b3 j E x) 0 :=
      hasDerivAt_comp_line (v := b3 j) (hE_c.differentiable (by simp) x)
    have hcoord : ∀ t : ℝ, (x + t • b3 j) 0 = x 0 + (if j = 0 then t else 0) := fun t => by
      fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
    have h2 : HasDerivAt (fun t : ℝ => E (x + t • b3 j))
        (if j = 0 then ((τ : ℝ) : ℂ) * E x else 0) 0 := by
      have heq : (fun t : ℝ => E (x + t • b3 j)) =
          fun t => Complex.exp (((τ * (x 0 + (if j = 0 then t else 0)) : ℝ) : ℂ)) := by
        funext t; dsimp only [E]; rw [hcoord t]
      rw [heq]
      split_ifs with hj
      · have hd1 : HasDerivAt (fun t : ℝ => ((τ * (x 0 + t) : ℝ) : ℂ)) ((τ : ℝ) : ℂ) 0 := by
          have hr : HasDerivAt (fun t : ℝ => τ * (x 0 + t)) τ 0 := by
            simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul τ
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr
        simpa [E, add_zero, mul_comm] using hd1.cexp
      · simp only [add_zero]; exact hasDerivAt_const 0 _
    exact h1.unique h2
  rw [dirDeriv_mul b3 j (hE_c.differentiable (by simp) x) (hw.differentiable one_ne_zero x), hE_d]
  split_ifs <;> ring

/-- **Exact Conjugation Identity for `ctaCarlemanOp`:**
`e^{-τ x₀} Δ_g (e^{τ x₀} w) = (Δ_g w + τ² w) + 2 τ ∂₀ w = ctaCarlemanOp μ τ w`. -/
theorem ctaCarlemanOp_conj_eq (μ : R2 → ℝ) (τ : ℝ) {w : R3 → ℂ} (hw : ContDiff ℝ 2 w) (x : R3) :
    Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) *
        ctaLaplacian μ (fun y => Complex.exp (((τ * y 0 : ℝ) : ℂ)) * w y) x =
      ctaCarlemanOp μ τ w x := by
  let E : R3 → ℂ := fun y => Complex.exp (((τ * y 0 : ℝ) : ℂ))
  have h1 : ∀ j : Fin 3, dirDeriv b3 j (fun y => E y * w y) =
      fun y => E y * (dirDeriv b3 j w y + (if j = 0 then ((τ : ℝ) : ℂ) * w y else 0)) := fun j =>
    funext fun y => dirDeriv_exp_x0_mul (hw.of_le (by norm_num)) j y
  have h2_0 : dirDeriv b3 0 (dirDeriv b3 0 (fun y => E y * w y)) x =
      E x * (dirDeriv b3 0 (dirDeriv b3 0 w) x + ((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x +
        ((τ ^ 2 : ℝ) : ℂ) * w x) := by
    rw [h1 0]
    simp only [↓reduceIte]
    have hsm : ContDiff ℝ 1 (fun y => dirDeriv b3 0 w y + ((τ : ℝ) : ℂ) * w y) :=
      (contDiff_dirDeriv b3 0 hw).add (contDiff_const.mul (hw.of_le (by norm_num)))
    dsimp only [E]
    rw [dirDeriv_exp_x0_mul hsm 0 x]
    simp only [↓reduceIte]
    rw [dirDeriv_add b3 0 ((contDiff_dirDeriv b3 0 hw).differentiable one_ne_zero x)
      ((contDiff_const.mul (hw.of_le (by norm_num))).differentiable one_ne_zero x),
      dirDeriv_const_mul b3 0 ((τ : ℝ) : ℂ) (hw.differentiable (by norm_num) x)]
    push_cast; ring
  have h2_1 : dirDeriv b3 1 (dirDeriv b3 1 (fun y => E y * w y)) x =
      E x * dirDeriv b3 1 (dirDeriv b3 1 w) x := by
    rw [h1 1]; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
    dsimp only [E]
    rw [dirDeriv_exp_x0_mul (contDiff_dirDeriv b3 1 hw) 1 x]
    simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
  have h2_2 : dirDeriv b3 2 (dirDeriv b3 2 (fun y => E y * w y)) x =
      E x * dirDeriv b3 2 (dirDeriv b3 2 w) x := by
    rw [h1 2]; simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
    dsimp only [E]
    rw [dirDeriv_exp_x0_mul (contDiff_dirDeriv b3 2 hw) 2 x]
    simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
  dsimp only [ctaCarlemanOp, ctaCarlemanSym, ctaLaplacian]
  rw [h2_0, h2_1, h2_2]
  have hcan : Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) * E x = 1 := by
    dsimp only [E]; rw [← Complex.exp_add]
    have : ((-(τ * x 0) : ℝ) : ℂ) + ((τ * x 0 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  calc Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) *
        (E x * (dirDeriv b3 0 (dirDeriv b3 0 w) x + ((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x +
            ((τ ^ 2 : ℝ) : ℂ) * w x) +
          ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
            (E x * dirDeriv b3 1 (dirDeriv b3 1 w) x +
              E x * dirDeriv b3 2 (dirDeriv b3 2 w) x))
      = (Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) * E x) *
          (dirDeriv b3 0 (dirDeriv b3 0 w) x +
            ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
              (dirDeriv b3 1 (dirDeriv b3 1 w) x + dirDeriv b3 2 (dirDeriv b3 2 w) x) +
            ((τ ^ 2 : ℝ) : ℂ) * w x + ((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x) := by ring
    _ = _ := by rw [hcan, one_mul]

/-- Exact Schwarz symmetry `∂_i ∂_j u = ∂_j ∂_i u` for any `C²` function `u : R3 → F`. -/
theorem dirDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : R3 → F} (hu : ContDiff ℝ 2 u) (i j : Fin 3) (x : R3) :
    (fderiv ℝ (fun y => fderiv ℝ u y (b3 j)) x) (b3 i) =
      (fderiv ℝ (fun y => fderiv ℝ u y (b3 i)) x) (b3 j) := by
  have hsym := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hcomp : ∀ k : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (b3 k)) x =
      (ContinuousLinearMap.apply ℝ F (b3 k)).comp (fderiv ℝ (fderiv ℝ u) x) := fun k =>
    ((ContinuousLinearMap.apply ℝ F (b3 k)).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hcomp j, hcomp i]
  exact hsym.eq (b3 i) (b3 j)

lemma dirDeriv_comm_C {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (i j : Fin 3) (x : R3) :
    dirDeriv b3 i (dirDeriv b3 j u) x = dirDeriv b3 j (dirDeriv b3 i u) x :=
  dirDeriv_comm hu i j x

/-- Test-function boundary vanishing condition on `∂Q_L` (`w = 0` on all 6 faces AND `∂₀ w = 0`
on the two faces `x₀ = ±L/2`). -/
def VanishesCarlemanBdry (L : ℝ) (w : R3 → ℂ) : Prop :=
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    w (boxPoint b3 j (L / 2) y) = 0 ∧ w (boxPoint b3 j (-L / 2) y) = 0) ∧
  (∀ (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    dirDeriv b3 0 w (boxPoint b3 0 (L / 2) y) = 0 ∧
    dirDeriv b3 0 w (boxPoint b3 0 (-L / 2) y) = 0)

private lemma integrableOn_boxSetND_real_c {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : R3) (2 * L))).mono_set fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

private lemma box_ibp_dirDeriv_zero {L : ℝ} (hL : 0 < L) {j : Fin 3} {f g : R3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hvan : ∀ y ∈ boxCube 2 L,
      f (boxPoint b3 j (L / 2) y) * g (boxPoint b3 j (L / 2) y) = 0 ∧
      f (boxPoint b3 j (-L / 2) y) * g (boxPoint b3 j (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, (dirDeriv b3 j f x * g x + f x * dirDeriv b3 j g x) = 0 := by
  have hdf : Continuous (dirDeriv b3 j f) :=
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hdg : Continuous (dirDeriv b3 j g) :=
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hc : Continuous (fun x => dirDeriv b3 j f x * g x + f x * dirDeriv b3 j g x) :=
    (hdf.mul hg.continuous).add (hf.continuous.mul hdg)
  rw [integral_boxSetND_eq_iterated b3 hL j hc]
  rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) (g := fun _ => (0 : ℂ)) fun y hy => ?_]
  · simp
  · have hbp_c : Continuous (fun t : ℝ => boxPoint b3 j t y) := by
      have h : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
        funext fun t => boxPoint_eq_add_smul b3 j t y
      rw [h]; fun_prop
    have hd : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s : ℝ => f (boxPoint b3 j s y) * g (boxPoint b3 j s y))
          (dirDeriv b3 j f (boxPoint b3 j t y) * g (boxPoint b3 j t y) +
            f (boxPoint b3 j t y) * dirDeriv b3 j g (boxPoint b3 j t y)) t := fun t _ => by
      have h1 : HasDerivAt (fun s => f (boxPoint b3 j s y))
          (dirDeriv b3 j f (boxPoint b3 j t y)) t :=
        (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)
      have h2 : HasDerivAt (fun s => g (boxPoint b3 j s y))
          (dirDeriv b3 j g (boxPoint b3 j t y)) t :=
        (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)
      exact h1.mul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc.comp hbp_c).intervalIntegrable _ _)]
    obtain ⟨hp, hn⟩ := hvan y hy
    rw [hp, hn, sub_self]

private lemma dirDeriv_star {j : Fin 3} {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    dirDeriv b3 j (fun y => star (f y)) x = star (dirDeriv b3 j f x) := by
  unfold dirDeriv
  have h1 := Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (Complex.conjCLE ∘ f) x (b3 j) = _
  rw [h1.fderiv]; rfl

private lemma dirDeriv_vanish_tangent_on_face {L : ℝ} {w : R3 → ℂ} (hw : ContDiff ℝ 1 w)
    (hvan : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      w (boxPoint b3 j (L / 2) y) = 0 ∧ w (boxPoint b3 j (-L / 2) y) = 0)
    {j k : Fin 3} (hjk : k ≠ j) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2)
    {y : Fin 2 → ℝ} (hy : ∀ a : Fin 2, y a ∈ Set.Ioo (-L / 2) (L / 2)) :
    dirDeriv b3 k w (boxPoint b3 j s y) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => w (boxPoint b3 j s y + t • b3 k))
      (dirDeriv b3 k w (boxPoint b3 j s y)) 0 :=
    hasDerivAt_comp_line (v := b3 k) (hw.differentiable one_ne_zero _)
  have hev : (fun t : ℝ => w (boxPoint b3 j s y + t • b3 k)) =ᶠ[𝓝 0] fun _ => 0 := by
    set δ := min (min (L / 2 - |y 0|) (L / 2 - |y 1|)) 1
    have h0 : |y 0| < L / 2 := abs_lt.mpr ⟨by linarith [(hy 0).1], (hy 0).2⟩
    have h1' : |y 1| < L / 2 := abs_lt.mpr ⟨by linarith [(hy 1).1], (hy 1).2⟩
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) zero_lt_one
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    let p := boxPoint b3 j s y + t • b3 k
    let y' : Fin 2 → ℝ := fun a => p (j.succAbove a)
    have hp_eq : p = boxPoint b3 j s y' := by
      ext r
      by_cases hr : r = j
      · subst hr
        have hc : boxPoint b3 r s y r = s := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 r s y
        have hc' : boxPoint b3 r s y' r = s := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 r s y'
        have hbk : b3 k r = 0 := by
          simp [b3, EuclideanSpace.basisFun_apply, hjk.symm]
        change (boxPoint b3 r s y + t • b3 k) r = boxPoint b3 r s y' r
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, hc', hbk, mul_zero, add_zero]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
        have hc' : boxPoint b3 j s y' (j.succAbove a) = y' a := by
          simpa [b3, EuclideanSpace.inner_single_left] using
            boxPoint_inner_succAbove b3 j s y' a
        simp [y', hc']
    have hy'_cube : y' ∈ boxCube 2 L := fun a _ => by
      have hc : boxPoint b3 j s y (j.succAbove a) = y a := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 j s y a
      have hp_a : p (j.succAbove a) = y a + t * b3 k (j.succAbove a) := by
        simp [p, hc]
      have hbk : |b3 k (j.succAbove a)| ≤ 1 := by
        by_cases he : j.succAbove a = k <;> simp [b3, EuclideanSpace.basisFun_apply, he]
      have hya : |y a| + |t| < L / 2 := by
        fin_cases a
        · have hle0 : δ ≤ L / 2 - |y 0| := (min_le_left _ _).trans (min_le_left _ _)
          change |y 0| + |t| < L / 2
          linarith
        · have hle1 : δ ≤ L / 2 - |y 1| := (min_le_left _ _).trans (min_le_right _ _)
          change |y 1| + |t| < L / 2
          linarith
      have habs : |y' a| < L / 2 := by
        dsimp only [y']; rw [hp_a]
        calc |y a + t * b3 k (j.succAbove a)|
            ≤ |y a| + |t * b3 k (j.succAbove a)| := abs_add_le _ _
          _ = |y a| + |t| * |b3 k (j.succAbove a)| := by rw [abs_mul]
          _ ≤ |y a| + |t| * 1 := by gcongr
          _ < L / 2 := by linarith
      exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2.le⟩
    change w p = 0
    rw [hp_eq]
    rcases hs with rfl | rfl
    · exact (hvan j y' hy'_cube).1
    · exact (hvan j y' hy'_cube).2
  have h2 : HasDerivAt (fun t : ℝ => w (boxPoint b3 j s y + t • b3 k)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- **Exact Zero-Commutator Curved Carleman Pythagoras Identity (ZERO curvature restriction):**
for every `C³` function `w` satisfying `VanishesCarlemanBdry L w`,
`∫_{Q_L} ‖P_τ w‖² e^{2μ} = ∫_{Q_L} ‖S_τ w‖² e^{2μ} + 4 τ² ∫_{Q_L} ‖∂₀ w‖² e^{2μ}`. -/
theorem cta_carleman_pythagoras_3D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (τ : ℝ)
    {w : R3 → ℂ} (hw : ContDiff ℝ 3 w) (hbdry : VanishesCarlemanBdry L w) :
    ∫ x in boxSetND b3 L, ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) =
      (∫ x in boxSetND b3 L, ‖ctaCarlemanSym μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) +
      4 * τ ^ 2 * ∫ x in boxSetND b3 L, ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd0w : ContDiff ℝ 2 (dirDeriv b3 0 w) := contDiff_dirDeriv_of_succ b3 0 hw
  have hd1w : ContDiff ℝ 2 (dirDeriv b3 1 w) := contDiff_dirDeriv_of_succ b3 1 hw
  have hd2w : ContDiff ℝ 2 (dirDeriv b3 2 w) := contDiff_dirDeriv_of_succ b3 2 hw
  have hS_cont : Continuous (ctaCarlemanSym μ τ w) := by
    unfold ctaCarlemanSym ctaLaplacian
    have h00 : Continuous (dirDeriv b3 0 (dirDeriv b3 0 w)) := continuous_dirDeriv b3 0 hd0w
    have h11 : Continuous (dirDeriv b3 1 (dirDeriv b3 1 w)) := continuous_dirDeriv b3 1 hd1w
    have h22 : Continuous (dirDeriv b3 2 (dirDeriv b3 2 w)) := continuous_dirDeriv b3 2 hd2w
    have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
    exact (h00.add (hexp.mul (h11.add h22))).add (continuous_const.mul hw.continuous)
  have hE_cont : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
  have hd0_cont : Continuous (dirDeriv b3 0 w) := continuous_dirDeriv b3 0 hw2
  -- Pointwise norm-squared expansion: ‖S + 2τ ∂₀w‖² = ‖S‖² + 4τ² ‖∂₀w‖² + 4τ Re(S * star(∂₀w))
  have hpt : ∀ x : R3,
      ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) =
        ‖ctaCarlemanSym μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) +
        4 * τ ^ 2 * (‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) +
        2 * τ * (2 * (ctaCarlemanSym μ τ w x * star (dirDeriv b3 0 w x)).re *
          Real.exp (2 * μ (yz2 x))) := fun x => by
    have hop : ctaCarlemanOp μ τ w x =
        ctaCarlemanSym μ τ w x + ((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x := rfl
    rw [hop, norm_add_sq_real]
    have hnorm2 : ‖((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x‖ ^ 2 =
        4 * τ ^ 2 * ‖dirDeriv b3 0 w x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hre : inner ℝ (ctaCarlemanSym μ τ w x) (((2 * τ : ℝ) : ℂ) * dirDeriv b3 0 w x) =
        2 * τ * (ctaCarlemanSym μ τ w x * star (dirDeriv b3 0 w x)).re := by
      rw [Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm2, hre]; ring
  -- Show the exact cross-term integral ∫ 2 Re(S * conj(∂₀w)) e^{2μ} = 0!
  have hcross0 : ∫ x in boxSetND b3 L,
      2 * (ctaCarlemanSym μ τ w x * star (dirDeriv b3 0 w x)).re *
        Real.exp (2 * μ (yz2 x)) = 0 := by
    -- Split into 3 terms: (1) e^{2μ} ∂₀²w, (2) τ² e^{2μ} w, (3) (∂₁²w + ∂₂²w) (e^{2μ} cancels!)
    have hpt_c : ∀ x : R3,
        2 * (ctaCarlemanSym μ τ w x * star (dirDeriv b3 0 w x)).re *
          Real.exp (2 * μ (yz2 x)) =
        (((dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re) +
        τ ^ 2 * (((dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re) +
        (dirDeriv b3 1 (dirDeriv b3 1 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 1 (dirDeriv b3 1 w) x)).re +
        (dirDeriv b3 2 (dirDeriv b3 2 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 2 (dirDeriv b3 2 w) x)).re := fun x => by
      unfold ctaCarlemanSym ctaLaplacian
      have hexp_cancel : Real.exp (-2 * μ (yz2 x)) * Real.exp (2 * μ (yz2 x)) = 1 := by
        rw [← Real.exp_add]; have : -2 * μ (yz2 x) + 2 * μ (yz2 x) = 0 := by ring
        rw [this, Real.exp_zero]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        zero_mul, mul_zero, sub_zero, add_zero]
      linear_combination
        2 * ((dirDeriv b3 1 (dirDeriv b3 1 w) x).re * (dirDeriv b3 0 w x).re +
             (dirDeriv b3 1 (dirDeriv b3 1 w) x).im * (dirDeriv b3 0 w x).im +
             (dirDeriv b3 2 (dirDeriv b3 2 w) x).re * (dirDeriv b3 0 w x).re +
             (dirDeriv b3 2 (dirDeriv b3 2 w) x).im * (dirDeriv b3 0 w x).im) * hexp_cancel
    -- Helper: ∂₀(f) * g + f * ∂₀(g) integrates to 0 with factor e^{2μ(yz2 x)}!
    have hE_c2 : ContDiff ℝ 2 (fun y : R3 => Real.exp (2 * μ (yz2 y))) :=
      (contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp
    have hterm1 : ∫ x in boxSetND b3 L,
        ((dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re = 0 := by
      let f : R3 → ℂ := fun x => dirDeriv b3 0 w x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)
      let g : R3 → ℂ := fun x => star (dirDeriv b3 0 w x)
      have hf : ContDiff ℝ 1 f :=
        (hd0w.of_le (by norm_num)).mul
          (Complex.ofRealCLM.contDiff.comp (hE_c2.of_le (by norm_num)))
      have hg : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp (hd0w.of_le (by norm_num))
      have h0 := box_ibp_dirDeriv_zero hL (j := 0) hf hg fun y hy => by
        obtain ⟨hp, hn⟩ := hbdry.2 y hy; simp [f, g, hp, hn]
      have hEq : ∀ x : R3,
          dirDeriv b3 0 f x * g x + f x * dirDeriv b3 0 g x =
            (dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
              dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
            ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := fun x => by
        have hE_d : DifferentiableAt ℝ (fun y : R3 => ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.comp hE_c2).differentiable (by norm_num) x
        have hdf : dirDeriv b3 0 f x = dirDeriv b3 0 (dirDeriv b3 0 w) x *
            ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := by
          dsimp only [f]
          rw [dirDeriv_mul b3 0 (hd0w.differentiable (by norm_num) x) hE_d,
            dirDeriv_yz2_comp_zero (f := fun z => ((Real.exp (2 * μ z) : ℝ) : ℂ)) x,
            mul_zero, add_zero]
        have hdg : dirDeriv b3 0 g x = star (dirDeriv b3 0 (dirDeriv b3 0 w) x) :=
          dirDeriv_star (hd0w.differentiable (by norm_num) x)
        rw [hdf, hdg]; dsimp only [f, g]; ring
      have hre0 := congrArg Complex.re h0
      simp_rw [hEq] at hre0
      have hc_int : IntegrableOn (fun x : R3 =>
          (dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L (by
          have h00 := continuous_dirDeriv b3 0 hd0w
          exact ((h00.mul hd0_cont.star).add (hd0_cont.mul h00.star)).mul
            (Complex.continuous_ofReal.comp hE_cont))
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int,
        Complex.zero_re] at hre0
      exact hre0
    have hterm2 : ∫ x in boxSetND b3 L,
        ((dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re = 0 := by
      let f : R3 → ℂ := fun x => w x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)
      let g : R3 → ℂ := fun x => star (w x)
      have hf : ContDiff ℝ 1 f :=
        hw1.mul (Complex.ofRealCLM.contDiff.comp (hE_c2.of_le (by norm_num)))
      have hg : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp hw1
      have h0 := box_ibp_dirDeriv_zero hL (j := 0) hf hg fun y hy => by
        obtain ⟨hp, hn⟩ := hbdry.1 0 y hy; simp [f, g, hp, hn]
      have hEq : ∀ x : R3,
          dirDeriv b3 0 f x * g x + f x * dirDeriv b3 0 g x =
            (dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
            ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := fun x => by
        have hE_d : DifferentiableAt ℝ (fun y : R3 => ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.comp hE_c2).differentiable (by norm_num) x
        have hdf : dirDeriv b3 0 f x = dirDeriv b3 0 w x *
            ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := by
          dsimp only [f]
          rw [dirDeriv_mul b3 0 (hw1.differentiable one_ne_zero x) hE_d,
            dirDeriv_yz2_comp_zero (f := fun z => ((Real.exp (2 * μ z) : ℝ) : ℂ)) x,
            mul_zero, add_zero]
        have hdg : dirDeriv b3 0 g x = star (dirDeriv b3 0 w x) :=
          dirDeriv_star (hw1.differentiable one_ne_zero x)
        rw [hdf, hdg]; dsimp only [f, g]; ring
      have hre0 := congrArg Complex.re h0
      simp_rw [hEq] at hre0
      have hc_int : IntegrableOn (fun x : R3 =>
          (dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          (((hd0_cont.mul hw.continuous.star).add (hw.continuous.mul hd0_cont.star)).mul
            (Complex.continuous_ofReal.comp hE_cont))
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int,
        Complex.zero_re] at hre0
      exact hre0
    -- Helper for transversal terms k = 1, 2:
    -- ∫ (∂_k² w * conj(∂₀w) + ∂₀w * conj(∂_k² w)) = -∫ ∂₀(|∂_k w|²) = 0!
    have hterm_k : ∀ k : Fin 3, k ≠ 0 →
        ∫ x in boxSetND b3 L,
          (dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 0 w x * star (dirDeriv b3 k (dirDeriv b3 k w) x)).re = 0 := fun k hk => by
      have hdkw : ContDiff ℝ 2 (dirDeriv b3 k w) := contDiff_dirDeriv_of_succ b3 k hw
      have hdk_c : Continuous (dirDeriv b3 k w) := hdkw.continuous
      have hdkk_c : Continuous (dirDeriv b3 k (dirDeriv b3 k w)) := continuous_dirDeriv b3 k hdkw
      have hdk0_c : Continuous (dirDeriv b3 k (dirDeriv b3 0 w)) := continuous_dirDeriv b3 k hd0w
      -- Step A: ∂₀ w = 0 on face k (for interior y ∈ (-L/2, L/2)², extended by continuity!)
      have hd0_van_k : ∀ y ∈ boxCube 2 L,
          dirDeriv b3 0 w (boxPoint b3 k (L / 2) y) = 0 ∧
          dirDeriv b3 0 w (boxPoint b3 k (-L / 2) y) = 0 := fun y hy => by
        have hface : ∀ s : ℝ, (s = L / 2 ∨ s = -L / 2) →
            dirDeriv b3 0 w (boxPoint b3 k s y) = 0 := fun s hs => by
          let F : (Fin 2 → ℝ) → ℂ := fun z => dirDeriv b3 0 w (boxPoint b3 k s z)
          have hFc : Continuous F := hd0_cont.comp (by
            have h : (fun z : Fin 2 → ℝ => boxPoint b3 k s z) =
                fun z => s • b3 k + ∑ a : Fin 2, z a • b3 (k.succAbove a) := by
              funext z; ext r
              by_cases hr : r = k
              · subst hr
                have hc : boxPoint b3 r s z r = s := by
                  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 r s z
                rw [hc]; simp [b3, EuclideanSpace.basisFun_apply]
              · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
                have hc : boxPoint b3 k s z (k.succAbove a) = z a := by
                  simpa [b3, EuclideanSpace.inner_single_left] using
                    boxPoint_inner_succAbove b3 k s z a
                rw [hc]; fin_cases a <;> simp [b3, EuclideanSpace.basisFun_apply]
            change Continuous (fun z : Fin 2 → ℝ => boxPoint b3 k s z)
            rw [h]; fun_prop)
          have hint : ∀ z : Fin 2 → ℝ, (∀ a : Fin 2, z a ∈ Set.Ioo (-L / 2) (L / 2)) →
              F z = 0 := fun z hz =>
            dirDeriv_vanish_tangent_on_face hw1 hbdry.1 hk.symm s hs hz
          have hcl : y ∈ closure {z : Fin 2 → ℝ | ∀ a : Fin 2, z a ∈ Set.Ioo (-L / 2) (L / 2)} := by
            rw [Metric.mem_closure_iff]; intro ε hε
            set τ := min (1 / 2) (ε / (2 * (‖y‖ + 1)))
            have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
            have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            refine ⟨(1 - τ) • y, fun a => ?_, ?_⟩
            · have ha := hy a (Set.mem_univ a)
              simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
              constructor <;> nlinarith [ha.1, ha.2]
            · rw [dist_eq_norm, show y - (1 - τ) • y = τ • y by module, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ]
              have h1 : τ * ‖y‖ ≤ ε / (2 * (‖y‖ + 1)) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg y)
              have h2 : ε / (2 * (‖y‖ + 1)) * ‖y‖ < ε := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖y‖ + 1))]
                nlinarith [norm_nonneg y]
              linarith
          exact (isClosed_eq hFc continuous_const).closure_subset_iff.mpr
            (fun z hz => hint z hz) hcl
        exact ⟨hface (L / 2) (Or.inl rfl), hface (-L / 2) (Or.inr rfl)⟩
      -- Step B: ∂_k w = 0 on face 0 (same tangent-vanishing argument!)
      have hdk_van_0 : ∀ y ∈ boxCube 2 L,
          dirDeriv b3 k w (boxPoint b3 0 (L / 2) y) = 0 ∧
          dirDeriv b3 k w (boxPoint b3 0 (-L / 2) y) = 0 := fun y hy => by
        have hface : ∀ s : ℝ, (s = L / 2 ∨ s = -L / 2) →
            dirDeriv b3 k w (boxPoint b3 0 s y) = 0 := fun s hs => by
          let F : (Fin 2 → ℝ) → ℂ := fun z => dirDeriv b3 k w (boxPoint b3 0 s z)
          have hFc : Continuous F := hdk_c.comp (by
            have h : (fun z : Fin 2 → ℝ => boxPoint b3 0 s z) =
                fun z => s • b3 0 + ∑ a : Fin 2, z a • b3 ((0 : Fin 3).succAbove a) := by
              funext z; ext r
              by_cases hr : r = 0
              · subst hr
                have hc : boxPoint b3 0 s z 0 = s := by
                  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 s z
                rw [hc]; simp [b3, EuclideanSpace.basisFun_apply]
              · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
                have hc : boxPoint b3 0 s z ((0 : Fin 3).succAbove a) = z a := by
                  simpa [b3, EuclideanSpace.inner_single_left] using
                    boxPoint_inner_succAbove b3 0 s z a
                rw [hc]; fin_cases a <;> simp [b3, EuclideanSpace.basisFun_apply]
            change Continuous (fun z : Fin 2 → ℝ => boxPoint b3 0 s z)
            rw [h]; fun_prop)
          have hint : ∀ z : Fin 2 → ℝ, (∀ a : Fin 2, z a ∈ Set.Ioo (-L / 2) (L / 2)) →
              F z = 0 := fun z hz =>
            dirDeriv_vanish_tangent_on_face hw1 hbdry.1 hk s hs hz
          have hcl : y ∈ closure {z : Fin 2 → ℝ | ∀ a : Fin 2, z a ∈ Set.Ioo (-L / 2) (L / 2)} := by
            rw [Metric.mem_closure_iff]; intro ε hε
            set τ := min (1 / 2) (ε / (2 * (‖y‖ + 1)))
            have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
            have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            refine ⟨(1 - τ) • y, fun a => ?_, ?_⟩
            · have ha := hy a (Set.mem_univ a)
              simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
              constructor <;> nlinarith [ha.1, ha.2]
            · rw [dist_eq_norm, show y - (1 - τ) • y = τ • y by module, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ]
              have h1 : τ * ‖y‖ ≤ ε / (2 * (‖y‖ + 1)) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg y)
              have h2 : ε / (2 * (‖y‖ + 1)) * ‖y‖ < ε := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖y‖ + 1))]
                nlinarith [norm_nonneg y]
              linarith
          exact (isClosed_eq hFc continuous_const).closure_subset_iff.mpr
            (fun z hz => hint z hz) hcl
        exact ⟨hface (L / 2) (Or.inl rfl), hface (-L / 2) (Or.inr rfl)⟩
      -- Step C: IBP in direction k (twice) and direction 0 (once) + Schwarz symmetry!
      have hstar_d0 : ContDiff ℝ 1 (fun y => star (dirDeriv b3 0 w y)) :=
        Complex.conjCLE.contDiff.comp (hd0w.of_le (by norm_num))
      have hstar_dk : ContDiff ℝ 1 (fun y => star (dirDeriv b3 k w y)) :=
        Complex.conjCLE.contDiff.comp (hdkw.of_le (by norm_num))
      have hibp1 := box_ibp_dirDeriv_zero hL (j := k) (hdkw.of_le (by norm_num)) hstar_d0
        fun y hy => by obtain ⟨hp, hn⟩ := hd0_van_k y hy; simp [hp, hn]
      have hibp2 := box_ibp_dirDeriv_zero hL (j := k) hstar_dk (hd0w.of_le (by norm_num))
        fun y hy => by obtain ⟨hp, hn⟩ := hd0_van_k y hy; simp [hp, hn]
      have hibp0 := box_ibp_dirDeriv_zero hL (j := 0) (hdkw.of_le (by norm_num)) hstar_dk
        fun y hy => by obtain ⟨hp, hn⟩ := hdk_van_0 y hy; simp [hp, hn]
      have hcomb : ∫ x in boxSetND b3 L,
          ((dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 k w x * dirDeriv b3 k (fun y => star (dirDeriv b3 0 w y)) x) +
          (dirDeriv b3 k (fun y => star (dirDeriv b3 k w y)) x * dirDeriv b3 0 w x +
            star (dirDeriv b3 k w x) * dirDeriv b3 k (dirDeriv b3 0 w) x) -
          (dirDeriv b3 0 (dirDeriv b3 k w) x * star (dirDeriv b3 k w x) +
            dirDeriv b3 k w x * dirDeriv b3 0 (fun y => star (dirDeriv b3 k w y)) x)) = 0 := by
        have hc1 : Continuous (fun x =>
            dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 k w x * dirDeriv b3 k (fun y => star (dirDeriv b3 0 w y)) x) := by
          have hs_c : Continuous (dirDeriv b3 k (fun y => star (dirDeriv b3 0 w y))) :=
            (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
              ((Complex.conjCLE.contDiff.comp (hd0w.of_le (by norm_num))).continuous_fderiv
                one_ne_zero)
          exact (hdkk_c.mul hd0_cont.star).add (hdk_c.mul hs_c)
        have hc2 : Continuous (fun x =>
            dirDeriv b3 k (fun y => star (dirDeriv b3 k w y)) x * dirDeriv b3 0 w x +
            star (dirDeriv b3 k w x) * dirDeriv b3 k (dirDeriv b3 0 w) x) := by
          have hs_c : Continuous (dirDeriv b3 k (fun y => star (dirDeriv b3 k w y))) :=
            (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
              ((Complex.conjCLE.contDiff.comp (hdkw.of_le (by norm_num))).continuous_fderiv
                one_ne_zero)
          exact (hs_c.mul hd0_cont).add (hdk_c.star.mul hdk0_c)
        have hc3 : Continuous (fun x =>
            dirDeriv b3 0 (dirDeriv b3 k w) x * star (dirDeriv b3 k w x) +
            dirDeriv b3 k w x * dirDeriv b3 0 (fun y => star (dirDeriv b3 k w y)) x) := by
          have h0k_c : Continuous (dirDeriv b3 0 (dirDeriv b3 k w)) := continuous_dirDeriv b3 0 hdkw
          have hs_c : Continuous (dirDeriv b3 0 (fun y => star (dirDeriv b3 k w y))) :=
            (ContinuousLinearMap.apply ℝ ℂ (b3 0)).continuous.comp
              ((Complex.conjCLE.contDiff.comp (hdkw.of_le (by norm_num))).continuous_fderiv
                one_ne_zero)
          exact (h0k_c.mul hdk_c.star).add (hdk_c.mul hs_c)
        have hc12 : Continuous (fun x =>
            (dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
              dirDeriv b3 k w x * dirDeriv b3 k (fun y => star (dirDeriv b3 0 w y)) x) +
            (dirDeriv b3 k (fun y => star (dirDeriv b3 k w y)) x * dirDeriv b3 0 w x +
              star (dirDeriv b3 k w x) * dirDeriv b3 k (dirDeriv b3 0 w) x)) := hc1.add hc2
        rw [integral_sub (integrableOn_boxSetND_of_continuous b3 L hc12)
            (integrableOn_boxSetND_of_continuous b3 L hc3),
          integral_add (integrableOn_boxSetND_of_continuous b3 L hc1)
            (integrableOn_boxSetND_of_continuous b3 L hc2),
          hibp1, hibp2, hibp0]; simp
      have hsimp : ∀ x : R3,
          ((dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 k w x * dirDeriv b3 k (fun y => star (dirDeriv b3 0 w y)) x) +
          (dirDeriv b3 k (fun y => star (dirDeriv b3 k w y)) x * dirDeriv b3 0 w x +
            star (dirDeriv b3 k w x) * dirDeriv b3 k (dirDeriv b3 0 w) x) -
          (dirDeriv b3 0 (dirDeriv b3 k w) x * star (dirDeriv b3 k w x) +
            dirDeriv b3 k w x * dirDeriv b3 0 (fun y => star (dirDeriv b3 k w y)) x)) =
          dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 0 w x * star (dirDeriv b3 k (dirDeriv b3 k w) x) := fun x => by
        rw [dirDeriv_star (hd0w.differentiable (by norm_num) x),
          dirDeriv_star (hdkw.differentiable (by norm_num) x),
          dirDeriv_star (hdkw.differentiable (by norm_num) x),
          dirDeriv_comm_C hw2 k 0 x]
        ring
      simp_rw [hsimp] at hcomb
      have hc_int : IntegrableOn (fun x =>
          dirDeriv b3 k (dirDeriv b3 k w) x * star (dirDeriv b3 0 w x) +
            dirDeriv b3 0 w x * star (dirDeriv b3 k (dirDeriv b3 k w) x))
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((hdkk_c.mul hd0_cont.star).add (hd0_cont.mul hdkk_c.star))
      have hre0 := congrArg Complex.re hcomb
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int,
        Complex.zero_re] at hre0
      exact hre0
    simp_rw [hpt_c]
    have h00_c := continuous_dirDeriv b3 0 hd0w
    have h11_c := continuous_dirDeriv b3 1 hd1w
    have h22_c := continuous_dirDeriv b3 2 hd2w
    have hc1 : Continuous (fun x : R3 =>
        ((dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re) :=
      Complex.continuous_re.comp (((h00_c.mul hd0_cont.star).add (hd0_cont.mul h00_c.star)).mul
        (Complex.continuous_ofReal.comp hE_cont))
    have hc2 : Continuous (fun x : R3 =>
        τ ^ 2 * ((dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re) :=
      continuous_const.mul (Complex.continuous_re.comp
        (((hd0_cont.mul hw.continuous.star).add (hw.continuous.mul hd0_cont.star)).mul
          (Complex.continuous_ofReal.comp hE_cont)))
    have hc3 : Continuous (fun x : R3 =>
        (dirDeriv b3 1 (dirDeriv b3 1 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 1 (dirDeriv b3 1 w) x)).re) :=
      Complex.continuous_re.comp ((h11_c.mul hd0_cont.star).add (hd0_cont.mul h11_c.star))
    have hc4 : Continuous (fun x : R3 =>
        (dirDeriv b3 2 (dirDeriv b3 2 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 2 (dirDeriv b3 2 w) x)).re) :=
      Complex.continuous_re.comp ((h22_c.mul hd0_cont.star).add (hd0_cont.mul h22_c.star))
    have hc12 : Continuous (fun x : R3 =>
        ((dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re +
        τ ^ 2 * ((dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re) := hc1.add hc2
    have hc123 : Continuous (fun x : R3 =>
        ((dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 0 (dirDeriv b3 0 w) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re +
        τ ^ 2 * ((dirDeriv b3 0 w x * star (w x) + w x * star (dirDeriv b3 0 w x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)).re +
        (dirDeriv b3 1 (dirDeriv b3 1 w) x * star (dirDeriv b3 0 w x) +
          dirDeriv b3 0 w x * star (dirDeriv b3 1 (dirDeriv b3 1 w) x)).re) := hc12.add hc3
    rw [integral_add (integrableOn_boxSetND_real_c hL hc123)
        (integrableOn_boxSetND_real_c hL hc4),
      integral_add (integrableOn_boxSetND_real_c hL hc12)
        (integrableOn_boxSetND_real_c hL hc3),
      integral_add (integrableOn_boxSetND_real_c hL hc1)
        (integrableOn_boxSetND_real_c hL hc2),
      integral_const_mul, hterm1, hterm2, hterm_k 1 (by decide), hterm_k 2 (by decide)]
    ring
  simp_rw [hpt]
  have h1c : Continuous (fun x : R3 => ‖ctaCarlemanSym μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) :=
    (hS_cont.norm.pow 2).mul hE_cont
  have h2c : Continuous (fun x : R3 =>
      4 * τ ^ 2 * (‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))) :=
    continuous_const.mul ((hd0_cont.norm.pow 2).mul hE_cont)
  have h3c : Continuous (fun x : R3 =>
      2 * τ * (2 * (ctaCarlemanSym μ τ w x * star (dirDeriv b3 0 w x)).re *
        Real.exp (2 * μ (yz2 x)))) :=
    continuous_const.mul ((continuous_const.mul
      (Complex.continuous_re.comp (hS_cont.mul hd0_cont.star))).mul hE_cont)
  have h12c : Continuous (fun x : R3 =>
      ‖ctaCarlemanSym μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) +
      4 * τ ^ 2 * (‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))) := h1c.add h2c
  rw [integral_add (integrableOn_boxSetND_real_c hL h12c)
      (integrableOn_boxSetND_real_c hL h3c),
    integral_add (integrableOn_boxSetND_real_c hL h1c) (integrableOn_boxSetND_real_c hL h2c),
    integral_const_mul, integral_const_mul, hcross0, mul_zero, add_zero]

private lemma setIntegral_real_eq_iterated_box {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) := by
  have hc := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hf)
  have h1 := congrArg Complex.re hc
  change (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)).re =
    (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 j t y) : ℝ) : ℂ)).re at h1
  simp_rw [intervalIntegral.integral_ofReal] at h1
  have hl : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) := integral_ofReal
  have hr : (∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hl, hr, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact h1

/-- **Exact Curved 3D CTA Carleman `L²(dV_g)` Estimate (`L / (4 |τ|)`):**
for ANY curved transversal metric `e^{2μ(x₁, x₂)} I₂` (zero curvature assumption!), ANY `τ ≠ 0`,
and ANY `C³` function `w` satisfying `VanishesCarlemanBdry L w`,
`∫_{Q_L} ‖w‖² e^{2μ} ≤ (L² / (16 τ²)) ∫_{Q_L} ‖P_τ w‖² e^{2μ}`. -/
theorem cta_carleman_L2_est_3D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {τ : ℝ} (hτ : τ ≠ 0)
    {w : R3 → ℂ} (hw : ContDiff ℝ 3 w) (hbdry : VanishesCarlemanBdry L w) :
    ∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      (L ^ 2 / (16 * τ ^ 2)) *
        ∫ x in boxSetND b3 L, ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := by
  have hpyth := cta_carleman_pythagoras_3D hL hμ τ hw hbdry
  have hS_nn : 0 ≤ ∫ x in boxSetND b3 L,
      ‖ctaCarlemanSym μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hd0_le : 4 * τ ^ 2 * ∫ x in boxSetND b3 L,
      ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      ∫ x in boxSetND b3 L, ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := by
    linarith
  -- 1D Poincaré in x₀ with factor e^{2μ(x₁, x₂)} (independent of x₀!):
  have hpoin_x0 : ∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      (L ^ 2 / 4) * ∫ x in boxSetND b3 L,
        ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := by
    have hE_c : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
      Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
    have hc_w : Continuous (fun x : R3 => ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) :=
      (hw.continuous.norm.pow 2).mul hE_c
    have hc_dw : Continuous (fun x : R3 => ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) :=
      ((continuous_dirDeriv b3 0 (hw.of_le (by norm_num) : ContDiff ℝ 1 w)).norm.pow 2).mul hE_c
    rw [setIntegral_real_eq_iterated_box hL 0 hc_w,
      setIntegral_real_eq_iterated_box hL 0 hc_dw, ← integral_const_mul]
    have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    have hbp0 : ∀ (t : ℝ) (y : Fin 2 → ℝ), boxPoint b3 0 t y = mk3 t (y 0) (y 1) := fun t y => by
      ext j
      fin_cases j
      · simpa [b3, mk3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y
      · simpa [b3, mk3, EuclideanSpace.inner_single_left] using
          boxPoint_inner_succAbove b3 0 t y 0
      · simpa [b3, mk3, EuclideanSpace.inner_single_left] using
          boxPoint_inner_succAbove b3 0 t y 1
    have hcont_y : ∀ {F : R3 → ℝ}, Continuous F →
        IntegrableOn (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), F (boxPoint b3 0 t y))
          (boxCube 2 L) volume := fun {F} hF => by
      have hbp_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 0 p.2 p.1) := by
        have h : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 0 p.2 p.1) =
            fun p => p.2 • b3 0 + p.1 0 • b3 1 + p.1 1 • b3 2 := by
          funext p; rw [hbp0]; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [h]; fun_prop
      have hFbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => F (boxPoint b3 0 p.2 p.1)) := hF.comp hbp_c
      have hpar : Continuous (fun y : Fin 2 → ℝ =>
          ∫ t in (-L / 2)..(L / 2), F (boxPoint b3 0 t y)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFbp _ _
      have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      exact (hpar.continuousOn.integrableOn_compact hcomp).mono_set fun y hy j _ =>
        Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
    refine setIntegral_mono_on (hcont_y hc_w) ((hcont_y hc_dw).const_mul _)
      (measurableSet_boxCube 2 L) fun y hy => ?_
    have hyz : ∀ t : ℝ, yz2 (boxPoint b3 0 t y) = mk2 (y 0) (y 1) := fun t => by
      rw [hbp0]; rfl
    simp_rw [hyz, intervalIntegral.integral_mul_const]
    have hbp_c : Continuous (fun t : ℝ => boxPoint b3 0 t y) := by
      have h : (fun t : ℝ => boxPoint b3 0 t y) = fun t => boxPoint b3 0 0 y + t • b3 0 :=
        funext fun t => boxPoint_eq_add_smul b3 0 t y
      rw [h]; fun_prop
    have hre_p : ∫ t in (-L / 2)..(L / 2), (w (boxPoint b3 0 t y)).re ^ 2 ≤
        (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (dirDeriv b3 0 w (boxPoint b3 0 t y)).re ^ 2 := by
      refine intervalIntegral_sq_le_of_vanish hL
        ((Complex.continuous_re.comp (continuous_dirDeriv b3 0 hw1)).comp hbp_c)
        (fun t _ => ?_) (by simp [(hbdry.1 0 y hy).2]) (by simp [(hbdry.1 0 y hy).1])
      have hd := (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_boxPoint b3 0 y t)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have him_p : ∫ t in (-L / 2)..(L / 2), (w (boxPoint b3 0 t y)).im ^ 2 ≤
        (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (dirDeriv b3 0 w (boxPoint b3 0 t y)).im ^ 2 := by
      refine intervalIntegral_sq_le_of_vanish hL
        ((Complex.continuous_im.comp (continuous_dirDeriv b3 0 hw1)).comp hbp_c)
        (fun t _ => ?_) (by simp [(hbdry.1 0 y hy).2]) (by simp [(hbdry.1 0 y hy).1])
      have hd := (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_boxPoint b3 0 y t)
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    have hnorm_sum : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp_rw [hnorm_sum]
    have hi_wr : IntervalIntegrable (fun t => (w (boxPoint b3 0 t y)).re ^ 2)
        volume (-L / 2) (L / 2) :=
      ((Complex.continuous_re.comp (hw.continuous.comp hbp_c)).pow 2).intervalIntegrable _ _
    have hi_wi : IntervalIntegrable (fun t => (w (boxPoint b3 0 t y)).im ^ 2)
        volume (-L / 2) (L / 2) :=
      ((Complex.continuous_im.comp (hw.continuous.comp hbp_c)).pow 2).intervalIntegrable _ _
    have hi_dr : IntervalIntegrable (fun t => (dirDeriv b3 0 w (boxPoint b3 0 t y)).re ^ 2)
        volume (-L / 2) (L / 2) :=
      ((Complex.continuous_re.comp ((continuous_dirDeriv b3 0 hw1).comp
        hbp_c)).pow 2).intervalIntegrable _ _
    have hi_di : IntervalIntegrable (fun t => (dirDeriv b3 0 w (boxPoint b3 0 t y)).im ^ 2)
        volume (-L / 2) (L / 2) :=
      ((Complex.continuous_im.comp ((continuous_dirDeriv b3 0 hw1).comp
        hbp_c)).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi_wr hi_wi, intervalIntegral.integral_add hi_dr hi_di]
    have hsum_le : (∫ t in (-L / 2)..(L / 2), (w (boxPoint b3 0 t y)).re ^ 2) +
        (∫ t in (-L / 2)..(L / 2), (w (boxPoint b3 0 t y)).im ^ 2) ≤
        (L ^ 2 / 4) * ((∫ t in (-L / 2)..(L / 2), (dirDeriv b3 0 w (boxPoint b3 0 t y)).re ^ 2) +
          (∫ t in (-L / 2)..(L / 2), (dirDeriv b3 0 w (boxPoint b3 0 t y)).im ^ 2)) := by
      linarith
    calc _ ≤ (L ^ 2 / 4) * ((∫ t in (-L / 2)..(L / 2),
              (dirDeriv b3 0 w (boxPoint b3 0 t y)).re ^ 2) +
            (∫ t in (-L / 2)..(L / 2), (dirDeriv b3 0 w (boxPoint b3 0 t y)).im ^ 2)) *
            Real.exp (2 * μ (mk2 (y 0) (y 1))) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
      _ = _ := by ring
  have hτ2 : 0 < 4 * τ ^ 2 := by positivity
  calc ∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
      ≤ (L ^ 2 / 4) * ∫ x in boxSetND b3 L,
          ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := hpoin_x0
    _ = (L ^ 2 / (16 * τ ^ 2)) * (4 * τ ^ 2 * ∫ x in boxSetND b3 L,
          ‖dirDeriv b3 0 w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
        field_simp [hτ]; ring
    _ ≤ (L ^ 2 / (16 * τ ^ 2)) * ∫ x in boxSetND b3 L,
          ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
        mul_le_mul_of_nonneg_left hd0_le (by positivity)

/-- **Curved 3D CTA Carleman Estimate with Bounded Potential (`L / (2 |τ|)`):**
if `‖q x‖ ≤ M_q` on `Q_L` and `|τ| ≥ (L / 2) * M_q` (`τ ≠ 0`), then
`√(∫ ‖w‖² e^{2μ}) ≤ (L / (2 |τ|)) √(∫ ‖P_τ w - q w‖² e^{2μ})`. -/
theorem cta_carleman_potential_L2_est_3D {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {q : R3 → ℂ} (hq_c : Continuous q)
    (hq_bd : ∀ x ∈ boxSetND b3 L, ‖q x‖ ≤ M_q)
    {τ : ℝ} (hτ : τ ≠ 0) (hτ_big : (L / 2) * M_q ≤ |τ|)
    {w : R3 → ℂ} (hw : ContDiff ℝ 3 w) (hbdry : VanishesCarlemanBdry L w) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      (L / (2 * |τ|)) *
        Real.sqrt (∫ x in boxSetND b3 L,
          ‖ctaCarlemanOp μ τ w x - q x * w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
  have hE_c : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
  have hP_c : Continuous (ctaCarlemanOp μ τ w) := by
    unfold ctaCarlemanOp ctaLaplacian
    have h00 := continuous_dirDeriv b3 0 (contDiff_dirDeriv_of_succ b3 0 hw)
    have h11 := continuous_dirDeriv b3 1 (contDiff_dirDeriv_of_succ b3 1 hw)
    have h22 := continuous_dirDeriv b3 2 (contDiff_dirDeriv_of_succ b3 2 hw)
    have hd0 := continuous_dirDeriv b3 0 (hw.of_le (by norm_num) : ContDiff ℝ 1 w)
    have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
    exact ((h00.add (hexp.mul (h11.add h22))).add (continuous_const.mul hw.continuous)).add
      (continuous_const.mul hd0)
  let A : R3 → ℝ := fun x => ‖ctaCarlemanOp μ τ w x - q x * w x‖ * Real.exp (μ (yz2 x))
  let B : R3 → ℝ := fun x => ‖q x * w x‖ * Real.exp (μ (yz2 x))
  have hA_c : Continuous A :=
    (hP_c.sub (hq_c.mul hw.continuous)).norm.mul
      ((hμ.comp (contDiff_yz2.of_le le_top)).exp).continuous
  have hB_c : Continuous B :=
    (hq_c.mul hw.continuous).norm.mul
      ((hμ.comp (contDiff_yz2.of_le le_top)).exp).continuous
  have hP_le : ∀ x : R3, ‖ctaCarlemanOp μ τ w x‖ * Real.exp (μ (yz2 x)) ≤ A x + B x := fun x => by
    have htri : ‖ctaCarlemanOp μ τ w x‖ ≤ ‖ctaCarlemanOp μ τ w x - q x * w x‖ + ‖q x * w x‖ := by
      simpa [sub_add_cancel] using norm_add_le (ctaCarlemanOp μ τ w x - q x * w x) (q x * w x)
    dsimp only [A, B]; rw [← add_mul]
    exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
  have hcs := sq_integral_mul_le_boxSetND b3 L hA_c hB_c
  set IA := ∫ x in boxSetND b3 L, A x ^ 2
  set IB := ∫ x in boxSetND b3 L, B x ^ 2
  set IW := ∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
  set IP := ∫ x in boxSetND b3 L, ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
  have hIA_nn : 0 ≤ IA := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hIB_nn : 0 ≤ IB := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hIW_nn : 0 ≤ IW := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hAB_le : ∫ x in boxSetND b3 L, A x * B x ≤ Real.sqrt IA * Real.sqrt IB := by
    have hnn : 0 ≤ ∫ x in boxSetND b3 L, A x * B x :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    have hsq : (∫ x in boxSetND b3 L, A x * B x) ^ 2 ≤ (Real.sqrt IA * Real.sqrt IB) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hIA_nn, Real.sq_sqrt hIB_nn]; exact hcs
    nlinarith [mul_nonneg (Real.sqrt_nonneg IA) (Real.sqrt_nonneg IB)]
  have hIP_le : IP ≤ (Real.sqrt IA + Real.sqrt IB) ^ 2 := by
    have h1 : IP ≤ ∫ x in boxSetND b3 L, (A x + B x) ^ 2 :=
      setIntegral_mono_on (integrableOn_boxSetND_real_c hL ((hP_c.norm.pow 2).mul hE_c))
        (integrableOn_boxSetND_real_c hL ((hA_c.add hB_c).pow 2)) (measurableSet_boxSetND b3 L)
        fun x _ => by
          have hexp2 : Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hP_le x) 2
          rwa [mul_pow, hexp2] at hsq
    have hexp_int : ∫ x in boxSetND b3 L, (A x + B x) ^ 2 =
        IA + 2 * (∫ x in boxSetND b3 L, A x * B x) + IB := by
      have hfn : (fun x => (A x + B x) ^ 2) = fun x => A x ^ 2 + 2 * (A x * B x) + B x ^ 2 := by
        funext x; ring
      have hiA2 : IntegrableOn (fun x => A x ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_c hL (hA_c.pow 2)
      have hi2AB : IntegrableOn (fun x => 2 * (A x * B x)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_c hL (continuous_const.mul (hA_c.mul hB_c))
      have hiA2AB : IntegrableOn (fun x => A x ^ 2 + 2 * (A x * B x)) (boxSetND b3 L) volume :=
        hiA2.add hi2AB
      have hiB2 : IntegrableOn (fun x => B x ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_c hL (hB_c.pow 2)
      rw [hfn, integral_add hiA2AB hiB2, integral_add hiA2 hi2AB, integral_const_mul]
    rw [hexp_int] at h1
    rw [add_sq, Real.sq_sqrt hIA_nn, Real.sq_sqrt hIB_nn]
    linarith
  have hsrIP : Real.sqrt IP ≤ Real.sqrt IA + Real.sqrt IB :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hIP_le⟩
  have hIB_le : IB ≤ M_q ^ 2 * IW := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxSetND_real_c hL (hB_c.pow 2))
      (integrableOn_boxSetND_real_c hL (continuous_const.mul ((hw.continuous.norm.pow 2).mul hE_c)))
      (measurableSet_boxSetND b3 L) fun x hx => by
        dsimp only [B]
        have hexp2 : Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, hexp2, norm_mul, mul_pow]
        have hq2 : ‖q x‖ ^ 2 ≤ M_q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hx) 2
        calc ‖q x‖ ^ 2 * ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
            ≤ M_q ^ 2 * ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq2 (sq_nonneg _))
                (Real.exp_pos _).le
          _ = M_q ^ 2 * (‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by ring
  have hsrIB : Real.sqrt IB ≤ M_q * Real.sqrt IW := by
    calc Real.sqrt IB ≤ Real.sqrt (M_q ^ 2 * IW) := Real.sqrt_le_sqrt hIB_le
      _ = Real.sqrt (M_q ^ 2) * Real.sqrt IW := Real.sqrt_mul (sq_nonneg _) _
      _ = M_q * Real.sqrt IW := by rw [Real.sqrt_sq hMq]
  have hcarl := cta_carleman_L2_est_3D hL hμ hτ hw hbdry
  have hsrIW : Real.sqrt IW ≤ (L / (4 * |τ|)) * Real.sqrt IP := by
    have hcoeff : L ^ 2 / (16 * τ ^ 2) = (L / (4 * |τ|)) ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; ring
    rw [hcoeff] at hcarl
    calc Real.sqrt IW ≤ Real.sqrt ((L / (4 * |τ|)) ^ 2 * IP) := Real.sqrt_le_sqrt hcarl
      _ = Real.sqrt ((L / (4 * |τ|)) ^ 2) * Real.sqrt IP := Real.sqrt_mul (sq_nonneg _) _
      _ = (L / (4 * |τ|)) * Real.sqrt IP := by rw [Real.sqrt_sq (by positivity)]
  have hIA_eq : IA = ∫ x in boxSetND b3 L,
      ‖ctaCarlemanOp μ τ w x - q x * w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      dsimp only [A]
      have hexp2 : Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp2]
  rw [← hIA_eq]
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  have hhalf : (L / (4 * |τ|)) * M_q ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * |τ|)]
    linarith
  have h1 : Real.sqrt IW ≤ (L / (4 * |τ|)) * Real.sqrt IA + (1 / 2) * Real.sqrt IW := by
    calc Real.sqrt IW ≤ (L / (4 * |τ|)) * Real.sqrt IP := hsrIW
      _ ≤ (L / (4 * |τ|)) * (Real.sqrt IA + M_q * Real.sqrt IW) :=
          mul_le_mul_of_nonneg_left (hsrIP.trans (by linarith)) (by positivity)
      _ = (L / (4 * |τ|)) * Real.sqrt IA + ((L / (4 * |τ|)) * M_q) * Real.sqrt IW := by ring
      _ ≤ (L / (4 * |τ|)) * Real.sqrt IA + (1 / 2) * Real.sqrt IW := by
          gcongr
  have h2 : (1 / 2) * Real.sqrt IW ≤ (L / (4 * |τ|)) * Real.sqrt IA := by linarith
  have h3 : L / (2 * |τ|) = 2 * (L / (4 * |τ|)) := by ring
  rw [h3]; linarith

/-- **Abstract Hilbert Carleman Weak Solvability (Hahn–Banach + Fréchet–Riesz):**
for ANY complete complex Hilbert space `H`, ANY complex vector space `W` of test functions, and
ANY linear maps `T A : W →ₗ[ℂ] H` satisfying the a priori Carleman bound `‖A w‖ ≤ C * ‖T w‖`,
every `f : H` admits a weak solution `r : H` of `T^* r = A^* f`
(`∀ w, inner ℂ r (T w) = inner ℂ f (A w)`) with exact norm bound `‖r‖ ≤ C * ‖f‖`. -/
theorem hilbert_carleman_weak_sol_exists {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W]
    (T A : W →ₗ[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ w : W, ‖A w‖ ≤ C * ‖T w‖) (f : H) :
    ∃ r : H, ‖r‖ ≤ C * ‖f‖ ∧ ∀ w : W, inner ℂ r (T w) = inner ℂ f (A w) := by
  let V : Submodule ℂ H := LinearMap.range T
  have hwell : ∀ w₁ w₂ : W, T w₁ = T w₂ → inner ℂ f (A w₁) = inner ℂ f (A w₂) := fun w₁ w₂ h => by
    have h0 : T (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hAn : ‖A (w₁ - w₂)‖ ≤ 0 := by
      have := hest (w₁ - w₂); rw [h0, norm_zero, mul_zero] at this; exact this
    have hA0 : A w₁ = A w₂ := sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp hAn)
    rw [hA0]
  -- Define linear functional ℓ on V = range T by ℓ (T w) = inner ℂ f (A w)
  let ℓ_fun : V → ℂ := fun y => inner ℂ f (A (Classical.choose y.2))
  have hℓ_eval : ∀ w : W, ℓ_fun ⟨T w, ⟨w, rfl⟩⟩ = inner ℂ f (A w) := fun w =>
    hwell _ w (Classical.choose_spec (⟨w, rfl⟩ : T w ∈ V))
  let ℓ_lin : V →ₗ[ℂ] ℂ :=
    { toFun := ℓ_fun
      map_add' := fun x y => by
        obtain ⟨wx, hwx⟩ := x.2; obtain ⟨wy, hwy⟩ := y.2
        have hx : x = ⟨T wx, ⟨wx, rfl⟩⟩ := Subtype.ext hwx.symm
        have hy : y = ⟨T wy, ⟨wy, rfl⟩⟩ := Subtype.ext hwy.symm
        have hxy : x + y = ⟨T (wx + wy), ⟨wx + wy, rfl⟩⟩ :=
          Subtype.ext (by simp [map_add, hwx, hwy])
        rw [hxy, hx, hy, hℓ_eval, hℓ_eval, hℓ_eval, map_add, inner_add_right]
      map_smul' := fun c x => by
        obtain ⟨wx, hwx⟩ := x.2
        have hx : x = ⟨T wx, ⟨wx, rfl⟩⟩ := Subtype.ext hwx.symm
        have hcx : c • x = ⟨T (c • wx), ⟨c • wx, rfl⟩⟩ :=
          Subtype.ext (by simp [map_smul, hwx])
        rw [hcx, hx, hℓ_eval, hℓ_eval, map_smul, inner_smul_right]; rfl }
  let ℓ : StrongDual ℂ V := ℓ_lin.mkContinuous (C * ‖f‖) fun y => by
    obtain ⟨w, hw⟩ := y.2
    have hy : y = ⟨T w, ⟨w, rfl⟩⟩ := Subtype.ext hw.symm
    rw [hy]
    change ‖ℓ_fun ⟨T w, ⟨w, rfl⟩⟩‖ ≤ C * ‖f‖ * ‖(⟨T w, ⟨w, rfl⟩⟩ : V)‖
    rw [hℓ_eval w]
    calc ‖inner ℂ f (A w)‖ ≤ ‖f‖ * ‖A w‖ := norm_inner_le_norm f (A w)
      _ ≤ ‖f‖ * (C * ‖T w‖) := mul_le_mul_of_nonneg_left (hest w) (norm_nonneg f)
      _ = C * ‖f‖ * ‖(⟨T w, ⟨w, rfl⟩⟩ : V)‖ := by change ‖f‖ * (C * ‖T w‖) = C * ‖f‖ * ‖T w‖; ring
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq V ℓ
  let r : H := (InnerProductSpace.toDual ℂ H).symm g
  refine ⟨r, ?_, fun w => ?_⟩
  · have hr_n : ‖r‖ = ‖g‖ := LinearIsometryEquiv.norm_map _ g
    rw [hr_n, hg_norm]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg f)) _
  · have hpair : inner ℂ r (T w) = g (T w) := by
      have := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℂ H) g
      exact congrFun (congrArg DFunLike.coe this) (T w)
    rw [hpair]
    exact (hg_ext ⟨T w, ⟨w, rfl⟩⟩).trans (hℓ_eval w)

/-- **Unconditional Curved 3D CTA Weak `L²` CGO Remainder Existence:**
for ANY `C²` conformal exponent `μ`, ANY continuous potential `q` with `‖q‖ ≤ M_q` on `Q_L`,
ANY `|τ| ≥ (L / 2) * M_q` (`τ ≠ 0`), and ANY source `f ∈ Lp ℂ 2 (volume.restrict (boxSetND b3 L))`,
there exists `r ∈ Lp ℂ 2 (volume.restrict (boxSetND b3 L))` with `‖r‖ ≤ (L / (2 |τ|)) * ‖f‖`
satisfying the exact weak curved Carleman PDE
`⟪r, e^μ (P_τ - q̄) w⟫_{L²(Q_L)} = ⟪f, e^μ w⟫_{L²(Q_L)}` for EVERY `C³` test function `w`
with `VanishesCarlemanBdry L w`. -/
theorem cta_carleman_weak_cgo_exists_3D {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {q : R3 → ℂ} (hq_c : Continuous q)
    (hq_bd : ∀ x ∈ boxSetND b3 L, ‖q x‖ ≤ M_q)
    {τ : ℝ} (hτ : τ ≠ 0) (hτ_big : (L / 2) * M_q ≤ |τ|)
    (f : Lp ℂ 2 (volume.restrict (boxSetND b3 L))) :
    ∃ r : Lp ℂ 2 (volume.restrict (boxSetND b3 L)),
      ‖r‖ ≤ (L / (2 * |τ|)) * ‖f‖ ∧
      ∀ (w : R3 → ℂ), ContDiff ℝ 3 w → VanishesCarlemanBdry L w →
        ∫ x in boxSetND b3 L,
            star ((r : R3 → ℂ) x) *
              (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
                (ctaCarlemanOp μ τ w x - star (q x) * w x)) =
          ∫ x in boxSetND b3 L,
            star ((f : R3 → ℂ) x) * (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * w x) := by
  let ν : Measure R3 := volume.restrict (boxSetND b3 L)
  -- Subspace W of C³ test functions satisfying VanishesCarlemanBdry L
  let W : Submodule ℂ (R3 → ℂ) :=
    { carrier := {w | ContDiff ℝ 3 w ∧ VanishesCarlemanBdry L w}
      add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1,
        ⟨fun j y hy => ⟨by simp [(hu.2.1 j y hy).1, (hv.2.1 j y hy).1],
            by simp [(hu.2.1 j y hy).2, (hv.2.1 j y hy).2]⟩,
          fun y hy => ⟨by
            change dirDeriv b3 0 (fun z => u z + v z) _ = 0
            rw [dirDeriv_add b3 0 (hu.1.differentiable (by norm_num) _)
              (hv.1.differentiable (by norm_num) _), (hu.2.2 y hy).1, (hv.2.2 y hy).1, add_zero],
            by change dirDeriv b3 0 (fun z => u z + v z) _ = 0
               rw [dirDeriv_add b3 0 (hu.1.differentiable (by norm_num) _)
                 (hv.1.differentiable (by norm_num) _), (hu.2.2 y hy).2, (hv.2.2 y hy).2,
                 add_zero]⟩⟩⟩
      zero_mem' := ⟨contDiff_const, ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨by unfold dirDeriv; simp,
        by unfold dirDeriv; simp⟩⟩⟩
      smul_mem' := fun c {u} hu => ⟨contDiff_const.mul hu.1,
        ⟨fun j y hy => ⟨by simp [(hu.2.1 j y hy).1], by simp [(hu.2.1 j y hy).2]⟩,
         fun y hy => ⟨by
            change dirDeriv b3 0 (fun z => c * u z) _ = 0
            rw [dirDeriv_const_mul b3 0 c (hu.1.differentiable (by norm_num) _),
              (hu.2.2 y hy).1, mul_zero],
            by change dirDeriv b3 0 (fun z => c * u z) _ = 0
               rw [dirDeriv_const_mul b3 0 c (hu.1.differentiable (by norm_num) _),
                 (hu.2.2 y hy).2, mul_zero]⟩⟩⟩ }
  have hmemLp_of_cont : ∀ {g : R3 → ℂ}, Continuous g → MemLp g 2 ν := fun {g} hg => by
    have hcb : IsCompact (Metric.closedBall (0 : R3) (2 * L)) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hcb.exists_bound_of_continuousOn hg.continuousOn
    have hsub : boxSetND b3 L ⊆ Metric.closedBall (0 : R3) (2 * L) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    have hfin : volume (boxSetND b3 L) < ⊤ := (measure_mono hsub).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hfin⟩
    refine MemLp.of_bound hg.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    exact (hM x (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq)).trans (le_max_left _ _)
  have hE1_c : Continuous (fun x : R3 => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hμ.comp (contDiff_yz2.of_le le_top)).exp).continuous
  have hA_mem : ∀ w : W, MemLp (fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * w.1 x) 2 ν :=
    fun w => hmemLp_of_cont (hE1_c.mul w.2.1.continuous)
  have hT_mem : ∀ w : W, MemLp (fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
      (ctaCarlemanOp μ τ w.1 x - star (q x) * w.1 x)) 2 ν := fun w => by
    have hP_c : Continuous (ctaCarlemanOp μ τ w.1) := by
      unfold ctaCarlemanOp ctaLaplacian
      have h00 := continuous_dirDeriv b3 0 (contDiff_dirDeriv_of_succ b3 0 w.2.1)
      have h11 := continuous_dirDeriv b3 1 (contDiff_dirDeriv_of_succ b3 1 w.2.1)
      have h22 := continuous_dirDeriv b3 2 (contDiff_dirDeriv_of_succ b3 2 w.2.1)
      have hd0 := continuous_dirDeriv b3 0 (w.2.1.of_le (by norm_num) : ContDiff ℝ 1 w.1)
      have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
      exact ((h00.add (hexp.mul (h11.add h22))).add (continuous_const.mul w.2.1.continuous)).add
        (continuous_const.mul hd0)
    exact hmemLp_of_cont (hE1_c.mul (hP_c.sub (hq_c.star.mul w.2.1.continuous)))
  let A_op : W →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun w => (hA_mem w).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hA_mem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hA_mem u).toLp _) ((hA_mem v).toLp _),
          (hA_mem u).coeFn_toLp, (hA_mem v).coeFn_toLp] with x h1 h2 h3 h4
        simp only [h1, h2, Pi.add_apply, h3, h4]
        change ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * (u.1 x + v.1 x) = _
        ring
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(hA_mem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hA_mem u).toLp _), (hA_mem u).coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        change ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * (c * u.1 x) = _
        ring }
  let T_op : W →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun w => (hT_mem w).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hT_mem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hT_mem u).toLp _) ((hT_mem v).toLp _),
          (hT_mem u).coeFn_toLp, (hT_mem v).coeFn_toLp] with x h1 h2 h3 h4
        simp only [h1, h2, Pi.add_apply, h3, h4]
        have hPadd : ctaCarlemanOp μ τ (u.1 + v.1) x =
            ctaCarlemanOp μ τ u.1 x + ctaCarlemanOp μ τ v.1 x := by
          unfold ctaCarlemanOp ctaLaplacian
          have hd : ∀ j : Fin 3, dirDeriv b3 j (u.1 + v.1) =
              fun y => dirDeriv b3 j u.1 y + dirDeriv b3 j v.1 y := fun j =>
            funext fun y => by
              change dirDeriv b3 j (fun z => u.1 z + v.1 z) y = _
              exact dirDeriv_add b3 j (u.2.1.differentiable (by norm_num) y)
                (v.2.1.differentiable (by norm_num) y)
          have hdd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (u.1 + v.1)) x =
              dirDeriv b3 j (dirDeriv b3 j u.1) x + dirDeriv b3 j (dirDeriv b3 j v.1) x :=
            fun j => by
              rw [hd j]
              exact dirDeriv_add b3 j
                ((contDiff_dirDeriv b3 j (u.2.1.of_le (by norm_num))).differentiable one_ne_zero x)
                ((contDiff_dirDeriv b3 j (v.2.1.of_le (by norm_num))).differentiable one_ne_zero x)
          rw [hdd 0, hdd 1, hdd 2, hd 0]; simp only [Pi.add_apply]; ring
        change ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
            (ctaCarlemanOp μ τ (u.1 + v.1) x - star (q x) * (u.1 x + v.1 x)) = _
        rw [hPadd]; ring
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(hT_mem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hT_mem u).toLp _), (hT_mem u).coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        have hPsmul : ctaCarlemanOp μ τ (c • u.1) x = c * ctaCarlemanOp μ τ u.1 x := by
          unfold ctaCarlemanOp ctaLaplacian
          have hd : ∀ j : Fin 3, dirDeriv b3 j (c • u.1) = fun y => c * dirDeriv b3 j u.1 y :=
            fun j => funext fun y => by
              change dirDeriv b3 j (fun z => c * u.1 z) y = _
              exact dirDeriv_const_mul b3 j c (u.2.1.differentiable (by norm_num) y)
          have hdd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (c • u.1)) x =
              c * dirDeriv b3 j (dirDeriv b3 j u.1) x := fun j => by
            rw [hd j]
            exact dirDeriv_const_mul b3 j c
              ((contDiff_dirDeriv b3 j (u.2.1.of_le (by norm_num))).differentiable one_ne_zero x)
          rw [hdd 0, hdd 1, hdd 2, hd 0]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        change ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
            (ctaCarlemanOp μ τ (c • u.1) x - star (q x) * (c * u.1 x)) = _
        rw [hPsmul]; ring }
  -- Connect Lp norm to √(∫ ‖·‖² e^{2μ})
  have hnorm_lp : ∀ {g : R3 → ℂ} (hg : MemLp g 2 ν),
      ‖hg.toLp g‖ = Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2) := fun {g} hg => by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖hg.toLp g‖ ^ 2 = ∫ x in boxSetND b3 L, ‖g x‖ ^ 2 := by
      have hre : (∫ x, inner ℂ ((hg.toLp g : R3 → ℂ) x) ((hg.toLp g : R3 → ℂ) x) ∂ν).re =
          ‖hg.toLp g‖ ^ 2 := by
        have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hg.toLp g))
        rw [L2.inner_def] at h
        change _ = (((‖hg.toLp g‖ : ℝ) : ℂ) ^ 2).re at h
        rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h
      rw [← hre]
      have hint : Integrable (fun x => inner ℂ ((hg.toLp g : R3 → ℂ) x) ((hg.toLp g : R3 → ℂ) x))
          ν := L2.integrable_inner _ _
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, Complex.sq_norm, Complex.normSq_apply]
      simp
    rw [hsq]
  have hest : ∀ w : W, ‖A_op w‖ ≤ (L / (2 * |τ|)) * ‖T_op w‖ := fun w => by
    dsimp only [A_op, T_op, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hnorm_lp (hA_mem w), hnorm_lp (hT_mem w)]
    have h1 : (∫ x in boxSetND b3 L, ‖((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * w.1 x‖ ^ 2) =
        ∫ x in boxSetND b3 L, ‖w.1 x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          show Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
        ring
    have h2 : (∫ x in boxSetND b3 L,
          ‖((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
            (ctaCarlemanOp μ τ w.1 x - star (q x) * w.1 x)‖ ^ 2) =
        ∫ x in boxSetND b3 L,
          ‖ctaCarlemanOp μ τ w.1 x - star (q x) * w.1 x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          show Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
        ring
    rw [h1, h2]
    exact cta_carleman_potential_L2_est_3D hL hMq hμ hq_c.star
      (fun x hx => by change ‖star (q x)‖ ≤ M_q; rw [norm_star]; exact hq_bd x hx)
      hτ hτ_big w.2.1 w.2.2
  obtain ⟨r, hr_bd, hr_eq⟩ :=
    hilbert_carleman_weak_sol_exists T_op A_op (by positivity : 0 ≤ L / (2 * |τ|)) hest f
  refine ⟨r, hr_bd, fun w hw hbdry => ?_⟩
  let wW : W := ⟨w, hw, hbdry⟩
  have hpair := hr_eq wW
  rw [L2.inner_def, L2.inner_def] at hpair
  have hlhs : ∫ x, inner ℂ ((r : R3 → ℂ) x) ((T_op wW : R3 → ℂ) x) ∂ν =
      ∫ x in boxSetND b3 L, star ((r : R3 → ℂ) x) *
        (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * (ctaCarlemanOp μ τ w x - star (q x) * w x)) := by
    refine integral_congr_ae ?_
    filter_upwards [(hT_mem wW).coeFn_toLp] with x hx
    change inner ℂ ((r : R3 → ℂ) x) (((hT_mem wW).toLp _ : R3 → ℂ) x) = _
    rw [hx, RCLike.inner_apply, ← Complex.star_def]; dsimp only [wW]; ring
  have hrhs : ∫ x, inner ℂ ((f : R3 → ℂ) x) ((A_op wW : R3 → ℂ) x) ∂ν =
      ∫ x in boxSetND b3 L, star ((f : R3 → ℂ) x) *
        (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [(hA_mem wW).coeFn_toLp] with x hx
    change inner ℂ ((f : R3 → ℂ) x) (((hA_mem wW).toLp _ : R3 → ℂ) x) = _
    rw [hx, RCLike.inner_apply, ← Complex.star_def]; dsimp only [wW]; ring
  rw [← hlhs, ← hrhs]; exact hpair

end CurvedCarlemanAndWeakCGO

/-! ## Section 3: Curved Jacobi/Riccati Gaussian beam quasimodes & attenuated X-ray limit -/

section CurvedGaussianBeams

/-- **Complex Jacobi ODE Wronskian Conservation (`y'' + K y = 0`):**
for any `C²` complex solution `y` of `y''(t) + K(t) y(t) = 0` (real curvature `K : ℝ → ℝ`) with
initial data `y(0) = 1` and `y'(0) = i`, the imaginary Wronskian `(y'(t) * star (y(t))).im` is
identically `1` for ALL `t ∈ ℝ`. -/
theorem jacobi_wronskian_eq_one {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (t : ℝ) :
    (deriv y t * star (y t)).im = 1 := by
  have hy' : ContDiff ℝ 1 (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) y from hy)).2.2
  let W : ℝ → ℝ := fun s => (deriv y s * star (y s)).im
  have hW_deriv : ∀ s : ℝ, HasDerivAt W 0 s := fun s => by
    have hd1 : HasDerivAt y (deriv y s) s :=
      (hy.differentiable (by norm_num) s).hasDerivAt
    have hd2 : HasDerivAt (deriv y) (deriv (deriv y) s) s :=
      (hy'.differentiable one_ne_zero s).hasDerivAt
    have hstar : HasDerivAt (fun u => star (y u)) (star (deriv y s)) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd1
    have hprod : HasDerivAt (fun u => deriv y u * star (y u))
        (deriv (deriv y) s * star (y s) + deriv y s * star (deriv y s)) s :=
      hd2.mul hstar
    have him : HasDerivAt W
        (deriv (deriv y) s * star (y s) + deriv y s * star (deriv y s)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hprod
    have hval0 : (deriv (deriv y) s * star (y s) + deriv y s * star (deriv y s)).im = 0 := by
      have hdd : deriv (deriv y) s = -(((K s : ℝ) : ℂ) * y s) := eq_neg_of_add_eq_zero_left (hode s)
      rw [hdd]
      simp only [Complex.add_im, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rwa [hval0] at him
  have hconst : W t = W 0 := is_const_of_deriv_eq_zero (fun s => (hW_deriv s).differentiableAt)
    (fun s => (hW_deriv s).deriv) t 0
  rw [show (deriv y t * star (y t)).im = W t from rfl, hconst]
  simp [W, hy0, hdy0]

/-- Global non-vanishing of the complex Jacobi solution `y(t) ≠ 0` (prevents conjugate points!). -/
theorem jacobi_ne_zero {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (t : ℝ) :
    y t ≠ 0 := fun h0 => by
  have hw := jacobi_wronskian_eq_one hy hode hy0 hdy0 t
  rw [h0, star_zero, mul_zero, Complex.zero_im] at hw
  exact zero_ne_one hw

/-- **Strict Positivity of the Riccati Imaginary Part `Im(H(t)) = 1 / ‖y(t)‖² > 0`:**
ensures Gaussian transverse decay `exp(-τ Im(H(t)) s²)` along the ENTIRE geodesic! -/
theorem riccati_im_eq_inv_norm_sq {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (t : ℝ) :
    (deriv y t / y t).im = (‖y t‖ ^ 2)⁻¹ ∧ 0 < (deriv y t / y t).im := by
  have hne := jacobi_ne_zero hy hode hy0 hdy0 t
  have hw := jacobi_wronskian_eq_one hy hode hy0 hdy0 t
  have hdiv : (deriv y t / y t).im = (deriv y t * star (y t)).im / ‖y t‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← mul_assoc,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [div_eq_mul_inv]
  rw [hdiv, hw, one_div]
  exact ⟨rfl, inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩

/-- **Exact Riccati ODE (`H' + H² + K = 0`):**
for `H(t) := y'(t) / y(t)` from the complex Jacobi solution `y'' + K y = 0`,
`H` is `C¹` and solves `H'(t) + H(t)² + K(t) = 0` for all `t ∈ ℝ`. -/
theorem riccati_ode_of_jacobi {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (t : ℝ) :
    HasDerivAt (fun s => deriv y s / y s)
      (-((deriv y t / y t) ^ 2 + ((K t : ℝ) : ℂ))) t := by
  have hy' : ContDiff ℝ 1 (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) y from hy)).2.2
  have hne := jacobi_ne_zero hy hode hy0 hdy0 t
  have hd1 : HasDerivAt y (deriv y t) t := (hy.differentiable (by norm_num) t).hasDerivAt
  have hd2 : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    (hy'.differentiable one_ne_zero t).hasDerivAt
  have hq := hd2.div hd1 hne
  refine hq.congr_deriv ?_
  have hdd : deriv (deriv y) t = -(((K t : ℝ) : ℂ) * y t) := eq_neg_of_add_eq_zero_left (hode t)
  rw [hdd]; field_simp [hne]; ring

/-- Constructive Gaussian beam transport amplitude
`a_λ(t) = exp(-λ t - (1/2) ∫_0^t H(s) ds)` solving `2 a_λ' + (H + 2 λ) a_λ = 0`. -/
noncomputable def gbAmp (H : ℝ → ℂ) (lam : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (((-(lam * t) : ℝ) : ℂ) - (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..t, H s)

/-- Exact transport ODE `2 a_λ'(t) + (H(t) + 2 λ) a_λ(t) = 0` for `gbAmp`. -/
theorem gbAmp_hasDerivAt {H : ℝ → ℂ} (hH : Continuous H) (lam t : ℝ) :
    HasDerivAt (gbAmp H lam) (-((1 / 2 : ℂ) * H t + ((lam : ℝ) : ℂ)) * gbAmp H lam t) t := by
  have hint : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, H s) (H t) t :=
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt
  have hlin : HasDerivAt (fun u : ℝ => ((-(lam * u) : ℝ) : ℂ)) (-((lam : ℝ) : ℂ)) t := by
    have hr : HasDerivAt (fun u : ℝ => -(lam * u)) (-lam) t := by
      have h1 : HasDerivAt (fun u : ℝ => lam * u) lam t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul lam
      exact h1.neg
    have h2 : HasDerivAt (fun u : ℝ => ((-(lam * u) : ℝ) : ℂ)) ((-lam : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    simpa only [Complex.ofReal_neg] using h2
  have hexp : HasDerivAt (gbAmp H lam)
      (gbAmp H lam t * (-((lam : ℝ) : ℂ) - (1 / 2 : ℂ) * H t)) t :=
    (hlin.sub (hint.const_mul (1 / 2 : ℂ))).cexp
  exact hexp.congr_deriv (by ring)

/-- **Exact Transport Amplitude Norm-Squared Identity (`|a_λ(t)|² = e^{-2 λ t} √(Im H(t))`):**
the constructive amplitude `gbAmp (y'/y) lam` satisfies `‖a_λ(t)‖² = e^{-2 λ t} / ‖y(t)‖`
and `gbAmp (y'/y) lam t * star (gbAmp (y'/y) 0 t) = e^{-λ t} √(Im H(t))` identically! -/
theorem gbAmp_norm_sq_eq {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (lam t : ℝ) :
    ‖gbAmp (fun s => deriv y s / y s) lam t‖ ^ 2 =
      Real.exp (-2 * lam * t) * Real.sqrt (deriv y t / y t).im ∧
    gbAmp (fun s => deriv y s / y s) lam t *
        star (gbAmp (fun s => deriv y s / y s) 0 t) =
      ((Real.exp (-lam * t) * Real.sqrt (deriv y t / y t).im : ℝ) : ℂ) := by
  let H : ℝ → ℂ := fun s => deriv y s / y s
  have hne : ∀ s, y s ≠ 0 := jacobi_ne_zero hy hode hy0 hdy0
  have hy' : ContDiff ℝ 1 (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) y from hy)).2.2
  have hH_cont : Continuous H := hy'.continuous.div hy.continuous hne
  -- Key ODE: d/ds (e^{2 λ s} ‖y s‖ ‖a_λ s‖²) = 0!
  let F : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * ‖y s‖ * ‖gbAmp H lam s‖ ^ 2
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
    have ha := gbAmp_hasDerivAt hH_cont lam s
    have hna2 : HasDerivAt (fun u => ‖gbAmp H lam u‖ ^ 2)
        (-(2 * lam + (H s).re) * ‖gbAmp H lam s‖ ^ 2) s := by
      have hsq : (fun u => ‖gbAmp H lam u‖ ^ 2) =
          fun u => (gbAmp H lam u).re ^ 2 + (gbAmp H lam u).im ^ 2 := funext fun u => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      have hre : HasDerivAt (fun u => (gbAmp H lam u).re)
          ((-((1 / 2 : ℂ) * H s + ((lam : ℝ) : ℂ)) * gbAmp H lam s).re) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ha
      have him : HasDerivAt (fun u => (gbAmp H lam u).im)
          ((-((1 / 2 : ℂ) * H s + ((lam : ℝ) : ℂ)) * gbAmp H lam s).im) s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ha
      refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      ring
    have hny2 : HasDerivAt (fun u => ‖y u‖ ^ 2) (2 * (H s).re * ‖y s‖ ^ 2) s := by
      have hsq : (fun u => ‖y u‖ ^ 2) = fun u => (y u).re ^ 2 + (y u).im ^ 2 := funext fun u => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      have hy_d : HasDerivAt y (deriv y s) s := (hy.differentiable (by norm_num) s).hasDerivAt
      have hre : HasDerivAt (fun u => (y u).re) (deriv y s).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hy_d
      have him : HasDerivAt (fun u => (y u).im) (deriv y s).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hy_d
      refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
      have hdy : deriv y s = H s * y s := (div_mul_cancel₀ _ (hne s)).symm
      rw [hdy, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im]; ring
    have hny : HasDerivAt (fun u => ‖y u‖) ((H s).re * ‖y s‖) s := by
      have hfn : (fun u => ‖y u‖) = fun u => Real.sqrt (‖y u‖ ^ 2) :=
        funext fun u => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hfn]
      have hpos : ‖y s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s))
      refine (hny2.sqrt hpos).congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg _)]
      have hnn : ‖y s‖ ≠ 0 := norm_ne_zero_iff.mpr (hne s)
      field_simp [hnn]
    have hexp : HasDerivAt (fun u => Real.exp (2 * lam * u))
        (2 * lam * Real.exp (2 * lam * s)) s := by
      have hl : HasDerivAt (fun u => 2 * lam * u) (2 * lam) s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul (2 * lam)
      simpa [mul_comm] using hl.exp
    refine ((hexp.mul hny).mul hna2).congr_deriv ?_
    dsimp only [Pi.mul_apply]; ring
  have hF_const : F t = F 0 := is_const_of_deriv_eq_zero
    (fun s => (hF_deriv s).differentiableAt) (fun s => (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 1 := by
    simp [F, hy0, gbAmp, intervalIntegral.integral_same]
  rw [hF0] at hF_const
  have him_eq : Real.sqrt (H t).im = ‖y t‖⁻¹ := by
    rw [(riccati_im_eq_inv_norm_sq hy hode hy0 hdy0 t).1, Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm_sq : ‖gbAmp H lam t‖ ^ 2 = Real.exp (-2 * lam * t) * Real.sqrt (H t).im := by
    rw [him_eq]
    have h1 : Real.exp (2 * lam * t) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : ‖y t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t)
    have h3 : Real.exp (-2 * lam * t) = (Real.exp (2 * lam * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3]
    dsimp only [F] at hF_const
    calc ‖gbAmp H lam t‖ ^ 2
        = (Real.exp (2 * lam * t))⁻¹ * ‖y t‖⁻¹ *
            (Real.exp (2 * lam * t) * ‖y t‖ * ‖gbAmp H lam t‖ ^ 2) := by
          field_simp [h1, h2]
      _ = (Real.exp (2 * lam * t))⁻¹ * ‖y t‖⁻¹ * 1 := by rw [hF_const]
      _ = (Real.exp (2 * lam * t))⁻¹ * ‖y t‖⁻¹ := mul_one _
  refine ⟨hnorm_sq, ?_⟩
  -- For lam = 0: ‖gbAmp H 0 t‖² = √(Im H t) and gbAmp H lam t = e^{-λ t} * gbAmp H 0 t!
  have h0_eq : gbAmp H lam t = ((Real.exp (-lam * t) : ℝ) : ℂ) * gbAmp H 0 t := by
    unfold gbAmp; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have h0_sq : ‖gbAmp H 0 t‖ ^ 2 = Real.sqrt (H t).im := by
    rw [h0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, show Real.exp (-lam * t) ^ 2 = Real.exp (-2 * lam * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring] at hnorm_sq
    exact mul_left_cancel₀ (Real.exp_pos _).ne' hnorm_sq
  have hprod_eq : gbAmp H lam t * star (gbAmp H 0 t) =
      ((Real.exp (-lam * t) : ℝ) : ℂ) * (gbAmp H 0 t * star (gbAmp H 0 t)) := by
    rw [h0_eq, mul_assoc]
  rw [hprod_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h0_sq,
    ← Complex.ofReal_mul]

/-- **Exact Curved Gaussian Beam Cross-Section Cancellation:**
for every `τ > 0`, `λ ∈ ℝ`, and `t ∈ ℝ`, integrating the transverse Gaussian beam product over
`s ∈ ℝ` cancels the Jacobi amplitude `|y(t)|^{-1}` against `√(π / Im H(t)) = √π |y(t)|`, yielding
the EXACT attenuated X-ray weight `√π · e^{-λ t}`! -/
theorem gaussian_beam_cross_section_cancel {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) {τ : ℝ} (hτ : 0 < τ) (lam t : ℝ) :
    ((Real.sqrt τ : ℝ) : ℂ) *
        ∫ s : ℝ, gbAmp (fun u => deriv y u / y u) lam t *
            star (gbAmp (fun u => deriv y u / y u) 0 t) *
            ((Real.exp (-(τ * (deriv y t / y t).im * s ^ 2)) : ℝ) : ℂ) =
      ((Real.sqrt Real.pi * Real.exp (-lam * t) : ℝ) : ℂ) := by
  have hprod := (gbAmp_norm_sq_eq hy hode hy0 hdy0 lam t).2
  have him_pos : 0 < (deriv y t / y t).im := (riccati_im_eq_inv_norm_sq hy hode hy0 hdy0 t).2
  simp_rw [hprod]
  rw [integral_const_mul]
  have hint_r : ∫ s : ℝ, ((Real.exp (-(τ * (deriv y t / y t).im * s ^ 2)) : ℝ) : ℂ) =
      ((∫ s : ℝ, Real.exp (-(τ * (deriv y t / y t).im) * s ^ 2) : ℝ) : ℂ) := by
    have hfun : (fun s : ℝ => ((Real.exp (-(τ * (deriv y t / y t).im * s ^ 2)) : ℝ) : ℂ)) =
        fun s => Complex.ofRealCLM (Real.exp (-(τ * (deriv y t / y t).im) * s ^ 2)) := by
      funext s; simp only [Complex.ofRealCLM_apply]; congr 2; ring
    rw [hfun]
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (integrable_exp_neg_mul_sq (mul_pos hτ him_pos))
  rw [hint_r, integral_gaussian (τ * (deriv y t / y t).im)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hτ.le]
  have h1 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have h2 : Real.sqrt (deriv y t / y t).im ≠ 0 := (Real.sqrt_pos.mpr him_pos).ne'
  field_simp [h1, h2]

/-- Exact Gaussian even-moment scaling bound: for `c > 0`, `τ > 0`, and any `k : ℕ`,
`∫_ℝ s^{2k} exp(-2 c τ s²) ds ≤ (k! / (2 c)^k) · √(π / (2 c τ)) · τ^{-k}`. -/
lemma gaussian_even_moment_bound {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (k : ℕ) :
    ∫ s : ℝ, s ^ (2 * k) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
      ((Nat.factorial k : ℝ) / (c ^ k)) * Real.sqrt (Real.pi / (c * τ)) * τ ^ (-(k : ℤ)) := by
  -- Elementary bound: u^k e^{-u} ≤ k! (from Taylor series of e^u ≥ u^k / k!)
  have hpt : ∀ s : ℝ, s ^ (2 * k) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
      ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2) := fun s => by
    have hu_nn : 0 ≤ c * τ * s ^ 2 := by positivity
    have hpow_exp : (c * τ * s ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * τ * s ^ 2) :=
      Real.pow_div_factorial_le_exp (c * τ * s ^ 2) hu_nn k
    have hmul : (c * τ * s ^ 2) ^ k * Real.exp (-(c * τ * s ^ 2)) ≤ (Nat.factorial k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_exp (Real.exp_pos (-(c * τ * s ^ 2))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), one_mul] at h1
      exact h1
    have hsplit : Real.exp (-(2 * c * τ) * s ^ 2) =
        Real.exp (-(c * τ * s ^ 2)) * Real.exp (-(c * τ) * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2k : (c * τ * s ^ 2) ^ k = (c * τ) ^ k * s ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 k]
    rw [hsplit]
    have hpos_k : 0 < (c * τ) ^ k := pow_pos (mul_pos hc hτ) k
    have hle1 : s ^ (2 * k) * Real.exp (-(c * τ * s ^ 2)) ≤
        (Nat.factorial k : ℝ) / (c * τ) ^ k := by
      rw [le_div_iff₀ hpos_k, mul_comm, ← mul_assoc, ← hs2k]; exact hmul
    calc s ^ (2 * k) * (Real.exp (-(c * τ * s ^ 2)) * Real.exp (-(c * τ) * s ^ 2))
        = (s ^ (2 * k) * Real.exp (-(c * τ * s ^ 2))) * Real.exp (-(c * τ) * s ^ 2) := by ring
      _ ≤ ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
  have hint_rhs : Integrable (fun s : ℝ =>
      ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (mul_pos hc hτ)).const_mul _
  have hint_lhs : Integrable (fun s : ℝ => s ^ (2 * k) * Real.exp (-(2 * c * τ) * s ^ 2)) volume :=
    hint_rhs.mono' ((continuous_pow (2 * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (even_two_mul k |>.pow_nonneg s)
          (Real.exp_pos _).le)]
        exact hpt s)
  calc ∫ s : ℝ, s ^ (2 * k) * Real.exp (-(2 * c * τ) * s ^ 2)
      ≤ ∫ s : ℝ, ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.sqrt (Real.pi / (c * τ)) := by
        rw [integral_const_mul, integral_gaussian (c * τ)]
    _ = ((Nat.factorial k : ℝ) / (c ^ k)) * Real.sqrt (Real.pi / (c * τ)) * τ ^ (-(k : ℤ)) := by
        rw [mul_pow, _root_.zpow_neg, zpow_natCast]
        have hc0 : c ^ k ≠ 0 := (pow_pos hc k).ne'
        have hτ0 : τ ^ k ≠ 0 := (pow_pos hτ k).ne'
        field_simp [hc0, hτ0]

/-- **Curved Fermi-Coordinate Gaussian Beam `O(τ^{1/2})` `L²` Residual Bound:**
if a Gaussian-beam residual `R_τ(t, s)` along a geodesic `t ∈ [a, b]` has pointwise bound
`‖R_τ(t, s)‖ ≤ τ^{1/4} (M₂ τ² |s|³ + M₁ τ |s| + M₀) exp(-c τ s²)` (the exact Fermi-coordinate
eikonal + transport cancellation from `H' + H² + K = 0` and `2 a' + (H + 2 λ) a = 0`!), then
for all `τ ≥ 1`, its curved `L²` norm satisfies `√(∫_a^b ∫_ℝ ‖R_τ(t, s)‖² ds dt) ≤ C · τ^{1/2}`,
so the Carleman remainder `‖r_τ‖_{L²} ≤ (L / (2 τ)) ‖R_τ‖_{L²} = O(τ^{-1/2}) → 0`! -/
theorem fermi_gaussian_beam_L2_residual {a b c M₂ M₁ M₀ : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (_hM₂ : 0 ≤ M₂) (_hM₁ : 0 ≤ M₁) (_hM₀ : 0 ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, 1 ≤ τ → ∀ (R : ℝ → ℝ → ℂ),
      (∀ t ∈ Set.Icc a b, Continuous (fun s => R t s)) →
      (∀ t ∈ Set.Icc a b, ∀ s : ℝ,
        ‖R t s‖ ≤ τ ^ (1 / 4 : ℝ) * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) *
          Real.exp (-c * τ * s ^ 2)) →
      (∀ t ∈ Set.Icc a b,
        ∫ s : ℝ, ‖R t s‖ ^ 2 ≤
          ((3 * M₂ ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
            Real.sqrt (Real.pi / c)) * τ) ∧
      Real.sqrt ((b - a) * (((3 * M₂ ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
        Real.sqrt (Real.pi / c)) * τ)) ≤ C * Real.sqrt τ := by
  set K₀ : ℝ := (3 * M₂ ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
    Real.sqrt (Real.pi / c)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  refine ⟨Real.sqrt ((b - a) * K₀), Real.sqrt_nonneg _, fun {τ} hτ1 R hRc hRbd => ?_⟩
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hslice : ∀ t ∈ Set.Icc a b, ∫ s : ℝ, ‖R t s‖ ^ 2 ≤ K₀ * τ := fun t ht => by
    have hpt : ∀ s : ℝ, ‖R t s‖ ^ 2 ≤
        (3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ)) * (s ^ (2 * 3) * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ)) * (s ^ (2 * 1) * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ)) * (s ^ (2 * 0) * Real.exp (-(2 * c * τ) * s ^ 2)) :=
      fun s => by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hRbd t ht s) 2
        have hsq3 : (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) ^ 2 ≤
            3 * (M₂ * τ ^ 2 * |s| ^ 3) ^ 2 + 3 * (M₁ * τ * |s|) ^ 2 + 3 * M₀ ^ 2 := by
          nlinarith [sq_nonneg (M₂ * τ ^ 2 * |s| ^ 3 - M₁ * τ * |s|),
            sq_nonneg (M₁ * τ * |s| - M₀), sq_nonneg (M₀ - M₂ * τ ^ 2 * |s| ^ 3)]
        have hτ14 : (τ ^ (1 / 4 : ℝ)) ^ 2 = τ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le]; norm_num
        have hexp2 : (Real.exp (-c * τ * s ^ 2)) ^ 2 = Real.exp (-(2 * c * τ) * s ^ 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hs6 : (|s| ^ 3) ^ 2 = s ^ (2 * 3) := by
          rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
        have hs2 : |s| ^ 2 = s ^ (2 * 1) := by rw [sq_abs]
        have hτ92 : τ ^ (1 / 2 : ℝ) * τ ^ 4 = τ ^ (9 / 2 : ℝ) := by
          rw [← Real.rpow_natCast τ 4, ← Real.rpow_add hτ]; norm_num
        have hτ52 : τ ^ (1 / 2 : ℝ) * τ ^ 2 = τ ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ]; norm_num
        calc ‖R t s‖ ^ 2
            ≤ (τ ^ (1 / 4 : ℝ)) ^ 2 * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) ^ 2 *
                (Real.exp (-c * τ * s ^ 2)) ^ 2 := by
              simpa [mul_pow] using h1
          _ ≤ τ ^ (1 / 2 : ℝ) *
                (3 * (M₂ * τ ^ 2 * |s| ^ 3) ^ 2 + 3 * (M₁ * τ * |s|) ^ 2 + 3 * M₀ ^ 2) *
                Real.exp (-(2 * c * τ) * s ^ 2) := by
              rw [hτ14, hexp2]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq3 (by positivity)) (Real.exp_pos _).le
          _ = 3 * M₂ ^ 2 * (τ ^ (1 / 2 : ℝ) * τ ^ 4) * ((|s| ^ 3) ^ 2 *
                Real.exp (-(2 * c * τ) * s ^ 2)) +
              3 * M₁ ^ 2 * (τ ^ (1 / 2 : ℝ) * τ ^ 2) * (|s| ^ 2 *
                Real.exp (-(2 * c * τ) * s ^ 2)) +
              3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ) * (1 * Real.exp (-(2 * c * τ) * s ^ 2)) := by ring
          _ = _ := by
              rw [hτ92, hτ52, hs6, hs2, show 2 * 0 = 0 by norm_num, pow_zero]
    have hmom_int : ∀ k : ℕ,
        Integrable (fun s : ℝ => s ^ (2 * k) * Real.exp (-(2 * c * τ) * s ^ 2)) volume :=
      fun k => by
        have hu : Integrable (fun s : ℝ =>
            ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (mul_pos hc hτ)).const_mul _
        refine hu.mono' ((continuous_pow (2 * k)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
          (Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (even_two_mul k |>.pow_nonneg s)
          (Real.exp_pos _).le)]
        have hpow_exp := Real.pow_div_factorial_le_exp (c * τ * s ^ 2) (by positivity) k
        have hmul : (c * τ * s ^ 2) ^ k * Real.exp (-(c * τ * s ^ 2)) ≤ (Nat.factorial k : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hpow_exp (Real.exp_pos (-(c * τ * s ^ 2))).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div,
            div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), one_mul] at h1
          exact h1
        have hsplit : Real.exp (-(2 * c * τ) * s ^ 2) =
            Real.exp (-(c * τ * s ^ 2)) * Real.exp (-(c * τ) * s ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hs2k : (c * τ * s ^ 2) ^ k = (c * τ) ^ k * s ^ (2 * k) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 k]
        rw [hsplit]
        have hle1 : s ^ (2 * k) * Real.exp (-(c * τ * s ^ 2)) ≤
            (Nat.factorial k : ℝ) / (c * τ) ^ k := by
          rw [le_div_iff₀ (pow_pos (mul_pos hc hτ) k), mul_comm, ← mul_assoc, ← hs2k]; exact hmul
        calc s ^ (2 * k) * (Real.exp (-(c * τ * s ^ 2)) * Real.exp (-(c * τ) * s ^ 2))
            = (s ^ (2 * k) * Real.exp (-(c * τ * s ^ 2))) * Real.exp (-(c * τ) * s ^ 2) := by ring
          _ ≤ ((Nat.factorial k : ℝ) / (c * τ) ^ k) * Real.exp (-(c * τ) * s ^ 2) :=
              mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    have hi3 := (hmom_int 3).const_mul (3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ))
    have hi1 := (hmom_int 1).const_mul (3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ))
    have hi0 := (hmom_int 0).const_mul (3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ))
    have hi31 : Integrable (fun s : ℝ =>
        (3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ)) * (s ^ (2 * 3) * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ)) * (s ^ (2 * 1) * Real.exp (-(2 * c * τ) * s ^ 2)))
        volume := hi3.add hi1
    have hi310 : Integrable (fun s : ℝ =>
        (3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ)) * (s ^ (2 * 3) * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ)) * (s ^ (2 * 1) * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ)) * (s ^ (2 * 0) * Real.exp (-(2 * c * τ) * s ^ 2)))
        volume := hi31.add hi0
    have hi_lhs : Integrable (fun s : ℝ => ‖R t s‖ ^ 2) volume :=
      hi310.mono' ((hRc t ht).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt s)
    have hmono := integral_mono hi_lhs hi310 hpt
    rw [integral_add hi31 hi0, integral_add hi3 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hm3 := gaussian_even_moment_bound hc hτ 3
    have hm1 := gaussian_even_moment_bound hc hτ 1
    have hm0 := gaussian_even_moment_bound hc hτ 0
    have hsr_split :
        Real.sqrt (Real.pi / (c * τ)) = Real.sqrt (Real.pi / c) * τ ^ (-(1 / 2 : ℝ)) := by
      rw [show Real.pi / (c * τ) = (Real.pi / c) / τ by ring, Real.sqrt_div (by positivity),
        div_eq_mul_inv, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
    have ht3 : τ ^ (9 / 2 : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(3 : ℤ))) = τ := by
      rw [show (-(3 : ℤ) : ℤ) = (-(3 : ℤ)) from rfl, ← Real.rpow_intCast τ (-3),
        ← Real.rpow_add hτ, ← Real.rpow_add hτ]; norm_num
    have ht1 : τ ^ (5 / 2 : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 : ℤ))) = τ := by
      rw [← Real.rpow_intCast τ (-1), ← Real.rpow_add hτ, ← Real.rpow_add hτ]; norm_num
    have ht0 : τ ^ (1 / 2 : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(0 : ℤ))) = 1 := by
      rw [show (-(0 : ℤ)) = 0 from rfl, zpow_zero, mul_one, ← Real.rpow_add hτ]
      norm_num
    have hle3 : 3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ) *
        ∫ s : ℝ, s ^ (2 * 3) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
        3 * M₂ ^ 2 * (6 / c ^ 3) * Real.sqrt (Real.pi / c) * τ := by
      refine (mul_le_mul_of_nonneg_left hm3 (by positivity)).trans_eq ?_
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hsr_split, hf3]
      calc 3 * M₂ ^ 2 * τ ^ (9 / 2 : ℝ) *
            ((6 / c ^ 3) * (Real.sqrt (Real.pi / c) * τ ^ (-(1 / 2 : ℝ))) * τ ^ (-(3 : ℤ)))
          = 3 * M₂ ^ 2 * (6 / c ^ 3) * Real.sqrt (Real.pi / c) *
              (τ ^ (9 / 2 : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(3 : ℤ)))) := by ring
        _ = _ := by rw [ht3]
    have hle1 : 3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ) *
        ∫ s : ℝ, s ^ (2 * 1) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
        3 * M₁ ^ 2 * (1 / c) * Real.sqrt (Real.pi / c) * τ := by
      refine (mul_le_mul_of_nonneg_left hm1 (by positivity)).trans_eq ?_
      have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
      rw [hsr_split, hf1, pow_one]
      calc 3 * M₁ ^ 2 * τ ^ (5 / 2 : ℝ) *
            ((1 / c) * (Real.sqrt (Real.pi / c) * τ ^ (-(1 / 2 : ℝ))) * τ ^ (-(1 : ℤ)))
          = 3 * M₁ ^ 2 * (1 / c) * Real.sqrt (Real.pi / c) *
              (τ ^ (5 / 2 : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 : ℤ)))) := by ring
        _ = _ := by rw [ht1]
    have hle0 : 3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ) *
        ∫ s : ℝ, s ^ (2 * 0) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
        3 * M₀ ^ 2 * Real.sqrt (Real.pi / c) * τ := by
      have hm0' : ∫ s : ℝ, s ^ (2 * 0) * Real.exp (-(2 * c * τ) * s ^ 2) ≤
          Real.sqrt (Real.pi / (c * τ)) := by
        simpa [Nat.factorial_zero] using hm0
      have h0_eq : 3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ) * Real.sqrt (Real.pi / (c * τ)) =
          3 * M₀ ^ 2 * Real.sqrt (Real.pi / c) * 1 := by
        rw [hsr_split]
        have hhalf0 : τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hτ]; norm_num
        calc 3 * M₀ ^ 2 * τ ^ (1 / 2 : ℝ) * (Real.sqrt (Real.pi / c) * τ ^ (-(1 / 2 : ℝ)))
            = 3 * M₀ ^ 2 * Real.sqrt (Real.pi / c) * (τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))) := by
                ring
          _ = 3 * M₀ ^ 2 * Real.sqrt (Real.pi / c) * 1 := by rw [hhalf0]
      refine (mul_le_mul_of_nonneg_left hm0' (by positivity)).trans ?_
      rw [h0_eq]
      exact mul_le_mul_of_nonneg_left hτ1 (by positivity)
    have hsum : 3 * M₂ ^ 2 * (6 / c ^ 3) * Real.sqrt (Real.pi / c) * τ +
        3 * M₁ ^ 2 * (1 / c) * Real.sqrt (Real.pi / c) * τ +
        3 * M₀ ^ 2 * Real.sqrt (Real.pi / c) * τ = K₀ * τ := by dsimp only [K₀]; ring
    linarith
  refine ⟨hslice, ?_⟩
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hab) hK₀_nn)]

/-- **DKSU Curved CGO Pair → Attenuated Geodesic X-Ray Limit (`τ → ∞`):**
if a sequence of curved CGO solutions `w₁(τ) = e^{τ x₀}(b₁(τ) + r₁(τ))` and
`w₂(τ) = e^{-τ x₀}(b₂(τ) + r₂(τ))` satisfies the vanishing Alessandrini pairing
`∫_{Q_L} dq · w₁(τ) · w₂(τ) · e^{2μ} = 0` for all large `τ`, while `‖b_j(τ)‖_{L²(dV_g)} ≤ B`,
`‖r_j(τ)‖_{L²(dV_g)} ≤ C_r τ^{-1/2}`, and the leading Gaussian-beam product converges to
`√π · I`, then `I = 0` identically! -/
theorem dksu_cgo_pair_to_attenuated_xray_limit {L M_q B C_r : ℝ}
    (hMq : 0 ≤ M_q) (hB : 0 ≤ B) (hCr : 0 ≤ C_r)
    {μ : R2 → ℝ} {dq : R3 → ℂ} (hdq_c : Continuous dq)
    (hdq_bd : ∀ x ∈ boxSetND b3 L, ‖dq x‖ ≤ M_q)
    {b₁ b₂ r₁ r₂ : ℝ → R3 → ℂ}
    (hb₁_c : ∀ τ, Continuous (b₁ τ)) (hb₂_c : ∀ τ, Continuous (b₂ τ))
    (hr₁_c : ∀ τ, Continuous (r₁ τ)) (hr₂_c : ∀ τ, Continuous (r₂ τ))
    (hμ_c : Continuous μ)
    (hL : 0 < L)
    (hpair0 : ∀ τ ≥ 1,
      ∫ x in boxSetND b3 L,
        dq x * (b₁ τ x + r₁ τ x) * (b₂ τ x + r₂ τ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0)
    (hb₁_bd : ∀ τ ≥ 1,
      Real.sqrt (∫ x in boxSetND b3 L, ‖b₁ τ x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B)
    (hb₂_bd : ∀ τ ≥ 1,
      Real.sqrt (∫ x in boxSetND b3 L, ‖b₂ τ x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B)
    (hr₁_bd : ∀ τ ≥ 1,
      Real.sqrt (∫ x in boxSetND b3 L, ‖r₁ τ x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
        C_r / Real.sqrt τ)
    (hr₂_bd : ∀ τ ≥ 1,
      Real.sqrt (∫ x in boxSetND b3 L, ‖r₂ τ x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
        C_r / Real.sqrt τ)
    {I_val : ℂ}
    (hlead_lim : Tendsto (fun τ : ℝ =>
        ∫ x in boxSetND b3 L,
          dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (((Real.sqrt Real.pi : ℝ) : ℂ) * I_val))) :
    I_val = 0 := by
  have hE1_c : Continuous (fun x : R3 => Real.exp (μ (yz2 x))) :=
    Real.continuous_exp.comp (hμ_c.comp contDiff_yz2.continuous)
  have hE2_c : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ_c.comp contDiff_yz2.continuous))
  -- Cauchy-Schwarz bound: ‖∫ dq * f * g * e^{2μ}‖ ≤ M_q * ‖f‖_{dV} * ‖g‖_{dV}
  have hcs_pair : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g →
      ‖∫ x in boxSetND b3 L, dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
        M_q * Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) *
          Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) :=
    fun {f g} hf hg => by
      let nf : R3 → ℝ := fun x => ‖f x‖ * Real.exp (μ (yz2 x))
      let ng : R3 → ℝ := fun x => ‖g x‖ * Real.exp (μ (yz2 x))
      have hnf_c : Continuous nf := hf.norm.mul hE1_c
      have hng_c : Continuous ng := hg.norm.mul hE1_c
      have hcs := sq_integral_mul_le_boxSetND b3 L hnf_c hng_c
      have hnf2 : ∫ x in boxSetND b3 L, nf x ^ 2 =
          ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          dsimp only [nf]; rw [mul_pow, show Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
      have hng2 : ∫ x in boxSetND b3 L, ng x ^ 2 =
          ∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          dsimp only [ng]; rw [mul_pow, show Real.exp (μ (yz2 x)) ^ 2 = Real.exp (2 * μ (yz2 x)) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
      rw [hnf2, hng2] at hcs
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, nf x * ng x :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
          mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      have hIf_nn : 0 ≤ ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hIg_nn : 0 ≤ ∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hlin : ∫ x in boxSetND b3 L, nf x * ng x ≤
          Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) *
          Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
        have hsq : (∫ x in boxSetND b3 L, nf x * ng x) ^ 2 ≤
            (Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) *
              Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hIf_nn, Real.sq_sqrt hIg_nn]; exact hcs
        exact (sq_le_sq₀ hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
      have hpt : ∀ x ∈ boxSetND b3 L,
          ‖dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤ M_q * (nf x * ng x) :=
        fun x hx => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (2 * μ (yz2 x)) = Real.exp (μ (yz2 x)) * Real.exp (μ (yz2 x)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          calc ‖dq x‖ * ‖f x‖ * ‖g x‖ * (Real.exp (μ (yz2 x)) * Real.exp (μ (yz2 x)))
              = ‖dq x‖ * (nf x * ng x) := by dsimp only [nf, ng]; ring
            _ ≤ M_q * (nf x * ng x) := mul_le_mul_of_nonneg_right (hdq_bd x hx)
                (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
                  (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
      have hint_mono : ∫ x in boxSetND b3 L,
            ‖dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
          M_q * ∫ x in boxSetND b3 L, nf x * ng x := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on
          (integrableOn_boxSetND_real_c hL
            ((((hdq_c.mul hf).mul hg).mul (Complex.continuous_ofReal.comp hE2_c)).norm))
          (integrableOn_boxSetND_real_c hL (continuous_const.mul (hnf_c.mul hng_c)))
          (measurableSet_boxSetND b3 L) hpt
      calc ‖∫ x in boxSetND b3 L, dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖
          ≤ ∫ x in boxSetND b3 L, ‖dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ M_q * ∫ x in boxSetND b3 L, nf x * ng x := hint_mono
        _ ≤ M_q * (Real.sqrt _ * Real.sqrt _) := mul_le_mul_of_nonneg_left hlin hMq
        _ = _ := by ring
  -- For τ ≥ 1, ‖leading_term(τ)‖ ≤ M_q * (2 * B * C_r + C_r²) / √τ → 0!
  have hlead_zero : Tendsto (fun τ : ℝ =>
      ∫ x in boxSetND b3 L,
        dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hbound : ∀ τ ≥ 1,
        ‖∫ x in boxSetND b3 L,
            dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
          (M_q * (2 * B * C_r + C_r ^ 2)) / Real.sqrt τ := fun τ hτ1 => by
      have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
      have hsr_ge1 : 1 ≤ Real.sqrt τ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1
      have hint_c : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g →
          IntegrableOn (fun x => dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
            (boxSetND b3 L) volume := fun {f g} hf hg =>
        integrableOn_boxSetND_of_continuous b3 L
          (((hdq_c.mul hf).mul hg).mul (Complex.continuous_ofReal.comp hE2_c))
      have hsplit : (∫ x in boxSetND b3 L,
            dq x * (b₁ τ x + r₁ τ x) * (b₂ τ x + r₂ τ x) *
              ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) =
          (∫ x in boxSetND b3 L, dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
          (∫ x in boxSetND b3 L, dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
          (∫ x in boxSetND b3 L, dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
          (∫ x in boxSetND b3 L,
            dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) := by
        have i1 := hint_c (hb₁_c τ) (hb₂_c τ)
        have i2 := hint_c (hb₁_c τ) (hr₂_c τ)
        have i3 := hint_c (hr₁_c τ) (hb₂_c τ)
        have i4 := hint_c (hr₁_c τ) (hr₂_c τ)
        have i12 : IntegrableOn (fun x =>
            dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) +
            dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
            (boxSetND b3 L) volume := i1.add i2
        have i123 : IntegrableOn (fun x =>
            dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) +
            dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) +
            dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
            (boxSetND b3 L) volume := i12.add i3
        rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_add i123 i4]
        exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
      rw [hpair0 τ hτ1] at hsplit
      have heq_neg : (∫ x in boxSetND b3 L,
            dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) =
          -((∫ x in boxSetND b3 L,
              dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
            (∫ x in boxSetND b3 L,
              dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
            (∫ x in boxSetND b3 L,
              dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))) := by
        linear_combination -hsplit
      rw [heq_neg, norm_neg]
      have h12 : ‖∫ x in boxSetND b3 L,
            dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
          M_q * B * (C_r / Real.sqrt τ) :=
        (hcs_pair (hb₁_c τ) (hr₂_c τ)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hb₁_bd τ hτ1) hMq) (hr₂_bd τ hτ1)
            (Real.sqrt_nonneg _) (by positivity))
      have h21 : ‖∫ x in boxSetND b3 L,
            dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
          M_q * (C_r / Real.sqrt τ) * B :=
        (hcs_pair (hr₁_c τ) (hb₂_c τ)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hr₁_bd τ hτ1) hMq) (hb₂_bd τ hτ1)
            (Real.sqrt_nonneg _) (by positivity))
      have h22 : ‖∫ x in boxSetND b3 L,
            dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
          M_q * (C_r ^ 2 / Real.sqrt τ) := by
        have hstep := (hcs_pair (hr₁_c τ) (hr₂_c τ)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hr₁_bd τ hτ1) hMq) (hr₂_bd τ hτ1)
            (Real.sqrt_nonneg _) (by positivity))
        have hsq : C_r / Real.sqrt τ * (C_r / Real.sqrt τ) ≤ C_r ^ 2 / Real.sqrt τ := by
          rw [div_mul_div_comm, ← sq]
          have hsr_p : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
          exact div_le_div_of_nonneg_left (sq_nonneg C_r) hsr_p (by nlinarith)
        calc _ ≤ M_q * (C_r / Real.sqrt τ) * (C_r / Real.sqrt τ) := hstep
          _ = M_q * (C_r / Real.sqrt τ * (C_r / Real.sqrt τ)) := by ring
          _ ≤ M_q * (C_r ^ 2 / Real.sqrt τ) := mul_le_mul_of_nonneg_left hsq hMq
      have htri :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h12 h21)) h22)
      calc _ ≤ M_q * B * (C_r / Real.sqrt τ) + M_q * (C_r / Real.sqrt τ) * B +
              M_q * (C_r ^ 2 / Real.sqrt τ) := htri
        _ = (M_q * (2 * B * C_r + C_r ^ 2)) / Real.sqrt τ := by ring
    have ht0 : Tendsto (fun τ : ℝ => (M_q * (2 * B * C_r + C_r ^ 2)) / Real.sqrt τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
    rw [Metric.tendsto_atTop] at ht0 ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := ht0 ε hε
    refine ⟨max T 1, fun τ hτ => ?_⟩
    rw [dist_zero_right]
    have hlt := hT τ ((le_max_left _ _).trans hτ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hbound τ ((le_max_right _ _).trans hτ)).trans_lt hlt
  have heq := tendsto_nhds_unique hlead_lim hlead_zero
  have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact (mul_eq_zero.mp heq).resolve_left hpi_ne

end CurvedGaussianBeams

/-! ## Section 4: Exact 2D Pestov identity on `(M₀, e^{2μ} I₂)` & attenuated X-ray injectivity -/

section PestovIdentity2D

/-- Base coordinates `(x, y) ∈ ℝ²` of a unit-sphere-bundle point `(x, y, θ) ∈ ℝ³`. -/
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)

@[simp] lemma xy2_apply_0 (p : R3) : xy2 p 0 = p 0 := rfl
@[simp] lemma xy2_apply_1 (p : R3) : xy2 p 1 = p 1 := rfl

lemma contDiff_xy2 : ContDiff ℝ (⊤ : WithTop ℕ∞) xy2 := by
  have h : xy2 = fun p : R3 => p 0 • e2 0 + p 1 • e2 1 := by
    funext p; ext j; fin_cases j <;> simp [xy2, mk2, e2_apply_00, e2_apply_01,
      e2_apply_10, e2_apply_11]
  rw [h]
  exact ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const)

/-- Real directional derivative `∂_j u` on `ℝ³`. -/
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)

/-- Real directional derivative `∂_k f` on `ℝ²`. -/
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)

/-- Exact Gaussian curvature `K = -e^{-2μ} (∂₀² μ + ∂₁² μ)` of the 2D conformal surface
`(M₀, g₀ = e^{2μ} (dx² + dy²))`. -/
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

/-- Vertical vector field `V = ∂_θ` on `S M₀ ≅ M₀ × S¹`. -/
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p

/-- Geodesic vector field `X = e^{-μ} (cos θ ∂_x + sin θ ∂_y + (-μ_x sin θ + μ_y cos θ) ∂_θ)`
in isothermal coordinates `(x, y, θ)` for `g₀ = e^{2μ(x, y)} (dx² + dy²)`. -/
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)

/-- Perpendicular horizontal vector field
`X_⊥ = e^{-μ} (-sin θ ∂_x + cos θ ∂_y - (μ_x cos θ + μ_y sin θ) ∂_θ)` in isothermal coordinates. -/
noncomputable def vfXperp (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (-Real.sin (p 2) * dR 0 u p + Real.cos (p 2) * dR 1 u p -
      (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) * dR 2 u p)

private lemma contDiff_dR {n : ℕ} {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) (j : Fin 3) :
    ContDiff ℝ n (dR j u) := by
  have hf := hu.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp hf

private lemma contDiff_d2 {n : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (k : Fin 2) :
    ContDiff ℝ n (d2 k f) := by
  have hd := hf.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (e2 k)).contDiff.comp hd

private lemma dR_add {u v : R3 → ℝ} {p : R3} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z + v z) p = dR j u p + dR j v p := by
  unfold dR; rw [fderiv_fun_add hu hv]; rfl

private lemma dR_sub {u v : R3 → ℝ} {p : R3} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z - v z) p = dR j u p - dR j v p := by
  unfold dR; rw [fderiv_fun_sub hu hv]; rfl

private lemma dR_neg {u : R3 → ℝ} {p : R3} (j : Fin 3) :
    dR j (fun z => -u z) p = -dR j u p := by
  unfold dR; rw [fderiv_fun_neg]; rfl

private lemma dR_mul {u v : R3 → ℝ} {p : R3} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z * v z) p = dR j u p * v p + u p * dR j v p := by
  unfold dR
  have h := (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  change fderiv ℝ (u * v) p (b3 j) = _
  rw [h]; simp [mul_comm, add_comm]

private lemma dR_xy2_comp {f : R2 → ℝ} {p : R3} (hf : DifferentiableAt ℝ f (xy2 p)) (j : Fin 3) :
    dR j (fun z => f (xy2 z)) p =
      match j with
      | 0 => d2 0 f (xy2 p)
      | 1 => d2 1 f (xy2 p)
      | 2 => 0 := by
  have hcomp : DifferentiableAt ℝ (fun z => f (xy2 z)) p :=
    hf.comp p (contDiff_xy2.differentiable (by simp) p)
  have h1 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 j)))
      (dR j (fun z => f (xy2 z)) p) 0 :=
    hasDerivAt_comp_line (v := b3 j) hcomp
  fin_cases j
  · have hline : (fun t : ℝ => xy2 (p + t • b3 0)) = fun t => xy2 p + t • e2 0 := by
      funext t; ext a; fin_cases a <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply,
        e2_apply_00, e2_apply_01]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 0))) (d2 0 f (xy2 p)) 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 0))) = fun t => f (xy2 p + t • e2 0) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_comp_line (v := e2 0) hf
    exact h1.unique h2
  · have hline : (fun t : ℝ => xy2 (p + t • b3 1)) = fun t => xy2 p + t • e2 1 := by
      funext t; ext a; fin_cases a <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply,
        e2_apply_10, e2_apply_11]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 1))) (d2 1 f (xy2 p)) 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 1))) = fun t => f (xy2 p + t • e2 1) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_comp_line (v := e2 1) hf
    exact h1.unique h2
  · have hline : (fun t : ℝ => xy2 (p + t • b3 2)) = fun _ => xy2 p := by
      funext t; ext a; fin_cases a <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 2))) 0 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 2))) = fun _ => f (xy2 p) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_const 0 _
    exact h1.unique h2

private lemma dR_cos_p2 (j : Fin 3) (p : R3) :
    dR j (fun z => Real.cos (z 2)) p = if j = 2 then -Real.sin (p 2) else 0 := by
  have hc : ContDiff ℝ 1 (fun z : R3 => Real.cos (z 2)) :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff |>.of_le le_top
  have h1 : HasDerivAt (fun t : ℝ => Real.cos ((p + t • b3 j) 2))
      (dR j (fun z => Real.cos (z 2)) p) 0 :=
    hasDerivAt_comp_line (v := b3 j) (hc.differentiable one_ne_zero p)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos ((p + t • b3 j) 2))
      (if j = 2 then -Real.sin (p 2) else 0) 0 := by
    fin_cases j
    · change HasDerivAt (fun t : ℝ => Real.cos ((p + t • b3 0) 2))
        (if (0 : Fin 3) = 2 then -Real.sin (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.cos (p 2))
    · change HasDerivAt (fun t : ℝ => Real.cos ((p + t • b3 1) 2))
        (if (1 : Fin 3) = 2 then -Real.sin (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.cos (p 2))
    · change HasDerivAt (fun t : ℝ => Real.cos ((p + t • b3 2) 2))
        (if (2 : Fin 3) = 2 then -Real.sin (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).cos
  exact h1.unique h2

private lemma dR_sin_p2 (j : Fin 3) (p : R3) :
    dR j (fun z => Real.sin (z 2)) p = if j = 2 then Real.cos (p 2) else 0 := by
  have hs : ContDiff ℝ 1 (fun z : R3 => Real.sin (z 2)) :=
    Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff |>.of_le le_top
  have h1 : HasDerivAt (fun t : ℝ => Real.sin ((p + t • b3 j) 2))
      (dR j (fun z => Real.sin (z 2)) p) 0 :=
    hasDerivAt_comp_line (v := b3 j) (hs.differentiable one_ne_zero p)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin ((p + t • b3 j) 2))
      (if j = 2 then Real.cos (p 2) else 0) 0 := by
    fin_cases j
    · change HasDerivAt (fun t : ℝ => Real.sin ((p + t • b3 0) 2))
        (if (0 : Fin 3) = 2 then Real.cos (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.sin (p 2))
    · change HasDerivAt (fun t : ℝ => Real.sin ((p + t • b3 1) 2))
        (if (1 : Fin 3) = 2 then Real.cos (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.sin (p 2))
    · change HasDerivAt (fun t : ℝ => Real.sin ((p + t • b3 2) 2))
        (if (2 : Fin 3) = 2 then Real.cos (p 2) else 0) 0
      simpa [b3, EuclideanSpace.basisFun_apply] using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).sin
  exact h1.unique h2

private lemma dR_exp_neg_mu {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ) (j : Fin 3) (p : R3) :
    dR j (fun z => Real.exp (-μ (xy2 z))) p =
      match j with
      | 0 => -d2 0 μ (xy2 p) * Real.exp (-μ (xy2 p))
      | 1 => -d2 1 μ (xy2 p) * Real.exp (-μ (xy2 p))
      | 2 => 0 := by
  have hd : DifferentiableAt ℝ (fun q : R2 => Real.exp (-μ q)) (xy2 p) :=
    ((hμ.neg.exp).differentiable one_ne_zero (xy2 p))
  have h := dR_xy2_comp hd j
  have hchain : ∀ k : Fin 2, d2 k (fun q : R2 => Real.exp (-μ q)) (xy2 p) =
      -d2 k μ (xy2 p) * Real.exp (-μ (xy2 p)) := fun k => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-μ (xy2 p + t • e2 k)))
        (d2 k (fun q => Real.exp (-μ q)) (xy2 p)) 0 :=
      hasDerivAt_comp_line (v := e2 k) hd
    have hμd : HasDerivAt (fun t : ℝ => μ (xy2 p + t • e2 k)) (d2 k μ (xy2 p)) 0 :=
      hasDerivAt_comp_line (v := e2 k) (hμ.differentiable one_ne_zero (xy2 p))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-μ (xy2 p + t • e2 k)))
        (-d2 k μ (xy2 p) * Real.exp (-μ (xy2 p))) 0 := by
      simpa [zero_smul, add_zero, mul_comm] using hμd.neg.exp
    exact h1.unique h2
  fin_cases j
  · simpa [hchain 0] using h
  · simpa [hchain 1] using h
  · exact h

private lemma d2_comm {f : R2 → ℝ} (hf : ContDiff ℝ 2 f) (q : R2) :
    d2 0 (d2 1 f) q = d2 1 (d2 0 f) q := by
  have hsym := (hf.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero q
  have hcomp : ∀ k : Fin 2, fderiv ℝ (d2 k f) q =
      (ContinuousLinearMap.apply ℝ ℝ (e2 k)).comp (fderiv ℝ (fderiv ℝ f) q) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ (e2 k)).hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv
  unfold d2
  rw [show fderiv ℝ (fun x => fderiv ℝ f x (e2 1)) q = fderiv ℝ (d2 1 f) q from rfl,
    show fderiv ℝ (fun x => fderiv ℝ f x (e2 0)) q = fderiv ℝ (d2 0 f) q from rfl,
    hcomp 1, hcomp 0]
  exact hsym.eq (e2 0) (e2 1)

private lemma contDiff_vfX {n : ℕ} {μ : R2 → ℝ} {u : R3 → ℝ}
    (hμ : ContDiff ℝ (n + 1 : ℕ) μ) (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (vfX μ u) := by
  unfold vfX
  have hE : ContDiff ℝ n (fun p : R3 => Real.exp (-μ (xy2 p))) :=
    ((hμ.of_le (by norm_cast; omega)).comp (contDiff_xy2.of_le le_top)).neg.exp
  have hc : ContDiff ℝ n (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ n (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hm0 : ContDiff ℝ n (fun p : R3 => d2 0 μ (xy2 p)) :=
    (contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)
  have hm1 : ContDiff ℝ n (fun p : R3 => d2 1 μ (xy2 p)) :=
    (contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)
  exact hE.mul (((hc.mul (contDiff_dR hu 0)).add (hs.mul (contDiff_dR hu 1))).add
    (((hm0.neg.mul hs).add (hm1.mul hc)).mul (contDiff_dR hu 2)))

private lemma contDiff_vfXperp {n : ℕ} {μ : R2 → ℝ} {u : R3 → ℝ}
    (hμ : ContDiff ℝ (n + 1 : ℕ) μ) (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (vfXperp μ u) := by
  unfold vfXperp
  have hE : ContDiff ℝ n (fun p : R3 => Real.exp (-μ (xy2 p))) :=
    ((hμ.of_le (by norm_cast; omega)).comp (contDiff_xy2.of_le le_top)).neg.exp
  have hc : ContDiff ℝ n (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ n (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hm0 : ContDiff ℝ n (fun p : R3 => d2 0 μ (xy2 p)) :=
    (contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)
  have hm1 : ContDiff ℝ n (fun p : R3 => d2 1 μ (xy2 p)) :=
    (contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)
  exact hE.mul (((hs.neg.mul (contDiff_dR hu 0)).add (hc.mul (contDiff_dR hu 1))).sub
    (((hm0.mul hc).add (hm1.mul hs)).mul (contDiff_dR hu 2)))

/-- **Exact Isothermal Commutator 1 (`[V, X] = X_⊥`):**
for any `C²` conformal exponent `μ` and `C²` function `u`, `V (X u) - X (V u) = X_⊥ u`. -/
theorem isothermal_comm_VX {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (p : R3) :
    vfV (vfX μ u) p - vfX μ (vfV u) p = vfXperp μ u p := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hE : DifferentiableAt ℝ (fun z : R3 => Real.exp (-μ (xy2 z))) p :=
    ((hμ1.comp (contDiff_xy2.of_le le_top)).neg.exp).differentiable one_ne_zero p
  have hc : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2)) p :=
    (Real.differentiable_cos.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hs : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2)) p :=
    (Real.differentiable_sin.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hm0 : DifferentiableAt ℝ (fun z : R3 => d2 0 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hm1 : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hd0 : DifferentiableAt ℝ (dR 0 u) p := (contDiff_dR hu 0).differentiable one_ne_zero p
  have hd1 : DifferentiableAt ℝ (dR 1 u) p := (contDiff_dR hu 1).differentiable one_ne_zero p
  have hd2 : DifferentiableAt ℝ (dR 2 u) p := (contDiff_dR hu 2).differentiable one_ne_zero p
  have h1 : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2) * dR 0 u z) p := hc.mul hd0
  have h2 : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2) * dR 1 u z) p := hs.mul hd1
  have h12 : DifferentiableAt ℝ (fun z : R3 =>
      Real.cos (z 2) * dR 0 u z + Real.sin (z 2) * dR 1 u z) p := h1.add h2
  have hm0n : DifferentiableAt ℝ (fun z : R3 => -d2 0 μ (xy2 z)) p := hm0.neg
  have h3a : DifferentiableAt ℝ (fun z : R3 => -d2 0 μ (xy2 z) * Real.sin (z 2)) p := hm0n.mul hs
  have h3b : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z) * Real.cos (z 2)) p := hm1.mul hc
  have h3 : DifferentiableAt ℝ (fun z : R3 =>
      -d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) p := h3a.add h3b
  have h3d : DifferentiableAt ℝ (fun z : R3 =>
      (-d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) * dR 2 u z) p :=
    h3.mul hd2
  have hinner_d : DifferentiableAt ℝ (fun z : R3 =>
      Real.cos (z 2) * dR 0 u z + Real.sin (z 2) * dR 1 u z +
        (-d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) * dR 2 u z) p :=
    h12.add h3d
  unfold vfV vfX vfXperp
  rw [dR_mul hE hinner_d 2, dR_exp_neg_mu hμ1 2 p, zero_mul, zero_add,
    dR_add h12 h3d 2, dR_add h1 h2 2, dR_mul hc hd0 2, dR_mul hs hd1 2,
    dR_mul h3 hd2 2, dR_add h3a h3b 2, dR_mul hm0n hs 2, dR_mul hm1 hc 2,
    dR_neg 2, dR_cos_p2 2 p, dR_sin_p2 2 p,
    dR_xy2_comp ((contDiff_d2 hμ 0).differentiable one_ne_zero (xy2 p)) 2,
    dR_xy2_comp ((contDiff_d2 hμ 1).differentiable one_ne_zero (xy2 p)) 2]
  simp only [↓reduceIte]
  have hc02 : dR 2 (dR 0 u) p = dR 0 (dR 2 u) p := dirDeriv_comm hu 2 0 p
  have hc12 : dR 2 (dR 1 u) p = dR 1 (dR 2 u) p := dirDeriv_comm hu 2 1 p
  rw [hc02, hc12]; ring

/-- **Exact Isothermal Commutator 2 (`[V, X_⊥] = -X`):**
for any `C²` conformal exponent `μ` and `C²` function `u`, `V (X_⊥ u) - X_⊥ (V u) = -X u`. -/
theorem isothermal_comm_VXperp {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (p : R3) :
    vfV (vfXperp μ u) p - vfXperp μ (vfV u) p = -vfX μ u p := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hE : DifferentiableAt ℝ (fun z : R3 => Real.exp (-μ (xy2 z))) p :=
    ((hμ1.comp (contDiff_xy2.of_le le_top)).neg.exp).differentiable one_ne_zero p
  have hc : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2)) p :=
    (Real.differentiable_cos.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hs : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2)) p :=
    (Real.differentiable_sin.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hm0 : DifferentiableAt ℝ (fun z : R3 => d2 0 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hm1 : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hd0 : DifferentiableAt ℝ (dR 0 u) p := (contDiff_dR hu 0).differentiable one_ne_zero p
  have hd1 : DifferentiableAt ℝ (dR 1 u) p := (contDiff_dR hu 1).differentiable one_ne_zero p
  have hd2 : DifferentiableAt ℝ (dR 2 u) p := (contDiff_dR hu 2).differentiable one_ne_zero p
  have hsn : DifferentiableAt ℝ (fun z : R3 => -Real.sin (z 2)) p := hs.neg
  have h1 : DifferentiableAt ℝ (fun z : R3 => -Real.sin (z 2) * dR 0 u z) p := hsn.mul hd0
  have h2 : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2) * dR 1 u z) p := hc.mul hd1
  have h12 : DifferentiableAt ℝ (fun z : R3 =>
      -Real.sin (z 2) * dR 0 u z + Real.cos (z 2) * dR 1 u z) p := h1.add h2
  have h3a : DifferentiableAt ℝ (fun z : R3 => d2 0 μ (xy2 z) * Real.cos (z 2)) p := hm0.mul hc
  have h3b : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z) * Real.sin (z 2)) p := hm1.mul hs
  have h3 : DifferentiableAt ℝ (fun z : R3 =>
      d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) p := h3a.add h3b
  have h3d : DifferentiableAt ℝ (fun z : R3 =>
      (d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) * dR 2 u z) p :=
    h3.mul hd2
  have hinner_d : DifferentiableAt ℝ (fun z : R3 =>
      -Real.sin (z 2) * dR 0 u z + Real.cos (z 2) * dR 1 u z -
        (d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) * dR 2 u z) p :=
    h12.sub h3d
  unfold vfV vfX vfXperp
  rw [dR_mul hE hinner_d 2, dR_exp_neg_mu hμ1 2 p, zero_mul, zero_add,
    dR_sub h12 h3d 2, dR_add h1 h2 2, dR_mul hsn hd0 2, dR_mul hc hd1 2, dR_neg 2,
    dR_mul h3 hd2 2, dR_add h3a h3b 2, dR_mul hm0 hc 2, dR_mul hm1 hs 2,
    dR_cos_p2 2 p, dR_sin_p2 2 p,
    dR_xy2_comp ((contDiff_d2 hμ 0).differentiable one_ne_zero (xy2 p)) 2,
    dR_xy2_comp ((contDiff_d2 hμ 1).differentiable one_ne_zero (xy2 p)) 2]
  simp only [↓reduceIte]
  have hc02 : dR 2 (dR 0 u) p = dR 0 (dR 2 u) p := dirDeriv_comm hu 2 0 p
  have hc12 : dR 2 (dR 1 u) p = dR 1 (dR 2 u) p := dirDeriv_comm hu 2 1 p
  rw [hc02, hc12]; ring

/-- **Exact Isothermal Curvature Commutator 3 (`[X, X_⊥] = K · V`):**
for any `C²` conformal exponent `μ` and `C²` function `u`,
`X (X_⊥ u) - X_⊥ (X u) = gaussCurv2D μ (xy2 p) * V u` identically! -/
theorem isothermal_comm_XXperp {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (p : R3) :
    vfX μ (vfXperp μ u) p - vfXperp μ (vfX μ u) p = gaussCurv2D μ (xy2 p) * vfV u p := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hE : DifferentiableAt ℝ (fun z : R3 => Real.exp (-μ (xy2 z))) p :=
    ((hμ1.comp (contDiff_xy2.of_le le_top)).neg.exp).differentiable one_ne_zero p
  have hc : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2)) p :=
    (Real.differentiable_cos.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hs : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2)) p :=
    (Real.differentiable_sin.comp
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).differentiable) p
  have hm0 : DifferentiableAt ℝ (fun z : R3 => d2 0 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hm1 : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z)) p :=
    ((contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)).differentiable one_ne_zero p
  have hd0 : DifferentiableAt ℝ (dR 0 u) p := (contDiff_dR hu 0).differentiable one_ne_zero p
  have hd1 : DifferentiableAt ℝ (dR 1 u) p := (contDiff_dR hu 1).differentiable one_ne_zero p
  have hd2 : DifferentiableAt ℝ (dR 2 u) p := (contDiff_dR hu 2).differentiable one_ne_zero p
  have hm0n : DifferentiableAt ℝ (fun z : R3 => -d2 0 μ (xy2 z)) p := hm0.neg
  have hsn : DifferentiableAt ℝ (fun z : R3 => -Real.sin (z 2)) p := hs.neg
  have hA1 : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2) * dR 0 u z) p := hc.mul hd0
  have hA2 : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2) * dR 1 u z) p := hs.mul hd1
  have hA12 : DifferentiableAt ℝ (fun z : R3 =>
      Real.cos (z 2) * dR 0 u z + Real.sin (z 2) * dR 1 u z) p := hA1.add hA2
  have hA3a : DifferentiableAt ℝ (fun z : R3 => -d2 0 μ (xy2 z) * Real.sin (z 2)) p := hm0n.mul hs
  have hA3b : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z) * Real.cos (z 2)) p := hm1.mul hc
  have hA3 : DifferentiableAt ℝ (fun z : R3 =>
      -d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) p := hA3a.add hA3b
  have hA3d : DifferentiableAt ℝ (fun z : R3 =>
      (-d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) * dR 2 u z) p :=
    hA3.mul hd2
  have hA : DifferentiableAt ℝ (fun z : R3 =>
      Real.cos (z 2) * dR 0 u z + Real.sin (z 2) * dR 1 u z +
        (-d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) * dR 2 u z) p :=
    hA12.add hA3d
  have hB1 : DifferentiableAt ℝ (fun z : R3 => -Real.sin (z 2) * dR 0 u z) p := hsn.mul hd0
  have hB2 : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2) * dR 1 u z) p := hc.mul hd1
  have hB12 : DifferentiableAt ℝ (fun z : R3 =>
      -Real.sin (z 2) * dR 0 u z + Real.cos (z 2) * dR 1 u z) p := hB1.add hB2
  have hB3a : DifferentiableAt ℝ (fun z : R3 => d2 0 μ (xy2 z) * Real.cos (z 2)) p := hm0.mul hc
  have hB3b : DifferentiableAt ℝ (fun z : R3 => d2 1 μ (xy2 z) * Real.sin (z 2)) p := hm1.mul hs
  have hB3 : DifferentiableAt ℝ (fun z : R3 =>
      d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) p := hB3a.add hB3b
  have hB3d : DifferentiableAt ℝ (fun z : R3 =>
      (d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) * dR 2 u z) p :=
    hB3.mul hd2
  have hB : DifferentiableAt ℝ (fun z : R3 =>
      -Real.sin (z 2) * dR 0 u z + Real.cos (z 2) * dR 1 u z -
        (d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2)) * dR 2 u z) p :=
    hB12.sub hB3d
  have hdX : ∀ j : Fin 3, dR j (vfX μ u) p =
      dR j (fun z => Real.exp (-μ (xy2 z))) p *
        (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
          (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p) +
      Real.exp (-μ (xy2 p)) *
        (dR j (fun z => Real.cos (z 2)) p * dR 0 u p + Real.cos (p 2) * dR j (dR 0 u) p +
          (dR j (fun z => Real.sin (z 2)) p * dR 1 u p + Real.sin (p 2) * dR j (dR 1 u) p) +
          ((-dR j (fun z => d2 0 μ (xy2 z)) p * Real.sin (p 2) +
              -d2 0 μ (xy2 p) * dR j (fun z => Real.sin (z 2)) p +
            (dR j (fun z => d2 1 μ (xy2 z)) p * Real.cos (p 2) +
              d2 1 μ (xy2 p) * dR j (fun z => Real.cos (z 2)) p)) * dR 2 u p +
            (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) *
              dR j (dR 2 u) p)) := fun j => by
    unfold vfX
    rw [dR_mul hE hA j, dR_add hA12 hA3d j, dR_add hA1 hA2 j, dR_mul hc hd0 j, dR_mul hs hd1 j,
      dR_mul hA3 hd2 j, dR_add hA3a hA3b j, dR_mul hm0n hs j, dR_mul hm1 hc j, dR_neg j]
  have hdXp : ∀ j : Fin 3, dR j (vfXperp μ u) p =
      dR j (fun z => Real.exp (-μ (xy2 z))) p *
        (-Real.sin (p 2) * dR 0 u p + Real.cos (p 2) * dR 1 u p -
          (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) * dR 2 u p) +
      Real.exp (-μ (xy2 p)) *
        (-dR j (fun z => Real.sin (z 2)) p * dR 0 u p + -Real.sin (p 2) * dR j (dR 0 u) p +
          (dR j (fun z => Real.cos (z 2)) p * dR 1 u p + Real.cos (p 2) * dR j (dR 1 u) p) -
          ((dR j (fun z => d2 0 μ (xy2 z)) p * Real.cos (p 2) +
              d2 0 μ (xy2 p) * dR j (fun z => Real.cos (z 2)) p +
            (dR j (fun z => d2 1 μ (xy2 z)) p * Real.sin (p 2) +
              d2 1 μ (xy2 p) * dR j (fun z => Real.sin (z 2)) p)) * dR 2 u p +
            (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) *
              dR j (dR 2 u) p)) := fun j => by
    unfold vfXperp
    rw [dR_mul hE hB j, dR_sub hB12 hB3d j, dR_add hB1 hB2 j, dR_mul hsn hd0 j, dR_mul hc hd1 j,
      dR_neg j, dR_mul hB3 hd2 j, dR_add hB3a hB3b j, dR_mul hm0 hc j, dR_mul hm1 hs j]
  change Real.exp (-μ (xy2 p)) *
      (Real.cos (p 2) * dR 0 (vfXperp μ u) p + Real.sin (p 2) * dR 1 (vfXperp μ u) p +
        (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) *
          dR 2 (vfXperp μ u) p) -
    Real.exp (-μ (xy2 p)) *
      (-Real.sin (p 2) * dR 0 (vfX μ u) p + Real.cos (p 2) * dR 1 (vfX μ u) p -
        (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) *
          dR 2 (vfX μ u) p) =
    gaussCurv2D μ (xy2 p) * dR 2 u p
  rw [hdXp 0, hdXp 1, hdXp 2, hdX 0, hdX 1, hdX 2]
  simp only [dR_exp_neg_mu hμ1, dR_cos_p2, dR_sin_p2,
    dR_xy2_comp ((contDiff_d2 hμ 0).differentiable one_ne_zero (xy2 p)),
    dR_xy2_comp ((contDiff_d2 hμ 1).differentiable one_ne_zero (xy2 p)),
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
  have hsc : Real.cos (p 2) ^ 2 + Real.sin (p 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 2)
  have hexp2 : Real.exp (-μ (xy2 p)) * Real.exp (-μ (xy2 p)) = Real.exp (-2 * μ (xy2 p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc01 : dR 0 (dR 1 u) p = dR 1 (dR 0 u) p := dirDeriv_comm hu 0 1 p
  have hc02 : dR 0 (dR 2 u) p = dR 2 (dR 0 u) p := dirDeriv_comm hu 0 2 p
  have hc12 : dR 1 (dR 2 u) p = dR 2 (dR 1 u) p := dirDeriv_comm hu 1 2 p
  have hm01 : d2 0 (d2 1 μ) (xy2 p) = d2 1 (d2 0 μ) (xy2 p) := d2_comm hμ (xy2 p)
  unfold gaussCurv2D
  rw [hc01, hc02, hc12, hm01]
  linear_combination
    (-(d2 0 (d2 0 μ) (xy2 p) + d2 1 (d2 1 μ) (xy2 p)) * dR 2 u p) * hexp2 -
    (Real.exp (-μ (xy2 p)) ^ 2 *
      (d2 0 (d2 0 μ) (xy2 p) + d2 1 (d2 1 μ) (xy2 p)) * dR 2 u p) * hsc

/-- Weighted Liouville inner product on `S M₀ = [-L/2, L/2]² × [-π, π]` with measure
`dΣ = e^{2μ(x, y)} dx dy dθ`. -/
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))

/-- Liouville `L²` norm squared `‖f‖_μ² = smInner L μ f f`. -/
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f

/-- Curvature-weighted Liouville quadratic form `∫∫∫ w(p) f(p)² e^{2μ} dx dy dθ`. -/
noncomputable def smWeightedSq (L : ℝ) (μ : R2 → ℝ) (w f : R3 → ℝ) : ℝ :=
  smInner L μ (fun p => w p * f p) f

/-- Boundary condition for Pestov identity on `S M₀ = [-L/2, L/2]² × S¹`:
`2π`-periodic in `θ` and vanishing on the spatial boundary `∂([-L/2, L/2]²) × ℝ`. -/
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)

private lemma smInner_symm (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ f g = smInner L μ g f := by
  unfold smInner
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun θ _ => by ring

private lemma smInner_add_left {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f₁ f₂ g : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    smInner L μ (fun p => f₁ p + f₂ p) g = smInner L μ f₁ g + smInner L μ f₂ g := by
  unfold smInner
  have hmk2 : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
    have h : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 := by
      funext p; ext j
      fin_cases j <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
    rw [h]; fun_prop
  have hE : Continuous (fun p : ℝ × ℝ => Real.exp (2 * μ (mk2 p.1 p.2))) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.comp hmk2))
  have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
    have h : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
        fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
      funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [h]; fun_prop
  have hci : ∀ {f : R3 → ℝ}, Continuous f →
      Continuous (fun p : (ℝ × ℝ) × ℝ =>
        f (mk3 p.1.1 p.1.2 p.2) * g (mk3 p.1.1 p.1.2 p.2) *
          Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
    fun {f} hf => ((hf.comp hmk3).mul (hg.comp hmk3)).mul (hE.comp continuous_fst)
  have hc_y : ∀ {f : R3 → ℝ}, Continuous f →
      Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        f (mk3 p.1 p.2 θ) * g (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) := fun {f} hf =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hci hf) _ _
  have hc_x : ∀ {f : R3 → ℝ}, Continuous f →
      Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun {f} hf =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc_y hf) _ _
  have hstep1 : ∀ x y : ℝ,
      (∫ θ in (-Real.pi)..Real.pi,
          (f₁ (mk3 x y θ) + f₂ (mk3 x y θ)) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      (∫ θ in (-Real.pi)..Real.pi, f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      (∫ θ in (-Real.pi)..Real.pi, f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    fun x y => by
      have h1 : IntervalIntegrable (fun θ => f₁ (mk3 x y θ) * g (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y))) volume (-Real.pi) Real.pi :=
        ((hci hf₁).comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable
          _ _
      have h2 : IntervalIntegrable (fun θ => f₂ (mk3 x y θ) * g (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y))) volume (-Real.pi) Real.pi :=
        ((hci hf₂).comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable
          _ _
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun θ _ => by ring
  simp_rw [hstep1]
  have hstep2 : ∀ x : ℝ,
      (∫ y in (-L / 2)..(L / 2),
        ((∫ θ in (-Real.pi)..Real.pi,
            f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
         (∫ θ in (-Real.pi)..Real.pi,
            f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))))) =
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun x =>
    intervalIntegral.integral_add
      (((hc_y hf₁).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
      (((hc_y hf₂).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hstep2]
  exact intervalIntegral.integral_add
    ((hc_x hf₁).intervalIntegrable _ _) ((hc_x hf₂).intervalIntegrable _ _)

private lemma smInner_neg_left (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ (fun p => -f p) g = -smInner L μ f g := by
  unfold smInner
  have h : ∀ x y θ : ℝ, -f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
      -(f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun _ _ _ => by ring
  simp_rw [h, intervalIntegral.integral_neg]

private lemma smInner_sub_left {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f₁ f₂ g : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    smInner L μ (fun p => f₁ p - f₂ p) g = smInner L μ f₁ g - smInner L μ f₂ g := by
  have h : (fun p => f₁ p - f₂ p) = fun p => f₁ p + (-f₂ p) := funext fun p => sub_eq_add_neg _ _
  have hneg : Continuous (fun p => -f₂ p) := hf₂.neg
  rw [h, smInner_add_left hμ hf₁ hneg hg, smInner_neg_left, sub_eq_add_neg]

private lemma smInner_add_right {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g₁ g₂ : R3 → ℝ} (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    smInner L μ f (fun p => g₁ p + g₂ p) = smInner L μ f g₁ + smInner L μ f g₂ := by
  rw [smInner_symm, smInner_add_left hμ hg₁ hg₂ hf, smInner_symm, smInner_symm L μ g₂ f]

private lemma smInner_neg_right (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ f (fun p => -g p) = -smInner L μ f g := by
  rw [smInner_symm, smInner_neg_left, smInner_symm]

private lemma smInner_const_mul_left (L : ℝ) (μ : R2 → ℝ) (c : ℝ) (f g : R3 → ℝ) :
    smInner L μ (fun p => c * f p) g = c * smInner L μ f g := by
  unfold smInner
  have h : ∀ x y θ : ℝ, c * f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
      c * (f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun _ _ _ => by ring
  simp_rw [h, intervalIntegral.integral_const_mul]

private lemma smInner_const_mul_right (L : ℝ) (μ : R2 → ℝ) (c : ℝ) (f g : R3 → ℝ) :
    smInner L μ f (fun p => c * g p) = c * smInner L μ f g := by
  rw [smInner_symm, smInner_const_mul_left, smInner_symm]

private lemma smNormSq_nonneg {L : ℝ} (hL : 0 < L) (μ : R2 → ℝ) (f : R3 → ℝ) :
    0 ≤ smNormSq L μ f := by
  unfold smNormSq smInner
  refine intervalIntegral.integral_nonneg (by linarith) fun x _ =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le

private lemma intervalIntegral_swap_2 {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hle : ∀ u v s t : ℝ, u ≤ v → s ≤ t →
      (∫ x in u..v, ∫ y in s..t, F x y) = ∫ y in s..t, ∫ x in u..v, F x y :=
    fun u v s t huv hst => by
      simp_rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hst]
      have hcomp : IsCompact (Set.Icc u v ×ˢ Set.Icc s t) := isCompact_Icc.prod isCompact_Icc
      have hint : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Ioc u v)).prod (volume.restrict (Set.Ioc s t))) := by
        rw [Measure.prod_restrict]
        exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle a b c d hab hcd
  · simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [hle a b d c hab hdc]
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a c d hba hcd]
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c,
      intervalIntegral.integral_neg, neg_neg]
    rw [hle b a d c hba hdc]

private lemma intervalIntegral_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x ≤ 0) :
    ∫ x in a..b, f x ≤ 0 := by
  have h : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx => neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) :
    ∀ x ∈ Set.Icc a b, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x / 2) (half_pos hpos)
  set u : ℝ := max a (x - δ / 2)
  set v : ℝ := min b (x + δ / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hlow : ∀ t ∈ Set.Icc u v, g x / 2 ≤ g t := fun t ht => by
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have h2 : t ≤ x + δ / 2 := le_trans ht.2 (min_le_right _ _)
      constructor <;> linarith
    have hgt := hball hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith
  have hsplit1 : (∫ t in a..b, g t) = (∫ t in a..u, g t) + ∫ t in u..b, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ t in u..b, g t) = (∫ t in u..v, g t) + ∫ t in v..b, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have h1 : 0 ≤ ∫ t in a..u, g t :=
    intervalIntegral.integral_nonneg hau fun t ht => hnn t ⟨ht.1, le_trans ht.2 (huv.le.trans hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, g t :=
    intervalIntegral.integral_nonneg hvb fun t ht => hnn t ⟨(hau.trans huv.le).trans ht.1, ht.2⟩
  have h2 : (v - u) * (g x / 2) ≤ ∫ t in u..v, g t := by
    have hc : ∫ _t in u..v, (g x / 2) = (v - u) * (g x / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
      (hg.intervalIntegrable _ _) hlow
  have h2pos : 0 < (v - u) * (g x / 2) := mul_pos (sub_pos.mpr huv) (half_pos hpos)
  linarith

private lemma sm_ibp_0 {L : ℝ} {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hvan : ∀ y θ : ℝ, h (mk3 (L / 2) y θ) = 0 ∧ h (mk3 (-L / 2) y θ) = 0) :
    ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      dR 0 h (mk3 x y θ) = 0 := by
  have hdh : Continuous (dR 0 h) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp (hh.continuous_fderiv one_ne_zero)
  have hmk3_c : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
        fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
      funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [heq]; fun_prop
  have hdh3 : Continuous (fun p : (ℝ × ℝ) × ℝ => dR 0 h (mk3 p.1.1 p.1.2 p.2)) :=
    hdh.comp hmk3_c
  have hxy_c : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, dR 0 h (mk3 p.1 p.2 θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hdh3 _ _
  rw [intervalIntegral_swap_2 hxy_c]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y _ => ?_,
    intervalIntegral.integral_zero]
  have hxθ_c : Continuous (fun p : ℝ × ℝ => dR 0 h (mk3 p.1 y p.2)) :=
    hdh.comp (hmk3_c.comp
      ((continuous_fst.prodMk (continuous_const (y := y))).prodMk continuous_snd))
  rw [intervalIntegral_swap_2 hxθ_c]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun θ _ => ?_,
    intervalIntegral.integral_zero]
  have hd : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t : ℝ => h (mk3 t y θ)) (dR 0 h (mk3 x y θ)) x := fun x _ => by
    have hl : HasDerivAt (fun t : ℝ => mk3 t y θ) (b3 0) x := by
      have heq : (fun t : ℝ => mk3 t y θ) = fun t => mk3 0 y θ + t • b3 0 := by
        funext t; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; simpa using (hasDerivAt_id x).smul_const (b3 0) |>.const_add (mk3 0 y θ)
    exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hl
  have hi : IntervalIntegrable (fun x => dR 0 h (mk3 x y θ)) volume (-L / 2) (L / 2) :=
    (hxθ_c.comp (continuous_id.prodMk (continuous_const (y := θ)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, (hvan y θ).1, (hvan y θ).2, sub_self]

private lemma sm_ibp_1 {L : ℝ} {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hvan : ∀ x θ : ℝ, h (mk3 x (L / 2) θ) = 0 ∧ h (mk3 x (-L / 2) θ) = 0) :
    ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      dR 1 h (mk3 x y θ) = 0 := by
  have hdh : Continuous (dR 1 h) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hh.continuous_fderiv one_ne_zero)
  have hmk3_c : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
        fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
      funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [heq]; fun_prop
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x _ => ?_,
    intervalIntegral.integral_zero]
  have hyθ_c : Continuous (fun p : ℝ × ℝ => dR 1 h (mk3 x p.1 p.2)) :=
    hdh.comp (hmk3_c.comp
      (((continuous_const (y := x)).prodMk continuous_fst).prodMk continuous_snd))
  rw [intervalIntegral_swap_2 hyθ_c]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun θ _ => ?_,
    intervalIntegral.integral_zero]
  have hd : ∀ y ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t : ℝ => h (mk3 x t θ)) (dR 1 h (mk3 x y θ)) y := fun y _ => by
    have hl : HasDerivAt (fun t : ℝ => mk3 x t θ) (b3 1) y := by
      have heq : (fun t : ℝ => mk3 x t θ) = fun t => mk3 x 0 θ + t • b3 1 := by
        funext t; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; simpa using (hasDerivAt_id y).smul_const (b3 1) |>.const_add (mk3 x 0 θ)
    exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hl
  have hi : IntervalIntegrable (fun y => dR 1 h (mk3 x y θ)) volume (-L / 2) (L / 2) :=
    (hyθ_c.comp (continuous_id.prodMk (continuous_const (y := θ)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, (hvan x θ).1, (hvan x θ).2, sub_self]

private lemma sm_ibp_2 {L : ℝ} {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : ∀ x y : ℝ, h (mk3 x y Real.pi) = h (mk3 x y (-Real.pi))) :
    ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      dR 2 h (mk3 x y θ) = 0 := by
  have hdh : Continuous (dR 2 h) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hh.continuous_fderiv one_ne_zero)
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x _ => ?_,
    intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y _ => ?_,
    intervalIntegral.integral_zero]
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => h (mk3 x y t)) (dR 2 h (mk3 x y θ)) θ := fun θ _ => by
    have hl : HasDerivAt (fun t : ℝ => mk3 x y t) (b3 2) θ := by
      have heq : (fun t : ℝ => mk3 x y t) = fun t => mk3 x y 0 + t • b3 2 := by
        funext t; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; simpa using (hasDerivAt_id θ).smul_const (b3 2) |>.const_add (mk3 x y 0)
    exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hl
  have hi : IntervalIntegrable (fun θ => dR 2 h (mk3 x y θ)) volume (-Real.pi) Real.pi :=
    (hdh.comp (contDiff_mk3 (n := 0) contDiff_const contDiff_const contDiff_id).continuous
      ).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hper x y, sub_self]

/-- **Exact Skew-Adjointness of `V` wrt Liouville Measure `e^{2μ} dx dy dθ`:**
`⟪V f, g⟫_μ = -⟪f, V g⟫_μ` for `2π`-periodic `C¹` functions `f, g`. -/
theorem smInner_V_skew (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_per : ∀ x y θ, f (mk3 x y (θ + 2 * Real.pi)) = f (mk3 x y θ))
    (hg_per : ∀ x y θ, g (mk3 x y (θ + 2 * Real.pi)) = g (mk3 x y θ)) :
    smInner L μ (vfV f) g = -smInner L μ f (vfV g) := by
  let h : R3 → ℝ := fun p => f p * g p * Real.exp (2 * μ (xy2 p))
  have hE : ContDiff ℝ 1 (fun p : R3 => Real.exp (2 * μ (xy2 p))) :=
    (contDiff_const.mul (hμ.comp (contDiff_xy2.of_le le_top))).exp
  have hh : ContDiff ℝ 1 h := (hf.mul hg).mul hE
  have hper : ∀ x y, h (mk3 x y Real.pi) = h (mk3 x y (-Real.pi)) := fun x y => by
    have hpi : mk3 x y Real.pi = mk3 x y (-Real.pi + 2 * Real.pi) := by congr 1; ring
    dsimp only [h]
    rw [hpi, hf_per x y (-Real.pi), hg_per x y (-Real.pi)]
    simp [xy2]
  have h0 := sm_ibp_2 (L := L) hh hper
  have hpt : ∀ p : R3, dR 2 h p =
      (vfV f p * g p + f p * vfV g p) * Real.exp (2 * μ (xy2 p)) := fun p => by
    dsimp only [h]
    rw [dR_mul ((hf.mul hg).differentiable one_ne_zero p) (hE.differentiable one_ne_zero p) 2,
      dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 2]
    have hE2 : dR 2 (fun z => Real.exp (2 * μ (xy2 z))) p = 0 :=
      dR_xy2_comp (((contDiff_const.mul hμ).exp).differentiable one_ne_zero (xy2 p)) 2
    rw [hE2, mul_zero, add_zero]; unfold vfV; ring
  have hsum0 : smInner L μ (vfV f) g + smInner L μ f (vfV g) = 0 := by
    have h1 : smInner L μ (vfV f) g + smInner L μ f (vfV g) =
        ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          dR 2 h (mk3 x y θ) := by
      have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
            fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
          funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; fun_prop
      have hvf : Continuous (vfV f) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hf.continuous_fderiv one_ne_zero)
      have hvg : Continuous (vfV g) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hg.continuous_fderiv one_ne_zero)
      have hci1 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          vfV f (mk3 p.1.1 p.1.2 p.2) * g (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        ((hvf.comp hmk3).mul (hg.continuous.comp hmk3)).mul ((hE.continuous).comp hmk3)
      have hci2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          f (mk3 p.1.1 p.1.2 p.2) * vfV g (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        ((hf.continuous.comp hmk3).mul (hvg.comp hmk3)).mul ((hE.continuous).comp hmk3)
      have hcy1 : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
          vfV f (mk3 p.1 p.2 θ) * g (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hci1 (-Real.pi) Real.pi
      have hcy2 : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
          f (mk3 p.1 p.2 θ) * vfV g (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hci2 (-Real.pi) Real.pi
      have hcx1 : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          vfV f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcy1 (-L / 2) (L / 2)
      have hcx2 : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          f (mk3 x y θ) * vfV g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcy2 (-L / 2) (L / 2)
      unfold smInner
      rw [← intervalIntegral.integral_add
        (hcx1.intervalIntegrable _ _) (hcx2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hy1 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
          vfV f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-L / 2) (L / 2) :=
        (hcy1.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      have hy2 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
          f (mk3 x y θ) * vfV g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-L / 2) (L / 2) :=
        (hcy2.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hy1 hy2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hθ1 : IntervalIntegrable (fun θ =>
          vfV f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-Real.pi) Real.pi :=
        (hci1.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      have hθ2 : IntervalIntegrable (fun θ =>
          f (mk3 x y θ) * vfV g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-Real.pi) Real.pi :=
        (hci2.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hθ1 hθ2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hpt (mk3 x y θ)]; simp [xy2]; ring
    rw [h1, h0]
  linarith

/-- **Exact Skew-Adjointness of Geodesic Vector Field `X` wrt Liouville Measure `e^{2μ} dx dy dθ`:**
`⟪X f, g⟫_μ = -⟪f, X g⟫_μ` whenever `f · g` vanishes on `∂([-L/2, L/2]²) × ℝ` and is
`2π`-periodic! -/
theorem smInner_X_skew (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper : ∀ x y θ, f (mk3 x y (θ + 2 * Real.pi)) * g (mk3 x y (θ + 2 * Real.pi)) =
      f (mk3 x y θ) * g (mk3 x y θ))
    (hvx : ∀ y θ, f (mk3 (L / 2) y θ) * g (mk3 (L / 2) y θ) = 0 ∧
      f (mk3 (-L / 2) y θ) * g (mk3 (-L / 2) y θ) = 0)
    (hvy : ∀ x θ, f (mk3 x (L / 2) θ) * g (mk3 x (L / 2) θ) = 0 ∧
      f (mk3 x (-L / 2) θ) * g (mk3 x (-L / 2) θ) = 0) :
    smInner L μ (vfX μ f) g = -smInner L μ f (vfX μ g) := by
  -- Liouville div = 0: ∂_x(e^μ cos θ) + ∂_y(e^μ sin θ) + ∂_θ(e^μ(-μ_x sin θ + μ_y cos θ)) = 0!
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  let h0 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) * Real.cos (p 2)
  let h1 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) * Real.sin (p 2)
  let h2 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) *
    (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))
  have hE1 : ContDiff ℝ 1 (fun p : R3 => Real.exp (μ (xy2 p))) :=
    (hμ1.comp (contDiff_xy2.of_le le_top)).exp
  have hc1 : ContDiff ℝ 1 (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs1 : ContDiff ℝ 1 (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hm0 : ContDiff ℝ 1 (fun p : R3 => d2 0 μ (xy2 p)) :=
    (contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)
  have hm1 : ContDiff ℝ 1 (fun p : R3 => d2 1 μ (xy2 p)) :=
    (contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)
  have hh0 : ContDiff ℝ 1 h0 := ((hf.mul hg).mul hE1).mul hc1
  have hh1 : ContDiff ℝ 1 h1 := ((hf.mul hg).mul hE1).mul hs1
  have hh2 : ContDiff ℝ 1 h2 := ((hf.mul hg).mul hE1).mul ((hm0.neg.mul hs1).add (hm1.mul hc1))
  have hi0 := sm_ibp_0 (L := L) hh0 fun y θ => by
    obtain ⟨hp, hn⟩ := hvx y θ; simp [h0, hp, hn]
  have hi1 := sm_ibp_1 (L := L) hh1 fun x θ => by
    obtain ⟨hp, hn⟩ := hvy x θ; simp [h1, hp, hn]
  have hi2 := sm_ibp_2 (L := L) hh2 fun x y => by
    have hpi : mk3 x y Real.pi = mk3 x y (-Real.pi + 2 * Real.pi) := by congr 1; ring
    dsimp only [h2]
    have h2eq : ∀ a b c : ℝ, mk3 a b c 2 = c := fun _ _ _ => rfl
    rw [hpi, hper x y (-Real.pi), h2eq, h2eq, Real.sin_add_two_pi, Real.cos_add_two_pi]
    simp [xy2]
  have hpt : ∀ p : R3, dR 0 h0 p + dR 1 h1 p + dR 2 h2 p =
      (vfX μ f p * g p + f p * vfX μ g p) * Real.exp (2 * μ (xy2 p)) := fun p => by
    have hE_d : ∀ j : Fin 3, dR j (fun z => Real.exp (μ (xy2 z))) p =
        match j with
        | 0 => d2 0 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 1 => d2 1 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 2 => 0 := fun j => by
      have hd : DifferentiableAt ℝ (fun q : R2 => Real.exp (μ q)) (xy2 p) :=
        hμ1.exp.differentiable one_ne_zero (xy2 p)
      have h := dR_xy2_comp hd j
      have hch : ∀ k : Fin 2, d2 k (fun q => Real.exp (μ q)) (xy2 p) =
          d2 k μ (xy2 p) * Real.exp (μ (xy2 p)) := fun k => by
        have h1' : HasDerivAt (fun t : ℝ => Real.exp (μ (xy2 p + t • e2 k)))
            (d2 k (fun q => Real.exp (μ q)) (xy2 p)) 0 :=
          hasDerivAt_comp_line (v := e2 k) hd
        have hμd : HasDerivAt (fun t : ℝ => μ (xy2 p + t • e2 k)) (d2 k μ (xy2 p)) 0 :=
          hasDerivAt_comp_line (v := e2 k) (hμ1.differentiable one_ne_zero (xy2 p))
        exact h1'.unique (by simpa [zero_smul, add_zero, mul_comm] using hμd.exp)
      fin_cases j
      · simpa [hch 0] using h
      · simpa [hch 1] using h
      · exact h
    have hfg_d : DifferentiableAt ℝ (fun z => f z * g z) p :=
      (hf.mul hg).differentiable one_ne_zero p
    have hfge_d : DifferentiableAt ℝ (fun z => f z * g z * Real.exp (μ (xy2 z))) p :=
      hfg_d.mul (hE1.differentiable one_ne_zero p)
    have h0_eq : dR 0 h0 p =
        ((dR 0 f p * g p + f p * dR 0 g p) * Real.exp (μ (xy2 p)) +
          f p * g p * (d2 0 μ (xy2 p) * Real.exp (μ (xy2 p)))) * Real.cos (p 2) := by
      dsimp only [h0]
      rw [dR_mul hfge_d (hc1.differentiable one_ne_zero p) 0,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 0,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 0,
        hE_d 0, dR_cos_p2 0 p]
      simp
    have h1_eq : dR 1 h1 p =
        ((dR 1 f p * g p + f p * dR 1 g p) * Real.exp (μ (xy2 p)) +
          f p * g p * (d2 1 μ (xy2 p) * Real.exp (μ (xy2 p)))) * Real.sin (p 2) := by
      dsimp only [h1]
      rw [dR_mul hfge_d (hs1.differentiable one_ne_zero p) 1,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 1,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 1,
        hE_d 1, dR_sin_p2 1 p]
      simp
    have h2_eq : dR 2 h2 p =
        (dR 2 f p * g p + f p * dR 2 g p) * Real.exp (μ (xy2 p)) *
          (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) +
        f p * g p * Real.exp (μ (xy2 p)) *
          (-d2 0 μ (xy2 p) * Real.cos (p 2) - d2 1 μ (xy2 p) * Real.sin (p 2)) := by
      dsimp only [h2]
      have hα_d : DifferentiableAt ℝ (fun z : R3 =>
          -d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) p :=
        ((hm0.neg.mul hs1).add (hm1.mul hc1)).differentiable one_ne_zero p
      rw [dR_mul hfge_d hα_d 2,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 2,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 2,
        hE_d 2, mul_zero, add_zero,
        dR_add ((hm0.neg.mul hs1).differentiable one_ne_zero p)
          ((hm1.mul hc1).differentiable one_ne_zero p) 2,
        dR_mul (hm0.neg.differentiable one_ne_zero p) (hs1.differentiable one_ne_zero p) 2,
        dR_mul (hm1.differentiable one_ne_zero p) (hc1.differentiable one_ne_zero p) 2,
        dR_neg 2, dR_cos_p2 2 p, dR_sin_p2 2 p,
        dR_xy2_comp ((contDiff_d2 hμ 0).differentiable one_ne_zero (xy2 p)) 2,
        dR_xy2_comp ((contDiff_d2 hμ 1).differentiable one_ne_zero (xy2 p)) 2]
      simp only [↓reduceIte]; ring
    rw [h0_eq, h1_eq, h2_eq]
    unfold vfX
    have hexp_m : Real.exp (-μ (xy2 p)) * Real.exp (2 * μ (xy2 p)) = Real.exp (μ (xy2 p)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -((dR 0 f p * g p + f p * dR 0 g p) * Real.cos (p 2) +
      (dR 1 f p * g p + f p * dR 1 g p) * Real.sin (p 2) +
      (dR 2 f p * g p + f p * dR 2 g p) *
        (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))) * hexp_m
  -- Add the three zero triple integrals and identify with smInner (X f) g + smInner f (X g)
  have hsum_int : smInner L μ (vfX μ f) g + smInner L μ f (vfX μ g) = 0 := by
    have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
          fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
        funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; fun_prop
    have htr_add : ∀ {F G : R3 → ℝ}, Continuous F → Continuous G →
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            (F (mk3 x y θ) + G (mk3 x y θ))) =
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            F (mk3 x y θ)) +
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            G (mk3 x y θ)) := fun {F G} hF hG => by
      have hF3 : Continuous (fun p : (ℝ × ℝ) × ℝ => F (mk3 p.1.1 p.1.2 p.2)) := hF.comp hmk3
      have hG3 : Continuous (fun p : (ℝ × ℝ) × ℝ => G (mk3 p.1.1 p.1.2 p.2)) := hG.comp hmk3
      have cyF : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F (mk3 p.1 p.2 θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hF3 (-Real.pi) Real.pi
      have cyG : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, G (mk3 p.1 p.2 θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hG3 (-Real.pi) Real.pi
      have cxF : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
          ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyF (-L / 2) (L / 2)
      have cxG : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
          ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyG (-L / 2) (L / 2)
      rw [← intervalIntegral.integral_add (cxF.intervalIntegrable _ _) (cxG.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hyF : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ))
          volume (-L / 2) (L / 2) :=
        (cyF.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      have hyG : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ))
          volume (-L / 2) (L / 2) :=
        (cyG.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hyF hyG]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hθF : IntervalIntegrable (fun θ => F (mk3 x y θ)) volume (-Real.pi) Real.pi :=
        (hF3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      have hθG : IntervalIntegrable (fun θ => G (mk3 x y θ)) volume (-Real.pi) Real.pi :=
        (hG3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      exact intervalIntegral.integral_add hθF hθG
    have hd0c : Continuous (dR 0 h0) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp (hh0.continuous_fderiv one_ne_zero)
    have hd1c : Continuous (dR 1 h1) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hh1.continuous_fderiv one_ne_zero)
    have hd2c : Continuous (dR 2 h2) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hh2.continuous_fderiv one_ne_zero)
    have hXf_c : Continuous (vfX μ f) := (contDiff_vfX (n := 0) hμ1 hf).continuous
    have hXg_c : Continuous (vfX μ g) := (contDiff_vfX (n := 0) hμ1 hg).continuous
    have hE2_c : Continuous (fun p : R3 => Real.exp (2 * μ (xy2 p))) :=
      Real.continuous_exp.comp (continuous_const.mul (hμ1.continuous.comp contDiff_xy2.continuous))
    have hEq1 := htr_add (F := fun p => dR 0 h0 p + dR 1 h1 p) (G := dR 2 h2)
      (hd0c.add hd1c) hd2c
    have hEq2 := htr_add (F := dR 0 h0) (G := dR 1 h1) hd0c hd1c
    have hEq3 := htr_add
      (F := fun p => vfX μ f p * g p * Real.exp (2 * μ (xy2 p)))
      (G := fun p => f p * vfX μ g p * Real.exp (2 * μ (xy2 p)))
      ((hXf_c.mul hg.continuous).mul hE2_c) ((hf.continuous.mul hXg_c).mul hE2_c)
    have hcongr : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          (dR 0 h0 (mk3 x y θ) + dR 1 h1 (mk3 x y θ) + dR 2 h2 (mk3 x y θ))) =
        ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          (vfX μ f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (xy2 (mk3 x y θ))) +
            f (mk3 x y θ) * vfX μ g (mk3 x y θ) * Real.exp (2 * μ (xy2 (mk3 x y θ)))) :=
      intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by rw [hpt (mk3 x y θ)]; ring
    rw [hEq1, hEq2, hi0, hi1, hi2, add_zero, add_zero] at hcongr
    rw [hEq3] at hcongr
    unfold smInner
    have hxy_mk : ∀ x y θ, xy2 (mk3 x y θ) = mk2 x y := fun _ _ _ => rfl
    simp_rw [hxy_mk] at hcongr
    exact hcongr.symm
  linarith

/-- **Exact Skew-Adjointness of `X_⊥` wrt Liouville Measure `e^{2μ} dx dy dθ`:**
`⟪X_⊥ f, g⟫_μ = -⟪f, X_⊥ g⟫_μ` (identical zero-divergence proof as `X`!). -/
theorem smInner_Xperp_skew (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper : ∀ x y θ, f (mk3 x y (θ + 2 * Real.pi)) * g (mk3 x y (θ + 2 * Real.pi)) =
      f (mk3 x y θ) * g (mk3 x y θ))
    (hvx : ∀ y θ, f (mk3 (L / 2) y θ) * g (mk3 (L / 2) y θ) = 0 ∧
      f (mk3 (-L / 2) y θ) * g (mk3 (-L / 2) y θ) = 0)
    (hvy : ∀ x θ, f (mk3 x (L / 2) θ) * g (mk3 x (L / 2) θ) = 0 ∧
      f (mk3 x (-L / 2) θ) * g (mk3 x (-L / 2) θ) = 0) :
    smInner L μ (vfXperp μ f) g = -smInner L μ f (vfXperp μ g) := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  let h0 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) * (-Real.sin (p 2))
  let h1 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) * Real.cos (p 2)
  let h2 : R3 → ℝ := fun p => f p * g p * Real.exp (μ (xy2 p)) *
    (-(d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)))
  have hE1 : ContDiff ℝ 1 (fun p : R3 => Real.exp (μ (xy2 p))) :=
    (hμ1.comp (contDiff_xy2.of_le le_top)).exp
  have hc1 : ContDiff ℝ 1 (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs1 : ContDiff ℝ 1 (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hm0 : ContDiff ℝ 1 (fun p : R3 => d2 0 μ (xy2 p)) :=
    (contDiff_d2 hμ 0).comp (contDiff_xy2.of_le le_top)
  have hm1 : ContDiff ℝ 1 (fun p : R3 => d2 1 μ (xy2 p)) :=
    (contDiff_d2 hμ 1).comp (contDiff_xy2.of_le le_top)
  have hh0 : ContDiff ℝ 1 h0 := ((hf.mul hg).mul hE1).mul hs1.neg
  have hh1 : ContDiff ℝ 1 h1 := ((hf.mul hg).mul hE1).mul hc1
  have hh2 : ContDiff ℝ 1 h2 := ((hf.mul hg).mul hE1).mul ((hm0.mul hc1).add (hm1.mul hs1)).neg
  have hi0 := sm_ibp_0 (L := L) hh0 fun y θ => by
    obtain ⟨hp, hn⟩ := hvx y θ; simp [h0, hp, hn]
  have hi1 := sm_ibp_1 (L := L) hh1 fun x θ => by
    obtain ⟨hp, hn⟩ := hvy x θ; simp [h1, hp, hn]
  have hi2 := sm_ibp_2 (L := L) hh2 fun x y => by
    have hpi : mk3 x y Real.pi = mk3 x y (-Real.pi + 2 * Real.pi) := by congr 1; ring
    dsimp only [h2]
    have h2eq : ∀ a b c : ℝ, mk3 a b c 2 = c := fun _ _ _ => rfl
    rw [hpi, hper x y (-Real.pi), h2eq, h2eq, Real.sin_add_two_pi, Real.cos_add_two_pi]
    simp [xy2]
  have hpt : ∀ p : R3, dR 0 h0 p + dR 1 h1 p + dR 2 h2 p =
      (vfXperp μ f p * g p + f p * vfXperp μ g p) * Real.exp (2 * μ (xy2 p)) := fun p => by
    have hE_d : ∀ j : Fin 3, dR j (fun z => Real.exp (μ (xy2 z))) p =
        match j with
        | 0 => d2 0 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 1 => d2 1 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 2 => 0 := fun j => by
      have hd : DifferentiableAt ℝ (fun q : R2 => Real.exp (μ q)) (xy2 p) :=
        hμ1.exp.differentiable one_ne_zero (xy2 p)
      have h := dR_xy2_comp hd j
      have hch : ∀ k : Fin 2, d2 k (fun q => Real.exp (μ q)) (xy2 p) =
          d2 k μ (xy2 p) * Real.exp (μ (xy2 p)) := fun k => by
        have h1' : HasDerivAt (fun t : ℝ => Real.exp (μ (xy2 p + t • e2 k)))
            (d2 k (fun q => Real.exp (μ q)) (xy2 p)) 0 :=
          hasDerivAt_comp_line (v := e2 k) hd
        have hμd : HasDerivAt (fun t : ℝ => μ (xy2 p + t • e2 k)) (d2 k μ (xy2 p)) 0 :=
          hasDerivAt_comp_line (v := e2 k) (hμ1.differentiable one_ne_zero (xy2 p))
        exact h1'.unique (by simpa [zero_smul, add_zero, mul_comm] using hμd.exp)
      fin_cases j
      · simpa [hch 0] using h
      · simpa [hch 1] using h
      · exact h
    have hfg_d : DifferentiableAt ℝ (fun z => f z * g z) p :=
      (hf.mul hg).differentiable one_ne_zero p
    have hfge_d : DifferentiableAt ℝ (fun z => f z * g z * Real.exp (μ (xy2 z))) p :=
      hfg_d.mul (hE1.differentiable one_ne_zero p)
    have h0_eq : dR 0 h0 p =
        ((dR 0 f p * g p + f p * dR 0 g p) * Real.exp (μ (xy2 p)) +
          f p * g p * (d2 0 μ (xy2 p) * Real.exp (μ (xy2 p)))) * (-Real.sin (p 2)) := by
      dsimp only [h0]
      rw [dR_mul hfge_d (hs1.neg.differentiable one_ne_zero p) 0,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 0,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 0,
        hE_d 0, dR_neg 0, dR_sin_p2 0 p]
      simp
    have h1_eq : dR 1 h1 p =
        ((dR 1 f p * g p + f p * dR 1 g p) * Real.exp (μ (xy2 p)) +
          f p * g p * (d2 1 μ (xy2 p) * Real.exp (μ (xy2 p)))) * Real.cos (p 2) := by
      dsimp only [h1]
      rw [dR_mul hfge_d (hc1.differentiable one_ne_zero p) 1,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 1,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 1,
        hE_d 1, dR_cos_p2 1 p]
      simp
    have h2_eq : dR 2 h2 p =
        (dR 2 f p * g p + f p * dR 2 g p) * Real.exp (μ (xy2 p)) *
          (-(d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2))) +
        f p * g p * Real.exp (μ (xy2 p)) *
          (d2 0 μ (xy2 p) * Real.sin (p 2) - d2 1 μ (xy2 p) * Real.cos (p 2)) := by
      dsimp only [h2]
      have hβ_d : DifferentiableAt ℝ (fun z : R3 =>
          -(d2 0 μ (xy2 z) * Real.cos (z 2) + d2 1 μ (xy2 z) * Real.sin (z 2))) p :=
        ((hm0.mul hc1).add (hm1.mul hs1)).neg.differentiable one_ne_zero p
      rw [dR_mul hfge_d hβ_d 2,
        dR_mul hfg_d (hE1.differentiable one_ne_zero p) 2,
        dR_mul (hf.differentiable one_ne_zero p) (hg.differentiable one_ne_zero p) 2,
        hE_d 2, mul_zero, add_zero, dR_neg 2,
        dR_add ((hm0.mul hc1).differentiable one_ne_zero p)
          ((hm1.mul hs1).differentiable one_ne_zero p) 2,
        dR_mul (hm0.differentiable one_ne_zero p) (hc1.differentiable one_ne_zero p) 2,
        dR_mul (hm1.differentiable one_ne_zero p) (hs1.differentiable one_ne_zero p) 2,
        dR_cos_p2 2 p, dR_sin_p2 2 p,
        dR_xy2_comp ((contDiff_d2 hμ 0).differentiable one_ne_zero (xy2 p)) 2,
        dR_xy2_comp ((contDiff_d2 hμ 1).differentiable one_ne_zero (xy2 p)) 2]
      simp only [↓reduceIte]; ring
    rw [h0_eq, h1_eq, h2_eq]
    unfold vfXperp
    have hexp_m : Real.exp (-μ (xy2 p)) * Real.exp (2 * μ (xy2 p)) = Real.exp (μ (xy2 p)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -((dR 0 f p * g p + f p * dR 0 g p) * (-Real.sin (p 2)) +
      (dR 1 f p * g p + f p * dR 1 g p) * Real.cos (p 2) -
      (dR 2 f p * g p + f p * dR 2 g p) *
        (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2))) * hexp_m
  have hsum_int : smInner L μ (vfXperp μ f) g + smInner L μ f (vfXperp μ g) = 0 := by
    have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
          fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
        funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; fun_prop
    have htr_add : ∀ {F G : R3 → ℝ}, Continuous F → Continuous G →
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            (F (mk3 x y θ) + G (mk3 x y θ))) =
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            F (mk3 x y θ)) +
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            G (mk3 x y θ)) := fun {F G} hF hG => by
      have hF3 : Continuous (fun p : (ℝ × ℝ) × ℝ => F (mk3 p.1.1 p.1.2 p.2)) := hF.comp hmk3
      have hG3 : Continuous (fun p : (ℝ × ℝ) × ℝ => G (mk3 p.1.1 p.1.2 p.2)) := hG.comp hmk3
      have cyF : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F (mk3 p.1 p.2 θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hF3 (-Real.pi) Real.pi
      have cyG : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, G (mk3 p.1 p.2 θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hG3 (-Real.pi) Real.pi
      have cxF : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
          ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyF (-L / 2) (L / 2)
      have cxG : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
          ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyG (-L / 2) (L / 2)
      rw [← intervalIntegral.integral_add (cxF.intervalIntegrable _ _) (cxG.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hyF : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ))
          volume (-L / 2) (L / 2) :=
        (cyF.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      have hyG : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ))
          volume (-L / 2) (L / 2) :=
        (cyG.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hyF hyG]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hθF : IntervalIntegrable (fun θ => F (mk3 x y θ)) volume (-Real.pi) Real.pi :=
        (hF3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      have hθG : IntervalIntegrable (fun θ => G (mk3 x y θ)) volume (-Real.pi) Real.pi :=
        (hG3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      exact intervalIntegral.integral_add hθF hθG
    have hd0c : Continuous (dR 0 h0) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 0)).continuous.comp (hh0.continuous_fderiv one_ne_zero)
    have hd1c : Continuous (dR 1 h1) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hh1.continuous_fderiv one_ne_zero)
    have hd2c : Continuous (dR 2 h2) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hh2.continuous_fderiv one_ne_zero)
    have hXf_c : Continuous (vfXperp μ f) := (contDiff_vfXperp (n := 0) hμ1 hf).continuous
    have hXg_c : Continuous (vfXperp μ g) := (contDiff_vfXperp (n := 0) hμ1 hg).continuous
    have hE2_c : Continuous (fun p : R3 => Real.exp (2 * μ (xy2 p))) :=
      Real.continuous_exp.comp (continuous_const.mul (hμ1.continuous.comp contDiff_xy2.continuous))
    have hEq1 := htr_add (F := fun p => dR 0 h0 p + dR 1 h1 p) (G := dR 2 h2)
      (hd0c.add hd1c) hd2c
    have hEq2 := htr_add (F := dR 0 h0) (G := dR 1 h1) hd0c hd1c
    have hEq3 := htr_add
      (F := fun p => vfXperp μ f p * g p * Real.exp (2 * μ (xy2 p)))
      (G := fun p => f p * vfXperp μ g p * Real.exp (2 * μ (xy2 p)))
      ((hXf_c.mul hg.continuous).mul hE2_c) ((hf.continuous.mul hXg_c).mul hE2_c)
    have hcongr : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          (dR 0 h0 (mk3 x y θ) + dR 1 h1 (mk3 x y θ) + dR 2 h2 (mk3 x y θ))) =
        ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          (vfXperp μ f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (xy2 (mk3 x y θ))) +
            f (mk3 x y θ) * vfXperp μ g (mk3 x y θ) * Real.exp (2 * μ (xy2 (mk3 x y θ)))) :=
      intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by rw [hpt (mk3 x y θ)]; ring
    rw [hEq1, hEq2, hi0, hi1, hi2, add_zero, add_zero] at hcongr
    rw [hEq3] at hcongr
    unfold smInner
    have hxy_mk : ∀ x y θ, xy2 (mk3 x y θ) = mk2 x y := fun _ _ _ => rfl
    simp_rw [hxy_mk] at hcongr
    exact hcongr.symm
  linarith

private lemma isPestovAdmissible_vfV {L : ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hadm : IsPestovAdmissible L u) : IsPestovAdmissible L (vfV u) := by
  have hd_eq : ∀ x y θ : ℝ, vfV u (mk3 x y θ) = deriv (fun t => u (mk3 x y t)) θ := fun x y θ => by
    have hl : HasDerivAt (fun t : ℝ => mk3 x y t) (b3 2) θ := by
      have heq : (fun t : ℝ => mk3 x y t) = fun t => mk3 x y 0 + t • b3 2 := by
        funext t; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; simpa using (hasDerivAt_id θ).smul_const (b3 2) |>.const_add (mk3 x y 0)
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hl).deriv.symm
  refine ⟨fun x y θ => ?_, fun y θ => ?_, fun x θ => ?_⟩
  · rw [hd_eq, hd_eq]
    have hshift : (fun t => u (mk3 x y (t + 2 * Real.pi))) = fun t => u (mk3 x y t) :=
      funext fun t => hadm.1 x y t
    have hl2 : HasDerivAt (fun t : ℝ => mk3 x y t) (b3 2) (θ + 2 * Real.pi) := by
      have heq : (fun t : ℝ => mk3 x y t) = fun t => mk3 x y 0 + t • b3 2 := by
        funext t; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]
      simpa using (hasDerivAt_id (θ + 2 * Real.pi)).smul_const (b3 2) |>.const_add (mk3 x y 0)
    have h1 : HasDerivAt (fun t => u (mk3 x y t))
        (fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)) (b3 2)) (θ + 2 * Real.pi) :=
      (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (θ + 2 * Real.pi) hl2
    have h2 : HasDerivAt (fun t => u (mk3 x y (t + 2 * Real.pi)))
        (deriv (fun t => u (mk3 x y t)) (θ + 2 * Real.pi)) θ := by
      rw [h1.deriv]
      exact (h1.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))).congr_deriv (mul_one _)
    rw [hshift] at h2
    exact h2.deriv.symm
  · constructor
    · rw [hd_eq]; simp [(hadm.2.1 y · |>.1)]
    · rw [hd_eq]; simp [(hadm.2.1 y · |>.2)]
  · constructor
    · rw [hd_eq]; simp [(hadm.2.2 x · |>.1)]
    · rw [hd_eq]; simp [(hadm.2.2 x · |>.2)]

private lemma periodic_vfX {μ : R2 → ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) (x y θ : ℝ) :
    vfX μ u (mk3 x y (θ + 2 * Real.pi)) = vfX μ u (mk3 x y θ) := by
  have hd_per : ∀ j : Fin 3, dR j u (mk3 x y (θ + 2 * Real.pi)) = dR j u (mk3 x y θ) := fun j => by
    have hshift : (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) = u := funext fun p => by
      have hp : p = mk3 (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> simp [mk3]
      have hpa : p + (2 * Real.pi) • b3 2 = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [hpa, hper, ← hp]
    have hfd : fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)) = fderiv ℝ u (mk3 x y θ) := by
      have h1 : fderiv ℝ (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) (mk3 x y θ) =
          fderiv ℝ u (mk3 x y θ + (2 * Real.pi) • b3 2) :=
        ((hu.differentiable one_ne_zero _).hasFDerivAt.comp (mk3 x y θ)
          ((hasFDerivAt_id (mk3 x y θ)).add_const ((2 * Real.pi) • b3 2))).fderiv
      have hpa : mk3 x y θ + (2 * Real.pi) • b3 2 = mk3 x y (θ + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [hshift, hpa] at h1; exact h1.symm
    unfold dR; rw [hfd]
  unfold vfX
  rw [hd_per 0, hd_per 1, hd_per 2]
  simp [xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma periodic_vfXperp {μ : R2 → ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) (x y θ : ℝ) :
    vfXperp μ u (mk3 x y (θ + 2 * Real.pi)) = vfXperp μ u (mk3 x y θ) := by
  have hd_per : ∀ j : Fin 3, dR j u (mk3 x y (θ + 2 * Real.pi)) = dR j u (mk3 x y θ) := fun j => by
    have hshift : (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) = u := funext fun p => by
      have hp : p = mk3 (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> simp [mk3]
      have hpa : p + (2 * Real.pi) • b3 2 = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [hpa, hper, ← hp]
    have hfd : fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)) = fderiv ℝ u (mk3 x y θ) := by
      have h1 : fderiv ℝ (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) (mk3 x y θ) =
          fderiv ℝ u (mk3 x y θ + (2 * Real.pi) • b3 2) :=
        ((hu.differentiable one_ne_zero _).hasFDerivAt.comp (mk3 x y θ)
          ((hasFDerivAt_id (mk3 x y θ)).add_const ((2 * Real.pi) • b3 2))).fderiv
      have hpa : mk3 x y θ + (2 * Real.pi) • b3 2 = mk3 x y (θ + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [hshift, hpa] at h1; exact h1.symm
    unfold dR; rw [hfd]
  unfold vfXperp
  rw [hd_per 0, hd_per 1, hd_per 2]
  simp [xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **EXACT 2D PESTOV IDENTITY ON ANY CURVED CONFORMAL SURFACE `(M₀, g₀ = e^{2μ} I₂)`:**
for EVERY `C³` conformal exponent `μ` (ZERO curvature restriction!) and EVERY `C³` function
`u : S M₀ → ℝ` that is `2π`-periodic in `θ` and vanishes on `∂([-L/2, L/2]²) × S¹`,
`‖X (V u)‖_μ² + ‖X u‖_μ² - ∫∫∫ K (V u)² e^{2μ} = ‖V (X u)‖_μ²`,
where `K(x, y) = -e^{-2μ(x, y)} (∂₀² μ + ∂₁² μ)` is the exact Gaussian curvature! -/
theorem pestov_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u) :
    smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
        smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) =
      smNormSq L μ (vfV (vfX μ u)) := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hVu : ContDiff ℝ 2 (vfV u) := contDiff_dR (n := 2) hu 2
  have hVu1 : ContDiff ℝ 1 (vfV u) := hVu.of_le (by norm_num)
  have hXu : ContDiff ℝ 2 (vfX μ u) := contDiff_vfX (n := 2) hμ hu
  have hXu1 : ContDiff ℝ 1 (vfX μ u) := hXu.of_le (by norm_num)
  have hXpu : ContDiff ℝ 2 (vfXperp μ u) := contDiff_vfXperp (n := 2) hμ hu
  have hXpu1 : ContDiff ℝ 1 (vfXperp μ u) := hXpu.of_le (by norm_num)
  have hXVu_c : Continuous (vfX μ (vfV u)) := (contDiff_vfX (n := 0) hμ1 hVu1).continuous
  have hXpu_c : Continuous (vfXperp μ u) := hXpu.continuous
  have hXu_c : Continuous (vfX μ u) := hXu.continuous
  have hVu_c : Continuous (vfV u) := hVu.continuous
  have hK_c : Continuous (fun p : R3 => gaussCurv2D μ (xy2 p)) := by
    unfold gaussCurv2D
    have hE : Continuous (fun p : R3 => Real.exp (-2 * μ (xy2 p))) :=
      Real.continuous_exp.comp (continuous_const.mul (hμ1.continuous.comp contDiff_xy2.continuous))
    have h00 : Continuous (fun p : R3 => d2 0 (d2 0 μ) (xy2 p)) :=
      ((contDiff_d2 (n := 1) (contDiff_d2 (n := 2) hμ 0) 0).comp
        (contDiff_xy2.of_le le_top)).continuous
    have h11 : Continuous (fun p : R3 => d2 1 (d2 1 μ) (xy2 p)) :=
      ((contDiff_d2 (n := 1) (contDiff_d2 (n := 2) hμ 1) 1).comp
        (contDiff_xy2.of_le le_top)).continuous
    exact hE.neg.mul (h00.add h11)
  have hadmV := isPestovAdmissible_vfV hu1 hadm
  -- Step 1: ‖V X u‖² - ‖X V u‖² = ‖X_⊥ u‖² + 2 ⟪X V u, X_⊥ u⟫ (since V X u = X V u + X_⊥ u)
  have hVX_eq : vfV (vfX μ u) = fun p => vfX μ (vfV u) p + vfXperp μ u p := funext fun p => by
    linarith [isothermal_comm_VX hμ2 hu2 p]
  have hstep1 : smNormSq L μ (vfV (vfX μ u)) - smNormSq L μ (vfX μ (vfV u)) =
      smNormSq L μ (vfXperp μ u) + 2 * smInner L μ (vfX μ (vfV u)) (vfXperp μ u) := by
    unfold smNormSq
    have hadd_c : Continuous (fun p => vfX μ (vfV u) p + vfXperp μ u p) := hXVu_c.add hXpu_c
    rw [hVX_eq, smInner_add_left hμ.continuous hXVu_c hXpu_c hadd_c,
      smInner_add_right hμ.continuous hXVu_c hXVu_c hXpu_c,
      smInner_add_right hμ.continuous hXpu_c hXVu_c hXpu_c,
      smInner_symm L μ (vfXperp μ u) (vfX μ (vfV u))]
    ring
  -- Step 2: compute ⟪X V u, X_⊥ u⟫ via skew-adjointness + exact commutators!
  -- ⟪X V u, X_⊥ u⟫ = -⟪V u, X X_⊥ u⟫
  have h2a : smInner L μ (vfX μ (vfV u)) (vfXperp μ u) =
      -smInner L μ (vfV u) (vfX μ (vfXperp μ u)) :=
    smInner_X_skew L hμ2 hVu1 hXpu1
      (fun x y θ => by rw [hadmV.1 x y θ, periodic_vfXperp hu1 hadm.1 x y θ])
      (fun y θ => ⟨by simp [(hadmV.2.1 y θ).1], by simp [(hadmV.2.1 y θ).2]⟩)
      (fun x θ => ⟨by simp [(hadmV.2.2 x θ).1], by simp [(hadmV.2.2 x θ).2]⟩)
  -- X X_⊥ u = X_⊥ X u + K V u
  have hXXp : vfX μ (vfXperp μ u) =
      fun p => vfXperp μ (vfX μ u) p + gaussCurv2D μ (xy2 p) * vfV u p := funext fun p => by
    linarith [isothermal_comm_XXperp hμ2 hu2 p]
  have h2b : smInner L μ (vfV u) (vfX μ (vfXperp μ u)) =
      smInner L μ (vfV u) (vfXperp μ (vfX μ u)) +
        smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) := by
    have hKVu_c : Continuous (fun p => gaussCurv2D μ (xy2 p) * vfV u p) := hK_c.mul hVu_c
    rw [hXXp, smInner_add_right hμ.continuous hVu_c
      (contDiff_vfXperp (n := 0) hμ1 hXu1).continuous hKVu_c]
    unfold smWeightedSq; rw [smInner_symm L μ (vfV u) (fun p => gaussCurv2D μ (xy2 p) * vfV u p)]
  -- -⟪V u, X_⊥ X u⟫ = ⟪X_⊥ V u, X u⟫
  have h2c : -smInner L μ (vfV u) (vfXperp μ (vfX μ u)) =
      smInner L μ (vfXperp μ (vfV u)) (vfX μ u) := by
    have hs := smInner_Xperp_skew L hμ2 hVu1 hXu1
      (fun x y θ => by rw [hadmV.1 x y θ, periodic_vfX hu1 hadm.1 x y θ])
      (fun y θ => ⟨by simp [(hadmV.2.1 y θ).1], by simp [(hadmV.2.1 y θ).2]⟩)
      (fun x θ => ⟨by simp [(hadmV.2.2 x θ).1], by simp [(hadmV.2.2 x θ).2]⟩)
    linarith
  -- X_⊥ V u = V X_⊥ u + X u  (from [V, X_⊥] = -X)
  have hXpV : vfXperp μ (vfV u) = fun p => vfV (vfXperp μ u) p + vfX μ u p := funext fun p => by
    linarith [isothermal_comm_VXperp hμ2 hu2 p]
  have h2d : smInner L μ (vfXperp μ (vfV u)) (vfX μ u) =
      smInner L μ (vfV (vfXperp μ u)) (vfX μ u) + smNormSq L μ (vfX μ u) := by
    have hVXp_c : Continuous (vfV (vfXperp μ u)) := (contDiff_dR (n := 0) hXpu1 2).continuous
    rw [hXpV, smInner_add_left hμ.continuous hVXp_c hXu_c hXu_c]
    rfl
  -- ⟪V X_⊥ u, X u⟫ = -⟪X_⊥ u, V X u⟫ = -⟪X_⊥ u, X V u + X_⊥ u⟫ = -⟪X V u, X_⊥ u⟫ - ‖X_⊥ u‖²
  have h2e : smInner L μ (vfV (vfXperp μ u)) (vfX μ u) =
      -smInner L μ (vfX μ (vfV u)) (vfXperp μ u) - smNormSq L μ (vfXperp μ u) := by
    rw [smInner_V_skew L hμ1 hXpu1 hXu1 (periodic_vfXperp hu1 hadm.1) (periodic_vfX hu1 hadm.1),
      hVX_eq, smInner_add_right hμ.continuous hXpu_c hXVu_c hXpu_c,
      smInner_symm L μ (vfXperp μ u) (vfX μ (vfV u))]
    unfold smNormSq; ring
  -- Combine Steps 1 and 2:
  linarith

/-- **Unattenuated Geodesic X-Ray Injectivity on Non-Positively Curved Conformal Surfaces:**
if `K = -e^{-2μ} Δμ ≤ 0` on `[-L/2, L/2]²` and a `C³` Pestov-admissible function `u` solves the
transport equation `X u = -f(x, y)` (independent of `θ`), then `f = 0` on `[-L/2, L/2]²`! -/
theorem geodesic_xray_injective_nonpos_curv_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f : R2 → ℝ} (hf : Continuous f)
    (htrans : ∀ p : R3, vfX μ u p = -f (xy2 p)) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), f (mk2 x y) = 0 := by
  have hpestov := pestov_identity_2D L hμ hu hadm
  -- Since X u(x, y, θ) = -f(x, y) is independent of θ, V (X u) = 0 identically!
  have hVXu0 : vfV (vfX μ u) = 0 := funext fun p => by
    have hfn : vfX μ u = fun z => -f (xy2 z) := funext htrans
    rw [hfn]; unfold vfV dR
    have hconst : (fun t : ℝ => -f (xy2 (p + t • b3 2))) = fun _ => -f (xy2 p) := by
      funext t; congr 2; ext a; fin_cases a <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
    by_cases hd : DifferentiableAt ℝ (fun z : R3 => -f (xy2 z)) p
    · have h1 : HasDerivAt (fun t : ℝ => -f (xy2 (p + t • b3 2)))
          (fderiv ℝ (fun z : R3 => -f (xy2 z)) p (b3 2)) 0 :=
        hasDerivAt_comp_line (v := b3 2) hd
      have h2 : HasDerivAt (fun t : ℝ => -f (xy2 (p + t • b3 2))) 0 0 := by
        rw [hconst]; exact hasDerivAt_const 0 _
      exact h1.unique h2
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  have hrhs0 : smNormSq L μ (vfV (vfX μ u)) = 0 := by
    rw [hVXu0]; unfold smNormSq smInner; simp
  have hK_nonpos : smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) ≤ 0 := by
    unfold smWeightedSq smInner
    have hle : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
          gaussCurv2D μ (xy2 (mk3 x y θ)) * vfV u (mk3 x y θ) * vfV u (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y)) ≤ 0 := fun x hx y hy θ _ => by
      have hkx : gaussCurv2D μ (mk2 x y) ≤ 0 := hK x hx y hy
      have hsq : 0 ≤ vfV u (mk3 x y θ) * vfV u (mk3 x y θ) := mul_self_nonneg _
      have he : 0 ≤ Real.exp (2 * μ (mk2 x y)) := (Real.exp_pos _).le
      change gaussCurv2D μ (mk2 x y) * vfV u (mk3 x y θ) * vfV u (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y)) ≤ 0
      nlinarith [mul_nonneg hsq he]
    exact intervalIntegral_nonpos (by linarith) fun x hx =>
      intervalIntegral_nonpos (by linarith) fun y hy =>
      intervalIntegral_nonpos (by linarith [Real.pi_pos]) fun θ hθ => hle x hx y hy θ hθ
  have hXu0 : smNormSq L μ (vfX μ u) = 0 := by
    have h1 := smNormSq_nonneg hL μ (vfX μ (vfV u))
    have h2 := smNormSq_nonneg hL μ (vfX μ u)
    linarith
  -- Deduce f(x, y) = 0 on [-L/2, L/2]² from ∫∫ (2π) f(x, y)² e^{2μ(x, y)} dx dy = 0!
  have hf_int0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) = 0 := by
    unfold smNormSq smInner at hXu0
    have hsimp : ∀ x y θ : ℝ,
        vfX μ u (mk3 x y θ) * vfX μ u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := fun x y θ => by
      rw [htrans]; simp [xy2]; ring
    simp_rw [hsimp, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hXu0
    have hpi : Real.pi - -Real.pi ≠ 0 := by linarith [Real.pi_pos]
    exact (mul_eq_zero.mp hXu0).resolve_left hpi
  -- Nonneg continuous integrand on [-L/2, L/2]² with zero integral ⇒ f = 0 everywhere!
  let G : ℝ → ℝ → ℝ := fun x y => f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))
  have hG_c : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    have hmk : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
      have h : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 := by
        funext p; ext j
        fin_cases j <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
      rw [h]; fun_prop
    exact ((hf.comp hmk).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp hmk)))
  have hGx_c : Continuous (fun x => ∫ y in (-L / 2)..(L / 2), G x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_c _ _
  have hGx_0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∫ y in (-L / 2)..(L / 2), G x y = 0 :=
    eq_zero_on_Icc_of_intervalIntegral_eq_zero (by linarith) hGx_c
      (fun _ _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      hf_int0
  intro x hx y hy
  have hGxy_0 : G x y = 0 :=
    eq_zero_on_Icc_of_intervalIntegral_eq_zero (by linarith)
      (hG_c.comp ((continuous_const (y := x)).prodMk continuous_id))
      (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (hGx_0 x hx) y hy
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hGxy_0).resolve_right (Real.exp_pos _).ne')

/-- **Attenuated Geodesic X-Ray Injectivity for Small Attenuation (`|λ| < √2 / D`) Under `K ≤ 0`:**
if `K = -e^{-2μ} Δμ ≤ 0` on `[-L/2, L/2]²`, `u` is `C³` Pestov-admissible solving the attenuated
transport equation `X u + λ u = -f(x, y)` (independent of `θ`), geodesic-flow Poincaré holds
(`‖V u‖_μ² ≤ (D² / 2) ‖X V u‖_μ²` and `‖u‖_μ² ≤ (D² / 2) ‖X u‖_μ²`), and `λ² D² < 2`, then
`f = 0` identically on `[-L/2, L/2]²`! -/
theorem attenuated_xray_injective_small_param_2D {L D lam : ℝ} (hL : 0 < L)
    (hsmall : lam ^ 2 * D ^ 2 < 2)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)))
    (hpoinU : smNormSq L μ u ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u))
    {f : R2 → ℝ} (hf : Continuous f)
    (htrans : ∀ p : R3, vfX μ u p + lam * u p = -f (xy2 p)) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), f (mk2 x y) = 0 := by
  have hpestov := pestov_identity_2D L hμ hu hadm
  -- From X u = -f(x, y) - λ u, differentiate in θ: V (X u) = -λ V u!
  have hVXu_eq : vfV (vfX μ u) = fun p => (-lam) * vfV u p := funext fun p => by
    have hfn : vfX μ u = fun z => (-f (xy2 z)) - lam * u z := funext fun z => by
      linarith [htrans z]
    have hf_d : DifferentiableAt ℝ (fun z : R3 => -f (xy2 z)) p := by
      have heq : (fun z : R3 => -f (xy2 z)) = fun z => vfX μ u z + lam * u z := funext fun z =>
        (htrans z).symm
      rw [heq]
      exact ((contDiff_vfX (n := 1) (hμ.of_le (by norm_num))
          (hu.of_le (by norm_num))).differentiable one_ne_zero p).add
        (differentiableAt_const lam |>.mul (hu.differentiable (by norm_num) p))
    have hlu_d : DifferentiableAt ℝ (fun z : R3 => lam * u z) p :=
      (differentiableAt_const lam).mul (hu.differentiable (by norm_num) p)
    rw [hfn]; unfold vfV
    rw [dR_sub hf_d hlu_d 2]
    have hf0 : dR 2 (fun z : R3 => -f (xy2 z)) p = 0 := by
      have hconst : (fun t : ℝ => -f (xy2 (p + t • b3 2))) = fun _ => -f (xy2 p) := by
        funext t; congr 2; ext a; fin_cases a <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
      have h1 : HasDerivAt (fun t : ℝ => -f (xy2 (p + t • b3 2)))
          (dR 2 (fun z : R3 => -f (xy2 z)) p) 0 :=
        hasDerivAt_comp_line (v := b3 2) hf_d
      have h2 : HasDerivAt (fun t : ℝ => -f (xy2 (p + t • b3 2))) 0 0 := by
        rw [hconst]; exact hasDerivAt_const 0 _
      exact h1.unique h2
    have hlu : dR 2 (fun z : R3 => lam * u z) p = lam * dR 2 u p := by
      rw [dR_mul (differentiableAt_const lam) (hu.differentiable (by norm_num) p) 2]
      have hc0 : dR 2 (fun _ : R3 => lam) p = 0 := by unfold dR; simp
      rw [hc0, zero_mul, zero_add]
    rw [hf0, hlu]; ring
  have hrhs_eq : smNormSq L μ (vfV (vfX μ u)) = lam ^ 2 * smNormSq L μ (vfV u) := by
    unfold smNormSq
    rw [hVXu_eq, smInner_const_mul_left, smInner_const_mul_right]; ring
  have hK_nonpos : smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) ≤ 0 := by
    unfold smWeightedSq smInner
    exact intervalIntegral_nonpos (by linarith) fun x hx =>
      intervalIntegral_nonpos (by linarith) fun y hy =>
      intervalIntegral_nonpos (by linarith [Real.pi_pos]) fun θ _ => by
        have hkx : gaussCurv2D μ (mk2 x y) ≤ 0 := hK x hx y hy
        have hsq : 0 ≤ vfV u (mk3 x y θ) * vfV u (mk3 x y θ) := mul_self_nonneg _
        have he : 0 ≤ Real.exp (2 * μ (mk2 x y)) := (Real.exp_pos _).le
        change gaussCurv2D μ (mk2 x y) * vfV u (mk3 x y θ) * vfV u (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y)) ≤ 0
        nlinarith [mul_nonneg hsq he]
  have hXu_nn : 0 ≤ smNormSq L μ (vfX μ u) := smNormSq_nonneg hL μ (vfX μ u)
  have hXVu_nn : 0 ≤ smNormSq L μ (vfX μ (vfV u)) := smNormSq_nonneg hL μ (vfX μ (vfV u))
  have hcoef_pos : 0 < 1 - lam ^ 2 * D ^ 2 / 2 := by linarith
  have hcomb : (1 - lam ^ 2 * D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)) +
      smNormSq L μ (vfX μ u) ≤ 0 := by
    have hmul : lam ^ 2 * smNormSq L μ (vfV u) ≤
        (lam ^ 2 * D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)) := by
      have := mul_le_mul_of_nonneg_left hpoinV (sq_nonneg lam)
      linarith
    linarith
  have hXu0 : smNormSq L μ (vfX μ u) = 0 := by nlinarith
  have hu0_sq : smNormSq L μ u = 0 := by
    have hu_nn := smNormSq_nonneg hL μ u
    rw [hXu0, mul_zero] at hpoinU
    linarith
  -- Deduce ‖f‖_μ² = ‖X u + λ u‖_μ² ≤ 2 ‖X u‖_μ² + 2 λ² ‖u‖_μ² = 0!
  have hf_int0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) = 0 := by
    have hf_le : smNormSq L μ (fun p => f (xy2 p)) ≤
        2 * smNormSq L μ (vfX μ u) + 2 * lam ^ 2 * smNormSq L μ u := by
      have hfn_c : Continuous (fun p : R3 => vfX μ u p) :=
        (contDiff_vfX (n := 0) (hμ.of_le (by norm_num)) (hu.of_le (by norm_num))).continuous
      have hpt_le : ∀ p : R3, f (xy2 p) ^ 2 ≤ 2 * vfX μ u p ^ 2 + 2 * lam ^ 2 * u p ^ 2 :=
        fun p => by
          have ht : f (xy2 p) = -(vfX μ u p + lam * u p) := by linarith [htrans p]
          rw [ht]
          nlinarith [sq_nonneg (vfX μ u p - lam * u p)]
      have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
            fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
          funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; fun_prop
      have hE2_c : Continuous (fun p : R3 => Real.exp (2 * μ (xy2 p))) :=
        Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_xy2.continuous))
      have hRHS_eq : 2 * smNormSq L μ (vfX μ u) + 2 * lam ^ 2 * smNormSq L μ u =
          ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            (2 * vfX μ u (mk3 x y θ) ^ 2 + 2 * lam ^ 2 * u (mk3 x y θ) ^ 2) *
              Real.exp (2 * μ (mk2 x y)) := by
        have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
            2 * vfX μ u (mk3 p.1.1 p.1.2 p.2) ^ 2 * Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
          (continuous_const.mul ((hfn_c.comp hmk3).pow 2)).mul (hE2_c.comp hmk3)
        have hc2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
            2 * lam ^ 2 * u (mk3 p.1.1 p.1.2 p.2) ^ 2 * Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
          (continuous_const.mul ((hu.continuous.comp hmk3).pow 2)).mul (hE2_c.comp hmk3)
        have cy1 : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
            2 * vfX μ u (mk3 p.1 p.2 θ) ^ 2 * Real.exp (2 * μ (mk2 p.1 p.2))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1
            (-Real.pi) Real.pi
        have cy2 : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
            2 * lam ^ 2 * u (mk3 p.1 p.2 θ) ^ 2 * Real.exp (2 * μ (mk2 p.1 p.2))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2
            (-Real.pi) Real.pi
        have cx1 : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            2 * vfX μ u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            cy1 (-L / 2) (L / 2)
        have cx2 : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            2 * lam ^ 2 * u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            cy2 (-L / 2) (L / 2)
        unfold smNormSq smInner
        simp_rw [← intervalIntegral.integral_const_mul]
        have heq1 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
              2 * (vfX μ u (mk3 x y θ) * vfX μ u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))) =
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
              2 * vfX μ u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)) :=
          intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
            intervalIntegral.integral_congr fun θ _ => by ring
        have heq2 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
              2 * lam ^ 2 * (u (mk3 x y θ) * u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))) =
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
              2 * lam ^ 2 * u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)) :=
          intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
            intervalIntegral.integral_congr fun θ _ => by ring
        rw [heq1, heq2,
          ← intervalIntegral.integral_add (cx1.intervalIntegrable _ _) (cx2.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hy1 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
            2 * vfX μ u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)))
            volume (-L / 2) (L / 2) :=
          (cy1.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
        have hy2 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
            2 * lam ^ 2 * u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)))
            volume (-L / 2) (L / 2) :=
          (cy2.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hy1 hy2]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have hθ1 : IntervalIntegrable (fun θ =>
            2 * vfX μ u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)))
            volume (-Real.pi) Real.pi :=
          (hc1.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
        have hθ2 : IntervalIntegrable (fun θ =>
            2 * lam ^ 2 * u (mk3 x y θ) ^ 2 * Real.exp (2 * μ (mk2 x y)))
            volume (-Real.pi) Real.pi :=
          (hc2.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hθ1 hθ2]
        refine intervalIntegral.integral_congr fun θ _ => by ring
      rw [hRHS_eq]; unfold smNormSq smInner
      have hL_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          f (xy2 (mk3 p.1.1 p.1.2 p.2)) * f (xy2 (mk3 p.1.1 p.1.2 p.2)) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        (((hf.comp (contDiff_xy2.continuous.comp hmk3)).mul
          (hf.comp (contDiff_xy2.continuous.comp hmk3))).mul (hE2_c.comp hmk3))
      have hR_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          (2 * vfX μ u (mk3 p.1.1 p.1.2 p.2) ^ 2 + 2 * lam ^ 2 * u (mk3 p.1.1 p.1.2 p.2) ^ 2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        (((continuous_const.mul ((hfn_c.comp hmk3).pow 2)).add
          (continuous_const.mul ((hu.continuous.comp hmk3).pow 2))).mul (hE2_c.comp hmk3))
      have cyL : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
          f (xy2 (mk3 p.1 p.2 θ)) * f (xy2 (mk3 p.1 p.2 θ)) * Real.exp (2 * μ (mk2 p.1 p.2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hL_c
          (-Real.pi) Real.pi
      have cyR : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
          (2 * vfX μ u (mk3 p.1 p.2 θ) ^ 2 + 2 * lam ^ 2 * u (mk3 p.1 p.2 θ) ^ 2) *
            Real.exp (2 * μ (mk2 p.1 p.2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hR_c
          (-Real.pi) Real.pi
      have cxL : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          f (xy2 (mk3 x y θ)) * f (xy2 (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyL (-L / 2) (L / 2)
      have cxR : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          (2 * vfX μ u (mk3 x y θ) ^ 2 + 2 * lam ^ 2 * u (mk3 x y θ) ^ 2) *
            Real.exp (2 * μ (mk2 x y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyR (-L / 2) (L / 2)
      refine intervalIntegral.integral_mono_on (by linarith) (cxL.intervalIntegrable _ _)
        (cxR.intervalIntegrable _ _) fun x _ =>
        intervalIntegral.integral_mono_on (by linarith)
          ((cyL.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
          ((cyR.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
          fun y _ =>
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hL_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable
            _ _)
          ((hR_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable
            _ _)
          fun θ _ => by
            dsimp only
            have h1 := mul_le_mul_of_nonneg_right (hpt_le (mk3 x y θ))
              (Real.exp_pos (2 * μ (mk2 x y))).le
            simpa [sq] using h1
    rw [hXu0, hu0_sq, mul_zero, mul_zero, add_zero] at hf_le
    have hf_0 : smNormSq L μ (fun p => f (xy2 p)) = 0 :=
      le_antisymm hf_le (smNormSq_nonneg hL μ _)
    unfold smNormSq smInner at hf_0
    have hsimp : ∀ x y θ : ℝ,
        f (xy2 (mk3 x y θ)) * f (xy2 (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y)) =
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := fun x y θ => by simp [xy2, sq]
    simp_rw [hsimp, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hf_0
    have hpi : Real.pi - -Real.pi ≠ 0 := by linarith [Real.pi_pos]
    exact (mul_eq_zero.mp hf_0).resolve_left hpi
  let G : ℝ → ℝ → ℝ := fun x y => f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))
  have hG_c : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    have hmk : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
      have h : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 := by
        funext p; ext j
        fin_cases j <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
      rw [h]; fun_prop
    exact ((hf.comp hmk).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp hmk)))
  have hGx_c : Continuous (fun x => ∫ y in (-L / 2)..(L / 2), G x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_c _ _
  have hGx_0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∫ y in (-L / 2)..(L / 2), G x y = 0 :=
    eq_zero_on_Icc_of_intervalIntegral_eq_zero (by linarith) hGx_c
      (fun _ _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      hf_int0
  intro x hx y hy
  have hGxy_0 : G x y = 0 :=
    eq_zero_on_Icc_of_intervalIntegral_eq_zero (by linarith)
      (hG_c.comp ((continuous_const (y := x)).prodMk continuous_id))
      (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (hGx_0 x hx) y hy
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hGxy_0).resolve_right (Real.exp_pos _).ne')

end PestovIdentity2D

/-! ## Section 5: Paley–Wiener entire analyticity in `λ` & curved-manifold DKSU capstone -/

section PaleyWienerAndCurvedDKSU

/-- Partial Fourier transform in the Euclidean Carleman coordinate `x₀ ∈ [-L/2, L/2]`:
`q̂₀(λ, y) = ∫_{-L/2}^{L/2} exp(i λ x₀) f(x₀, y₀, y₁) dx₀`. -/
noncomputable def partialFourierX0 (L : ℝ) (f : R3 → ℂ) (lam : ℝ) (y : R2) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2),
    Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * f (mk3 x₀ (y 0) (y 1))

/-- **Paley–Wiener Entire Real-Analyticity in `λ`:**
for any continuous `f : R3 → ℂ` and any fixed transversal point `y : R2`, the partial Fourier
transform `lam ↦ partialFourierX0 L f lam y` is real-analytic everywhere on `ℝ`
(`AnalyticOnNhd ℝ ... Set.univ`) via explicit globally convergent power series! -/
theorem partialFourierX0_analytic {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f) (y : R2) :
    AnalyticOnNhd ℝ (fun lam : ℝ => partialFourierX0 L f lam y) Set.univ := by
  -- Prove AnalyticAt ℝ at every λ₀ ∈ ℝ via explicit centered power series!
  intro lam₀ _
  let g : ℝ → ℂ := fun x₀ =>
    Complex.exp (Complex.I * ((lam₀ * x₀ : ℝ) : ℂ)) * f (mk3 x₀ (y 0) (y 1))
  have hg_c : Continuous g :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
      (hf.comp (contDiff_mk3 (n := 0) contDiff_id contDiff_const contDiff_const).continuous)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -L / 2) (b := L / 2)).exists_bound_of_continuousOn hg_c.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hg_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ‖g x₀‖ ≤ M₀ := fun x₀ hx =>
    (hM x₀ hx).trans (le_max_left _ _)
  let c : ℕ → ℂ := fun n =>
    (Complex.I ^ n / (Nat.factorial n : ℂ)) * ∫ x₀ in (-L / 2)..(L / 2), ((x₀ ^ n : ℝ) : ℂ) * g x₀
  -- Define FormalMultilinearSeries on ℝ → ℂ with coefficients c n
  let p : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hc_bd : ∀ n : ℕ, ‖c n‖ ≤ L * M₀ * (L / 2) ^ n / (Nat.factorial n : ℝ) := fun n => by
    dsimp only [c]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
    have hint_bd : ‖∫ x₀ in (-L / 2)..(L / 2), ((x₀ ^ n : ℝ) : ℂ) * g x₀‖ ≤
        ((L / 2) ^ n * M₀) * |L / 2 - -L / 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x₀ hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hx_icc : x₀ ∈ Set.Icc (-L / 2) (L / 2) := ⟨hx.1.le, hx.2⟩
        have habs : |x₀| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx_icc.1], hx_icc.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs n) (hg_bd x₀ hx_icc)
          (norm_nonneg _) (by positivity)
    have hlen : |L / 2 - -L / 2| = L := by rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]
    rw [hlen] at hint_bd
    calc (1 / (Nat.factorial n : ℝ)) * ‖∫ x₀ in (-L / 2)..(L / 2), ((x₀ ^ n : ℝ) : ℂ) * g x₀‖
        ≤ (1 / (Nat.factorial n : ℝ)) * (((L / 2) ^ n * M₀) * L) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = L * M₀ * (L / 2) ^ n / (Nat.factorial n : ℝ) := by ring
  -- Radius of convergence ≥ 1 suffices for AnalyticAt ℝ!
  refine ⟨p, 1, ?_⟩
  refine ⟨FormalMultilinearSeries.le_radius_of_bound p (L * M₀ * Real.exp (L / 2)) fun n => ?_,
    zero_lt_one, fun {h} _ => ?_⟩
  · have hpn : ‖p n‖ = ‖c n‖ := by simp [p]
    rw [hpn, NNReal.coe_one, one_pow, mul_one]
    have hpow : (L / 2) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (L / 2) :=
      Real.pow_div_factorial_le_exp (L / 2) (by positivity) n
    calc ‖c n‖ ≤ L * M₀ * (L / 2) ^ n / (Nat.factorial n : ℝ) := hc_bd n
      _ = (L * M₀) * ((L / 2) ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ (L * M₀) * Real.exp (L / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
  · -- Show HasSum (fun n => p n (fun _ => h)) (partialFourierX0 L f (lam₀ + h) y)
    have hterm : ∀ n : ℕ, p n (fun _ => h) =
        ∫ x₀ in (-L / 2)..(L / 2),
          ((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀ := fun n => by
      have h1 : p n (fun _ => h) = (h ^ n) • c n := by
        simp [p, ContinuousMultilinearMap.mkPiRing_apply]
      rw [h1, Complex.real_smul]
      dsimp only [c]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x₀ _ => ?_
      push_cast; rw [mul_pow, mul_pow]; ring
    simp_rw [hterm]
    -- Apply dominated convergence for series of interval integrals!
    have hsum_exp : ∀ x₀ ∈ Set.uIcc (-L / 2) (L / 2),
        HasSum (fun n : ℕ => ((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀)
          (Complex.exp (Complex.I * ((h * x₀ : ℝ) : ℂ)) * g x₀) := fun x₀ _ => by
      have he := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * ((h * x₀ : ℝ) : ℂ))).mul_right
        (g x₀)
      simpa only [smul_eq_mul, mul_comm, div_eq_inv_mul, ← Complex.exp_eq_exp_ℂ] using he
    have hshift : partialFourierX0 L f (lam₀ + h) y =
        ∫ x₀ in (-L / 2)..(L / 2), Complex.exp (Complex.I * ((h * x₀ : ℝ) : ℂ)) * g x₀ := by
      unfold partialFourierX0; dsimp only [g]
      refine intervalIntegral.integral_congr fun x₀ _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hshift]
    have hterm_norm : ∀ n : ℕ, ∀ x₀ ∈ Set.uIoc (-L / 2) (L / 2),
        ‖((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀‖ ≤
          M₀ * (|h| * (L / 2)) ^ n / (Nat.factorial n : ℝ) := fun n x₀ hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_icc : x₀ ∈ Set.Icc (-L / 2) (L / 2) := ⟨hx.1.le, hx.2⟩
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_natCast]
      have h1 : (|h| * |x₀|) ^ n ≤ (|h| * (L / 2)) ^ n :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx_icc.1], hx_icc.2⟩) (abs_nonneg h))
          n
      calc (|h| * |x₀|) ^ n / (Nat.factorial n : ℝ) * ‖g x₀‖
          ≤ (|h| * (L / 2)) ^ n / (Nat.factorial n : ℝ) * M₀ :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) (hg_bd x₀ hx_icc)
              (norm_nonneg _) (by positivity)
        _ = M₀ * (|h| * (L / 2)) ^ n / (Nat.factorial n : ℝ) := by ring
    have hint_tsum : HasSum (fun n : ℕ => ∫ x₀ in Set.Ioc (-L / 2) (L / 2),
          ((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀)
        (∫ x₀ in Set.Ioc (-L / 2) (L / 2),
          Complex.exp (Complex.I * ((h * x₀ : ℝ) : ℂ)) * g x₀) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-L / 2) (L / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hF : ∀ n : ℕ, AEStronglyMeasurable
          (fun x₀ => ((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀)
          (volume.restrict (Set.Ioc (-L / 2) (L / 2))) := fun n =>
        (((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))).pow n).div_const _
          |>.mul hg_c).aestronglyMeasurable
      exact MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioc (-L / 2) (L / 2)))
        (F := fun n x₀ => ((Complex.I * ((h * x₀ : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) * g x₀)
        (f := fun x₀ => Complex.exp (Complex.I * ((h * x₀ : ℝ) : ℂ)) * g x₀)
        (bound := fun n _ => M₀ * (|h| * (L / 2)) ^ n / (Nat.factorial n : ℝ))
        hF
        (fun n => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₀ hx₀
          exact hterm_norm n x₀ (by rwa [Set.uIoc_of_le (by linarith)]))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₀ _
          have h1 := (Real.summable_pow_div_factorial (|h| * (L / 2))).mul_left M₀
          simpa only [mul_div_assoc] using h1)
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₀ hx₀
          exact hsum_exp x₀ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hx₀.1.le, hx₀.2⟩))
    simpa only [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)] using hint_tsum

/-- **Small-Interval Partial Fourier Uniqueness (`|λ| < ε` ⇒ `f = 0` on `[-L/2, L/2]`):**
if `f : R3 → ℂ` is continuous and `partialFourierX0 L f lam y = 0` for all `|lam| < ε` (`ε > 0`),
then `f (mk3 x₀ (y 0) (y 1)) = 0` for EVERY `x₀ ∈ [-L/2, L/2]`! -/
theorem partialFourierX0_eq_zero_of_small_interval {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {f : R3 → ℂ} (hf : Continuous f) (y : R2)
    (hvan : ∀ lam : ℝ, |lam| < ε → partialFourierX0 L f lam y = 0) :
    ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), f (mk3 x₀ (y 0) (y 1)) = 0 := by
  -- Step 1: analytic continuation from (-ε, ε) to all of ℝ!
  have han : AnalyticOnNhd ℝ (fun lam : ℝ => partialFourierX0 L f lam y) Set.univ :=
    partialFourierX0_analytic hL hf y
  have hev0 : (fun lam : ℝ => partialFourierX0 L f lam y) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with lam hlam
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
    exact hvan lam hlam
  have hall0 : ∀ lam : ℝ, partialFourierX0 L f lam y = 0 := fun lam =>
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) hev0
      (Set.mem_univ lam)
  -- Step 2: 1D Fourier inversion on g := (Ioc (-L/2) (L/2)).indicator (fun x₀ => f(mk3 x₀ y₀ y₁))!
  let g : ℝ → ℂ := (Set.Ioc (-L / 2) (L / 2)).indicator (fun x₀ => f (mk3 x₀ (y 0) (y 1)))
  have hf_line : Continuous (fun x₀ : ℝ => f (mk3 x₀ (y 0) (y 1))) :=
    hf.comp (contDiff_mk3 (n := 0) contDiff_id contDiff_const contDiff_const).continuous
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hf_line.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hFg0 : 𝓕 g = 0 := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • g x) =
        (Set.Ioc (-L / 2) (L / 2)).indicator
          (fun x => Complex.exp (Complex.I * (((-2 * Real.pi * ξ) * x : ℝ) : ℂ)) *
            f (mk3 x (y 0) (y 1))) := by
      funext x; dsimp only [g]; rw [smul_eq_mul]
      by_cases hx : x ∈ Set.Ioc (-L / 2) (L / 2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
    exact hall0 (-2 * Real.pi * ξ)
  -- At interior x₀ ∈ (-L/2, L/2), g is continuous, so fourierInv_fourier_eq gives g x₀ = 0!
  have hint0 : ∀ x₀ ∈ Set.Ioo (-L / 2) (L / 2), f (mk3 x₀ (y 0) (y 1)) = 0 := fun x₀ hx₀ => by
    have hcont_at : ContinuousAt g x₀ := by
      have hev : g =ᶠ[𝓝 x₀] fun x => f (mk3 x (y 0) (y 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
        exact Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hx) _
      exact (hf_line.continuousAt).congr hev.symm
    have hinv := hg_int.fourierInv_fourier_eq (by rw [hFg0]; exact integrable_zero _ _ _) hcont_at
    rw [hFg0] at hinv
    have h0 : (𝓕⁻ (0 : ℝ → ℂ)) x₀ = 0 := by
      rw [Real.fourierInv_eq]; simp
    rw [h0] at hinv
    simpa [g, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hx₀)] using hinv.symm
  -- Extend from (-L/2, L/2) to [-L/2, L/2] by continuity!
  intro x₀ hx₀
  have hcl : x₀ ∈ closure (Set.Ioo (-L / 2) (L / 2)) := by
    rw [closure_Ioo (by linarith)]; exact hx₀
  exact (isClosed_eq hf_line continuous_const).closure_subset_iff.mpr hint0 hcl

/-- **Full Curved-Manifold DKSU (2009) 3D Anisotropic Calderón Conformal Uniqueness Theorem:**
on a curved 3D CTA manifold `g = dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²)` with non-positive transversal
Gaussian curvature `K = -e^{-2μ} Δμ ≤ 0`:
if two positive `C²` conformal factors `c₁, c₂` agree on `∂Q_L`, and for every small frequency
`|λ| < ε` (`ε ≤ √2 / D`) the real and imaginary parts of `partialFourierX0 L (q₁ - q₂) λ` lie
in the range of the attenuated geodesic transport operator `X + λ` on Pestov-admissible `C³`
functions (with geodesic-flow Poincaré constant `D`, the exact Pestov encoding of vanishing
attenuated geodesic X-ray transform `I_{g₀, -λ}((q₁ - q₂)^{x₀}(λ, ·)) = 0`), then
**`c₁(x) = c₂(x)` identically for EVERY `x ∈ Q_L`**! -/
theorem dksu_curved_anisotropic_calderon_3D_uniqueness {L D ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hεD : ε ^ 2 * D ^ 2 ≤ 2)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y))
    (hpot_trans : ∀ lam : ℝ, |lam| < ε →
      (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
        smNormSq L μ (vfV u_re) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
        smNormSq L μ u_re ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
        ∀ p : R3, vfX μ u_re p + lam * u_re p =
          -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (xy2 p)).re) ∧
      (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
        smNormSq L μ (vfV u_im) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
        smNormSq L μ u_im ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
        ∀ p : R3, vfX μ u_im p + lam * u_im p =
          -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (xy2 p)).im)) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  let dq : R3 → ℂ := fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x
  have hpot_cont : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      Continuous (ctaPotential μ c) := fun {c} hc hcpos => by
    unfold ctaPotential ctaLaplacian
    have hs := contDiff_realCondSqrt hc hcpos
    have h00 := continuous_dirDeriv b3 0 (contDiff_dirDeriv b3 0 hs)
    have h11 := continuous_dirDeriv b3 1 (contDiff_dirDeriv b3 1 hs)
    have h22 := continuous_dirDeriv b3 2 (contDiff_dirDeriv b3 2 hs)
    have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
    exact (h00.add (hexp.mul (h11.add h22))).div hs.continuous (realCondSqrt_ne_zero hcpos)
  have hdq_c : Continuous dq := (hpot_cont hc₁ hc₁pos).sub (hpot_cont hc₂ hc₂pos)
  have hpf_c : ∀ lam : ℝ, Continuous (fun y : R2 => partialFourierX0 L dq lam y) := fun lam => by
    unfold partialFourierX0
    have harg : Continuous (fun p : R2 × ℝ =>
        Complex.exp (Complex.I * ((lam * p.2 : ℝ) : ℂ)) * dq (mk3 p.2 (p.1 0) (p.1 1))) := by
      have hmk : Continuous (fun p : R2 × ℝ => mk3 p.2 (p.1 0) (p.1 1)) := by
        have h : (fun p : R2 × ℝ => mk3 p.2 (p.1 0) (p.1 1)) =
            fun p => p.2 • b3 0 + p.1 0 • b3 1 + p.1 1 • b3 2 := by
          funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [h]; fun_prop
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul
          (hdq_c.comp hmk)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' harg _ _
  -- Step 1: 2D Pestov attenuated X-ray injectivity kills partialFourierX0 dq lam y for |lam| < ε!
  have hpf0 : ∀ lam : ℝ, |lam| < ε → ∀ y : R2,
      y 0 ∈ Set.Icc (-L / 2) (L / 2) → y 1 ∈ Set.Icc (-L / 2) (L / 2) →
      partialFourierX0 L dq lam y = 0 := fun lam hlam y hy0 hy1 => by
    have hsmall : lam ^ 2 * D ^ 2 < 2 := by
      have hlam2 : lam ^ 2 < ε ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hε])
      nlinarith [sq_nonneg D]
    obtain ⟨⟨u_re, hu_re, hadm_re, hpV_re, hpU_re, htr_re⟩,
      ⟨u_im, hu_im, hadm_im, hpV_im, hpU_im, htr_im⟩⟩ := hpot_trans lam hlam
    have hre0 := attenuated_xray_injective_small_param_2D hL hsmall hμ hK hu_re hadm_re hpV_re
      hpU_re (Complex.continuous_re.comp (hpf_c lam)) htr_re (y 0) hy0 (y 1) hy1
    have him0 := attenuated_xray_injective_small_param_2D hL hsmall hμ hK hu_im hadm_im hpV_im
      hpU_im (Complex.continuous_im.comp (hpf_c lam)) htr_im (y 0) hy0 (y 1) hy1
    have hy_eq : mk2 (y 0) (y 1) = y := by ext j; fin_cases j <;> simp [mk2]
    rw [hy_eq] at hre0 him0
    exact Complex.ext hre0 him0
  -- Step 2: Paley-Wiener entire analyticity in λ ⇒ dq = 0 on Q_L!
  have hq_eq : ∀ x ∈ boxSetND b3 L, ctaPotential μ c₁ x = ctaPotential μ c₂ x := fun x hx => by
    have hcx : ∀ k : Fin 3, x k ∈ Set.Icc (-L / 2) (L / 2) := fun k => by
      have hk := hx k
      have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at hk; exact Set.Ioc_subset_Icc_self hk
    have hdq0 := partialFourierX0_eq_zero_of_small_interval hL hε hdq_c (yz2 x)
      (fun lam hlam => hpf0 lam hlam (yz2 x) (hcx 1) (hcx 2)) (x 0) (hcx 0)
    have hmk_x : mk3 (x 0) (yz2 x 0) (yz2 x 1) = x := by ext j; fin_cases j <;> simp [mk3, yz2]
    rw [hmk_x] at hdq0
    exact sub_eq_zero.mp hdq0
  -- Step 3: Curved CTA conformal uniqueness ⇒ c₁ = c₂ on Q_L!
  exact cta_conformal_uniqueness_3D hL (hμ.of_le (by norm_num)) hc₁ hc₂ hc₁pos hc₂pos hbdry hq_eq

/-- **CURVED-MANIFOLD DKSU (2009) 3D ANISOTROPIC CALDERÓN + 2D PESTOV CAPSTONE (AH34):**
bundles all five core pillars:
1. Exact curved 3D CTA Liouville conjugation (`cta_liouville_eq`),
2. Exact zero-commutator curved Carleman estimate (`cta_carleman_L2_est_3D`, `L / (4 |τ|)`) &
   unconditional weak `L²` CGO existence (`cta_carleman_weak_cgo_exists_3D`),
3. Curved Jacobi/Riccati Gaussian beam cross-section cancellation
   (`gaussian_beam_cross_section_cancel`),
4. Exact 2D Pestov identity on curved conformal surfaces (`pestov_identity_2D`),
5. Full curved-manifold DKSU 3D anisotropic Calderón conformal uniqueness
   (`dksu_curved_anisotropic_calderon_3D_uniqueness`). -/
theorem dksu_curved_anisotropic_calderon_3D_capstone :
    (∀ {μ : R2 → ℝ}, ContDiff ℝ 2 μ → ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      ∀ {v : R3 → ℂ}, ContDiff ℝ 2 v → ∀ x : R3,
        divAnisoOpND b3 (ctaAnisoMat μ c) (fun y => v y / realCondSqrt c y) x =
          realCondSqrt c x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
            (ctaLaplacian μ v x - ctaPotential μ c x * v x)) ∧
    (∀ {L : ℝ}, 0 < L → ∀ {μ : R2 → ℝ}, ContDiff ℝ 2 μ → ∀ {τ : ℝ}, τ ≠ 0 →
      ∀ {w : R3 → ℂ}, ContDiff ℝ 3 w → VanishesCarlemanBdry L w →
        ∫ x in boxSetND b3 L, ‖w x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
          (L ^ 2 / (16 * τ ^ 2)) *
            ∫ x in boxSetND b3 L, ‖ctaCarlemanOp μ τ w x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ∧
    (∀ {K : ℝ → ℝ} {y : ℝ → ℂ}, ContDiff ℝ 2 y →
      (∀ t, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0) →
      y 0 = 1 → deriv y 0 = Complex.I → ∀ {τ : ℝ}, 0 < τ → ∀ lam t : ℝ,
        ((Real.sqrt τ : ℝ) : ℂ) *
          ∫ s : ℝ, gbAmp (fun u => deriv y u / y u) lam t *
              star (gbAmp (fun u => deriv y u / y u) 0 t) *
              ((Real.exp (-(τ * (deriv y t / y t).im * s ^ 2)) : ℝ) : ℂ) =
          ((Real.sqrt Real.pi * Real.exp (-lam * t) : ℝ) : ℂ)) ∧
    (∀ (L : ℝ) {μ : R2 → ℝ}, ContDiff ℝ 3 μ → ∀ {u : R3 → ℝ}, ContDiff ℝ 3 u →
      IsPestovAdmissible L u →
        smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
            smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) =
          smNormSq L μ (vfV (vfX μ u))) ∧
    (∀ {L D ε : ℝ}, 0 < L → 0 < ε → ε ^ 2 * D ^ 2 ≤ 2 →
      ∀ {μ : R2 → ℝ}, ContDiff ℝ 3 μ →
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ {c₁ c₂ : R3 → ℝ}, ContDiff ℝ 2 c₁ → ContDiff ℝ 2 c₂ →
      (∀ x, 0 < c₁ x) → (∀ x, 0 < c₂ x) →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
        c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y)) →
      (∀ lam : ℝ, |lam| < ε →
        (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
          smNormSq L μ (vfV u_re) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
          smNormSq L μ u_re ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
          ∀ p : R3, vfX μ u_re p + lam * u_re p =
            -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
              (xy2 p)).re) ∧
        (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
          smNormSq L μ (vfV u_im) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
          smNormSq L μ u_im ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
          ∀ p : R3, vfX μ u_im p + lam * u_im p =
            -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
              (xy2 p)).im)) →
      ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x) :=
  ⟨fun {_} hμ {_} hc hcp {_} hv x => cta_liouville_eq hμ hc hcp hv x,
   fun {_} hL {_} hμ {_} hτ {_} hw hb => cta_carleman_L2_est_3D hL hμ hτ hw hb,
   fun {_ _} hy hode h0 hd0 {_} hτ lam t =>
     gaussian_beam_cross_section_cancel hy hode h0 hd0 hτ lam t,
   fun L {_} hμ {_} hu hadm => pestov_identity_2D L hμ hu hadm,
   fun {_ _ _} hL hε hεD {_} hμ hK {_ _} hc₁ hc₂ hp₁ hp₂ hb ht =>
     dksu_curved_anisotropic_calderon_3D_uniqueness hL hε hεD hμ hK hc₁ hc₂ hp₁ hp₂ hb ht⟩

end PaleyWienerAndCurvedDKSU

end MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
