/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Taylor
public import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/-!
# Real-Analytic 3D Anisotropic Calderón Theorem (Lee–Uhlmann 1989 / Kohn–Vogelius 1984) (AH33)

Proves boundary jet determination to all orders and global uniqueness for real-analytic 3D
anisotropic conductivities in boundary normal gauge (and up to boundary-fixing diffeomorphisms):

1. **Boundary Normal Coordinates & Complex Elliptic Coercivity (`Section 1`):**
   - `metricOfCond3D`, `condOfMetric3D`, exact 3D bijection `condOfMetric3D_metricOfCond3D`, and
     exact equivalence `metricOfCond3D_bdryNormal_iff` between Riemannian boundary normal
     coordinates (`g₂₂ = 1`, `g₀₂ = g₁₂ = 0`) and conductivity boundary normal gauge
     (`A₀₂ = A₁₂ = 0`, `det Ã = A₀₀ A₁₁ - A₀₁² = 1`).
   - Complex `H¹₀` elliptic a priori estimate `aniso_box_H1_apriori_est` on `Q_L = (-L/2, L/2)³`:
     `∫_{Q_L} ∑_j ‖∂_j w‖² ≤ (L² / (12 c_min²)) ∫_{Q_L} ‖div(A ∇w)‖²`.
2. **Parabolic-Scaled WKB Polynomial Algebra & Exact 1D ODE Solver (`Section 2`):**
   - `WkbPoly`: polynomials in `t` with smooth compactly supported `R2 → ℂ` coefficients.
   - `WkbPoly.solveODE`: exact closed-form polynomial solver for `q'' - 2 ρ q' = f`, `q(y, 0) = 0`.
   - 3-step 1D Taylor expansion `parabTaylorPoly` and `parab_taylor_remainder_bound`.
3. **Arbitrary-Order Boundary-Localized WKB Quasimodes (`Section 3`):**
   - Explicit `K`-th order quasimode `wkbQuasimode` with `A`-independent boundary trace and
     `O(s^{K-1})` `L²(Q_L)` residual (`wkbQuasimode_L2_residual`).
4. **Full Infinite Normal-Jet Boundary Determination (`Section 4`):**
   - Base case `m = 0` (`aniso_bdry_value_determination_3D`) from equal Dirichlet energies.
   - Inductive step `m` (`aniso_bdry_normal_deriv_step_3D`) via `box_aniso_alessandrini_identity_ND`
     and the Leibniz determinant identity (`iteratedDerivWithin_mul`).
   - Full jet induction `aniso_full_boundary_jet_determination_3D`.
5. **Global Real-Analytic Uniqueness (`Section 5`):**
   - `real_analytic_anisotropic_calderon_bdryNormal_3D` via `AnalyticOnNhd.eqOn_of_preconnected`.
   - `real_analytic_anisotropic_calderon_up_to_diffeo_3D` via `tartar_gauge_invariance_ND`.
   - Capstone `real_analytic_anisotropic_calderon_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

open MeasureTheory Filter Topology Metric Set Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

/-! ## Section 1: Boundary normal coordinates & complex `H¹₀` elliptic coercivity -/

section BdryNormalGaugeAndCoercivity

/-- Standard orthonormal basis on `ℝ³`. -/
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Standard basis vector on `ℝ²`. -/
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

private lemma continuous_finsetSum {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Lift a real `3×3` conductivity tensor field to a complex `AnisoMat 3`. -/
def anisoRealToC (A : AnisoMatR 3) : AnisoMat 3 :=
  fun x i j => ((A x i j : ℝ) : ℂ)

/-- Riemannian metric `g = (det A) A⁻¹` associated to a 3D anisotropic conductivity `A`. -/
def metricOfCond3D (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.det • A⁻¹

/-- Anisotropic conductivity `A = √(det g) g⁻¹` associated to a 3D Riemannian metric `g`. -/
def condOfMetric3D (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt g.det • g⁻¹

/-- Exact 3D metric-to-conductivity bijection: `condOfMetric3D (metricOfCond3D A) = A`
for every invertible `3×3` matrix `A` with `0 < det A`. -/
theorem condOfMetric3D_metricOfCond3D {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : 0 < A.det) :
    condOfMetric3D (metricOfCond3D A) = A := by
  have hu : IsUnit A.det := hdet.ne'.isUnit
  have hdet_g : (metricOfCond3D A).det = A.det ^ 2 := by
    unfold metricOfCond3D
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp [hdet.ne']
  have hinv_g : (metricOfCond3D A)⁻¹ = A.det⁻¹ • A := by
    unfold metricOfCond3D
    have hmul : (A.det • A⁻¹) * (A.det⁻¹ • A) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hdet.ne', one_smul,
        Matrix.nonsing_inv_mul _ hu]
    exact Matrix.inv_eq_right_inv hmul
  unfold condOfMetric3D
  rw [hdet_g, Real.sqrt_sq hdet.le, hinv_g, smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]

/-- Boundary normal conductivity gauge on `S ⊆ ℝ³`: normal-tangential decoupling
`A₀₂ = A₁₂ = A₂₀ = A₂₁ = 0` and unit tangential determinant `A₀₀ A₁₁ - A₀₁² = 1`. -/
def IsBdryNormalGauge (S : Set R3) (A : AnisoMatR 3) : Prop :=
  ∀ x ∈ S,
    A x 0 2 = 0 ∧ A x 1 2 = 0 ∧ A x 2 0 = 0 ∧ A x 2 1 = 0 ∧
    A x 0 0 * A x 1 1 - A x 0 1 ^ 2 = 1

/-- Exact equivalence in 3D: for any symmetric positive-definite matrix `A` with `A 2 2 > 0`
and `det A > 0`, the associated Riemannian metric `g = (det A) A⁻¹` is in boundary normal
coordinates (`g₀₂ = g₁₂ = 0`, `g₂₂ = 1`) iff `A` satisfies `A₀₂ = A₁₂ = 0` and
`A₀₀ A₁₁ - A₀₁² = 1`. -/
theorem metricOfCond3D_bdryNormal_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : A.IsSymm) (hdet : 0 < A.det) (h22 : 0 < A 2 2) :
    (metricOfCond3D A 0 2 = 0 ∧ metricOfCond3D A 1 2 = 0 ∧ metricOfCond3D A 2 2 = 1) ↔
      (A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 0 0 * A 1 1 - A 0 1 ^ 2 = 1) := by
  have hu : IsUnit A.det := hdet.ne'.isUnit
  have hmul : A * metricOfCond3D A = A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    unfold metricOfCond3D
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu]
  have hdet_eq : A.det =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hsym01 : A 1 0 = A 0 1 := by simpa [Matrix.IsSymm] using congrFun (congrFun hsym 0) 1
  have hsym02 : A 2 0 = A 0 2 := by simpa [Matrix.IsSymm] using congrFun (congrFun hsym 0) 2
  have hsym12 : A 2 1 = A 1 2 := by simpa [Matrix.IsSymm] using congrFun (congrFun hsym 1) 2
  constructor
  · rintro ⟨hg02, hg12, hg22⟩
    have hrow : ∀ i : Fin 3, (A * metricOfCond3D A) i 2 = if i = 2 then A.det else 0 := fun i => by
      rw [hmul]; simp [Matrix.smul_apply, Matrix.one_apply]
    have h0 : A 0 2 = 0 := by
      have := hrow 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hg02, hg12, hg22, mul_zero, zero_add,
        mul_one, Fin.reduceEq, ↓reduceIte] at this
      exact this
    have h1 : A 1 2 = 0 := by
      have := hrow 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hg02, hg12, hg22, mul_zero, zero_add,
        mul_one, Fin.reduceEq, ↓reduceIte] at this
      exact this
    have h2 : A 2 2 = A.det := by
      have := hrow 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hg02, hg12, hg22, mul_zero, zero_add,
        mul_one, ↓reduceIte] at this
      exact this
    rw [hsym01, hsym02, hsym12, h0, h1] at hdet_eq
    have hprod : A 2 2 * (A 0 0 * A 1 1 - A 0 1 ^ 2) = A 2 2 * 1 := by linarith
    exact ⟨h0, h1, mul_left_cancel₀ h22.ne' hprod⟩
  · rintro ⟨h02, h12, htan⟩
    have h20 : A 2 0 = 0 := hsym02.trans h02
    have h21 : A 2 1 = 0 := hsym12.trans h12
    have hdetA : A.det = A 2 2 := by
      rw [hdet_eq, hsym01, h02, h12, h20, h21]; nlinarith [htan]
    have hcol : ∀ i : Fin 3,
        (A * metricOfCond3D A) i 2 = if i = 2 then A.det else 0 := fun i => by
      rw [hmul]; simp [Matrix.smul_apply, Matrix.one_apply]
    have hg22 : metricOfCond3D A 2 2 = 1 := by
      have := hcol 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, h20, h21, zero_mul, zero_add,
        ↓reduceIte] at this
      rw [hdetA] at this
      exact mul_left_cancel₀ h22.ne' (by linarith)
    have h0eq : A 0 0 * metricOfCond3D A 0 2 + A 0 1 * metricOfCond3D A 1 2 = 0 := by
      have := hcol 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, h02, zero_mul, add_zero,
        Fin.reduceEq, ↓reduceIte] at this
      exact this
    have h1eq : A 0 1 * metricOfCond3D A 0 2 + A 1 1 * metricOfCond3D A 1 2 = 0 := by
      have := hcol 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hsym01, h12, zero_mul, add_zero,
        Fin.reduceEq, ↓reduceIte] at this
      exact this
    have hg02 : metricOfCond3D A 0 2 = 0 := by
      have hcomb := congrArg (A 1 1 * ·) h0eq
      have hcomb2 := congrArg (A 0 1 * ·) h1eq
      nlinarith [htan]
    have hg12 : metricOfCond3D A 1 2 = 0 := by
      have hcomb := congrArg (A 0 0 * ·) h1eq
      have hcomb2 := congrArg (A 0 1 * ·) h0eq
      nlinarith [htan]
    exact ⟨hg02, hg12, hg22⟩

private theorem integrableOn_boxSetND_real {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  Complex.reCLM.integrable_comp
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf))

private theorem continuous_dirDeriv_of_contDiff1 (i : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (dirDeriv b3 i f) :=
  (ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem aniso_box_H1_apriori_real {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u (boxPoint b3 j (L / 2) y) = 0 ∧ u (boxPoint b3 j (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2 ≤
      (L ^ 2 / (12 * c_min ^ 2)) *
        ∫ x in boxSetND b3 L,
          ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (u y : ℂ)) x‖ ^ 2 := by
  let uc : R3 → ℂ := fun y => (u y : ℂ)
  have huc : ContDiff ℝ 2 uc := Complex.ofRealCLM.contDiff.comp hu
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_c2 i j)
  have hgreen := box_aniso_greens_first_identity_ND b3 hL hAc huc huc
  have hflux0 : boxAnisoOutwardFluxND b3 L (anisoRealToC A) uc uc = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : ∀ y ∈ boxCube 2 L,
        uc (boxPoint b3 i (L / 2) y) *
            (∑ j : Fin 3, anisoRealToC A (boxPoint b3 i (L / 2) y) i j *
              dirDeriv b3 j uc (boxPoint b3 i (L / 2) y)) -
          uc (boxPoint b3 i (-L / 2) y) *
            (∑ j : Fin 3, anisoRealToC A (boxPoint b3 i (-L / 2) y) i j *
              dirDeriv b3 j uc (boxPoint b3 i (-L / 2) y)) = 0 := fun y hy => by
      obtain ⟨hp, hn⟩ := hbdry i y hy
      simp [uc, hp, hn]
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) hz, integral_zero]
  rw [hflux0] at hgreen
  have hdir_real : ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j uc x = ((fderiv ℝ u x (b3 j) : ℝ) : ℂ) :=
    fun j x => by
      unfold dirDeriv
      have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
        (hu.differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ u) x (b3 j) = _
      rw [hfd.fderiv]; rfl
  have hre_green := congrArg Complex.re hgreen
  simp only [Complex.zero_re] at hre_green
  have hcont_div : Continuous (divAnisoOpND b3 (anisoRealToC A) uc) := by
    unfold divAnisoOpND
    have hterm : ∀ i : Fin 3, Continuous
        (dirDeriv b3 i fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j uc y) :=
      fun i => continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul (contDiff_dirDeriv b3 j huc))
    fun_prop
  have hcont_all : Continuous (fun x : R3 =>
      uc x * divAnisoOpND b3 (anisoRealToC A) uc x +
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i uc x * dirDeriv b3 j uc x) := by
    have h1 := huc.continuous.mul hcont_div
    have h2 : Continuous (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC A x i j * dirDeriv b3 i uc x * dirDeriv b3 j uc x) := by
      have ha := fun i j => (hAc i j).continuous
      have hd := fun i => continuous_dirDeriv b3 i huc
      fun_prop
    exact h1.add h2
  have hre_pull : (∫ x in boxSetND b3 L,
        (uc x * divAnisoOpND b3 (anisoRealToC A) uc x +
          ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC A x i j * dirDeriv b3 i uc x * dirDeriv b3 j uc x)).re =
      ∫ x in boxSetND b3 L,
        ((uc x * divAnisoOpND b3 (anisoRealToC A) uc x).re +
          ∑ i : Fin 3, ∑ j : Fin 3,
            A x i j * fderiv ℝ u x (b3 i) * fderiv ℝ u x (b3 j)) := by
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _
        (integrableOn_boxSetND_of_continuous b3 L hcont_all)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [Complex.reCLM_apply, Complex.add_re]
    congr 1
    simp_rw [Complex.re_sum, hdir_real, anisoRealToC]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    norm_cast
  rw [hre_pull] at hre_green
  have hcont_q : Continuous (fun x : R3 =>
      ∑ i : Fin 3, ∑ j : Fin 3, A x i j * fderiv ℝ u x (b3 i) * fderiv ℝ u x (b3 j)) := by
    have ha := fun i j => (hA_c2 i j).continuous
    have hd : ∀ i : Fin 3, Continuous (fun x => fderiv ℝ u x (b3 i)) := fun i =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 i)).continuous.comp (hu.continuous_fderiv (by norm_num))
    fun_prop
  have hcont_p : Continuous (fun x : R3 => (uc x * divAnisoOpND b3 (anisoRealToC A) uc x).re) :=
    Complex.continuous_re.comp (huc.continuous.mul hcont_div)
  rw [integral_add (integrableOn_boxSetND_real hcont_p)
    (integrableOn_boxSetND_real hcont_q)] at hre_green
  have hcont_grad : Continuous (fun x : R3 => ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2) := by
    have hd : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ u x (b3 j)) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hu.continuous_fderiv (by norm_num))
    fun_prop
  have hell_pt : ∀ x ∈ boxSetND b3 L,
      c_min * (∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, A x i j * fderiv ℝ u x (b3 i) * fderiv ℝ u x (b3 j) := by
    intro x _
    have h := (hA_ell x).2 (fun j => fderiv ℝ u x (b3 j))
    refine h.1.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcoerc : c_min * ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2 ≤
      ∫ x in boxSetND b3 L, |u x| * ‖divAnisoOpND b3 (anisoRealToC A) uc x‖ := by
    have h1 : c_min * ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2 ≤
        ∫ x in boxSetND b3 L,
          ∑ i : Fin 3, ∑ j : Fin 3, A x i j * fderiv ℝ u x (b3 i) * fderiv ℝ u x (b3 j) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_boxSetND_real (continuous_const.mul hcont_grad))
        (integrableOn_boxSetND_real hcont_q) (measurableSet_boxSetND b3 L) hell_pt
    have h2 : -(∫ x in boxSetND b3 L, (uc x * divAnisoOpND b3 (anisoRealToC A) uc x).re) ≤
        ∫ x in boxSetND b3 L, |u x| * ‖divAnisoOpND b3 (anisoRealToC A) uc x‖ := by
      rw [← integral_neg]
      refine setIntegral_mono_on (integrableOn_boxSetND_real hcont_p.neg)
        (integrableOn_boxSetND_real (hu.continuous.abs.mul hcont_div.norm))
        (measurableSet_boxSetND b3 L) fun x _ => ?_
      calc -(uc x * divAnisoOpND b3 (anisoRealToC A) uc x).re
          ≤ |(uc x * divAnisoOpND b3 (anisoRealToC A) uc x).re| := neg_le_abs _
        _ ≤ ‖uc x * divAnisoOpND b3 (anisoRealToC A) uc x‖ := Complex.abs_re_le_norm _
        _ = |u x| * ‖divAnisoOpND b3 (anisoRealToC A) uc x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith
  set G : ℝ := ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2
  set F : ℝ := ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) uc x‖ ^ 2
  have hG_nn : 0 ≤ G :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  have hF_nn : 0 ≤ F :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _
  have hcs := sq_integral_mul_le_boxSetND b3 L (hu.continuous.abs) (hcont_div.norm)
  have hpoinc := box_poincare_ineq_ND b3 hL hu hbdry
  have hu2_eq : ∫ x in boxSetND b3 L, |u x| ^ 2 = ∫ x in boxSetND b3 L, (u x) ^ 2 :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => sq_abs _
  rw [hu2_eq] at hcs
  have hsq : (c_min * G) ^ 2 ≤ (L ^ 2 / 12 * G) * F := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hc_min.le hG_nn) hcoerc 2
    have h2 : (∫ x in boxSetND b3 L, (u x) ^ 2) * F ≤ (L ^ 2 / 12 * G) * F := by
      refine mul_le_mul_of_nonneg_right ?_ hF_nn
      have hpoinc' : ∫ x in boxSetND b3 L, u x ^ 2 ≤ L ^ 2 / 12 * G := by
        refine hpoinc.trans_eq ?_
        have h43 : (4 * ((2 + 1 : ℕ) : ℝ)) = 12 := by norm_num
        rw [h43]
      exact hpoinc'
    linarith
  by_cases hG0 : G = 0
  · rw [hG0]; positivity
  have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
  have hdiv : c_min ^ 2 * G ≤ L ^ 2 / 12 * F := by
    have hrew : (c_min * G) ^ 2 = G * (c_min ^ 2 * G) := by ring
    have hrew2 : L ^ 2 / 12 * G * F = G * (L ^ 2 / 12 * F) := by ring
    nlinarith
  rw [show L ^ 2 / (12 * c_min ^ 2) * F = (L ^ 2 / 12 * F) / c_min ^ 2 by ring,
    le_div_iff₀ (sq_pos_of_pos hc_min)]
  linarith

/-- **Complex `H¹₀` Elliptic A Priori Estimate on `Q_L`:** for any real symmetric uniformly
elliptic `C²` conductivity `A` and any `C²` complex `w` vanishing on `∂Q_L`,
`∫_{Q_L} ∑_j ‖∂_j w‖² ≤ (L² / (12 c_min²)) ∫_{Q_L} ‖div(A ∇w)‖²`. -/
theorem aniso_box_H1_apriori_est {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    {w : R3 → ℂ} (hw : ContDiff ℝ 2 w)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      w (boxPoint b3 j (L / 2) y) = 0 ∧ w (boxPoint b3 j (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j w x‖ ^ 2 ≤
      (L ^ 2 / (12 * c_min ^ 2)) *
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) w x‖ ^ 2 := by
  let u : R3 → ℝ := fun x => (w x).re
  let v : R3 → ℝ := fun x => (w x).im
  have hu : ContDiff ℝ 2 u := Complex.reCLM.contDiff.comp hw
  have hv : ContDiff ℝ 2 v := Complex.imCLM.contDiff.comp hw
  have hu_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u (boxPoint b3 j (L / 2) y) = 0 ∧ u (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy; simp [u, hp, hn]
  have hv_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      v (boxPoint b3 j (L / 2) y) = 0 ∧ v (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy; simp [v, hp, hn]
  have h1 := aniso_box_H1_apriori_real hL hc_min hA_c2 hA_ell hu hu_bdry
  have h2 := aniso_box_H1_apriori_real hL hc_min hA_c2 hA_ell hv hv_bdry
  have hw_eq : w = fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
    funext x; exact (Complex.re_add_im (w x)).symm.trans (by ring)
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_c2 i j)
  have hdir_split : ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j w x = ((fderiv ℝ u x (b3 j) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ v x (b3 j) : ℝ) : ℂ) := fun j x => by
    have hre : (dirDeriv b3 j w x).re = fderiv ℝ u x (b3 j) := by
      unfold dirDeriv
      have hfd := Complex.reCLM.hasFDerivAt.comp x (hw.differentiable (by norm_num) x).hasFDerivAt
      change _ = fderiv ℝ (Complex.reCLM ∘ w) x (b3 j)
      rw [hfd.fderiv]; rfl
    have him : (dirDeriv b3 j w x).im = fderiv ℝ v x (b3 j) := by
      unfold dirDeriv
      have hfd := Complex.imCLM.hasFDerivAt.comp x (hw.differentiable (by norm_num) x).hasFDerivAt
      change _ = fderiv ℝ (Complex.imCLM ∘ w) x (b3 j)
      rw [hfd.fderiv]; rfl
    rw [← hre, ← him]; exact (Complex.re_add_im _).symm.trans (by ring)
  have hgrad_pt : ∀ x : R3,
      ∑ j : Fin 3, ‖dirDeriv b3 j w x‖ ^ 2 =
        (∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2) + (∑ j : Fin 3, (fderiv ℝ v x (b3 j)) ^ 2) := by
    intro x; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdir_split j x, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hdiv_real : ∀ (f : R3 → ℝ) (hf : ContDiff ℝ 2 f) (x : R3),
      (divAnisoOpND b3 (anisoRealToC A) (fun y => (f y : ℂ)) x).im = 0 := fun f hf x => by
    unfold divAnisoOpND
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfun : (fun y : R3 => ∑ j : Fin 3,
        anisoRealToC A y i j * dirDeriv b3 j (fun z => (f z : ℂ)) y) =
        fun y => (((∑ j : Fin 3, A y i j * fderiv ℝ f y (b3 j) : ℝ)) : ℂ) := by
      funext y; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold anisoRealToC dirDeriv
      have hfd := Complex.ofRealCLM.hasFDerivAt.comp y
        (hf.differentiable (by norm_num) y).hasFDerivAt
      change _ * fderiv ℝ (Complex.ofRealCLM ∘ f) y (b3 j) = _
      rw [hfd.fderiv]; rfl
    rw [hfun]
    have hfc1 : ContDiff ℝ 1 (fun y : R3 => ∑ j : Fin 3, A y i j * fderiv ℝ f y (b3 j)) :=
      ContDiff.sum fun j _ => ((hA_c2 i j).of_le (by norm_num)).mul
        ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hf.fderiv_right (by norm_num)))
    unfold dirDeriv
    have hfd := Complex.ofRealCLM.hasFDerivAt.comp x (hfc1.differentiable one_ne_zero x).hasFDerivAt
    change (fderiv ℝ (Complex.ofRealCLM ∘
      fun y : R3 => ∑ j : Fin 3, A y i j * fderiv ℝ f y (b3 j)) x (b3 i)).im = 0
    rw [hfd.fderiv]; simp
  have hdiv_split : ∀ x : R3,
      divAnisoOpND b3 (anisoRealToC A) w x =
        divAnisoOpND b3 (anisoRealToC A) (fun y => (u y : ℂ)) x +
          Complex.I * divAnisoOpND b3 (anisoRealToC A) (fun y => (v y : ℂ)) x := by
    intro x
    have huc : ContDiff ℝ 2 (fun y => (u y : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
    have hvc : ContDiff ℝ 2 (fun y => (v y : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
    unfold divAnisoOpND
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfun : (fun y : R3 => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j w y) =
        fun y =>
          (∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j (fun z => (u z : ℂ)) y) +
            Complex.I *
              (∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j (fun z => (v z : ℂ)) y) := by
      funext y; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdir_split j y]
      have hdu : dirDeriv b3 j (fun z => (u z : ℂ)) y = ((fderiv ℝ u y (b3 j) : ℝ) : ℂ) := by
        unfold dirDeriv
        have hfd := Complex.ofRealCLM.hasFDerivAt.comp y
          (hu.differentiable (by norm_num) y).hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ u) y (b3 j) = _
        rw [hfd.fderiv]; rfl
      have hdv : dirDeriv b3 j (fun z => (v z : ℂ)) y = ((fderiv ℝ v y (b3 j) : ℝ) : ℂ) := by
        unfold dirDeriv
        have hfd := Complex.ofRealCLM.hasFDerivAt.comp y
          (hv.differentiable (by norm_num) y).hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ v) y (b3 j) = _
        rw [hfd.fderiv]; rfl
      rw [hdu, hdv]; ring
    rw [hfun]
    have h1d : DifferentiableAt ℝ
        (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j (fun z => (u z : ℂ)) y) x :=
      (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b3 j huc)).differentiable one_ne_zero x
    have h2d : DifferentiableAt ℝ
        (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j (fun z => (v z : ℂ)) y) x :=
      (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b3 j hvc)).differentiable one_ne_zero x
    unfold dirDeriv
    have hfd := (h1d.hasFDerivAt.fun_add (h2d.hasFDerivAt.const_mul Complex.I)).fderiv
    have hap := congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 i)) hfd
    simpa only [add_apply, smul_apply, smul_eq_mul, dirDeriv] using hap
  have hdiv_norm_pt : ∀ x : R3,
      ‖divAnisoOpND b3 (anisoRealToC A) w x‖ ^ 2 =
        ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (u y : ℂ)) x‖ ^ 2 +
          ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (v y : ℂ)) x‖ ^ 2 := by
    intro x
    rw [hdiv_split x, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, hdiv_real u hu x, hdiv_real v hv x]
    ring
  have hcont_gu : Continuous (fun x : R3 => ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2) := by
    have hd : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ u x (b3 j)) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hu.continuous_fderiv (by norm_num))
    fun_prop
  have hcont_gv : Continuous (fun x : R3 => ∑ j : Fin 3, (fderiv ℝ v x (b3 j)) ^ 2) := by
    have hd : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ v x (b3 j)) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hv.continuous_fderiv (by norm_num))
    fun_prop
  have hcont_du : Continuous (fun x : R3 =>
      ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (u y : ℂ)) x‖ ^ 2) := by
    refine (Continuous.norm ?_).pow 2
    unfold divAnisoOpND
    have hterm : ∀ i : Fin 3, Continuous (dirDeriv b3 i fun y => ∑ j : Fin 3,
        anisoRealToC A y i j * dirDeriv b3 j (fun z => (u z : ℂ)) y) := fun i =>
      continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j (Complex.ofRealCLM.contDiff.comp hu)))
    fun_prop
  have hcont_dv : Continuous (fun x : R3 =>
      ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (v y : ℂ)) x‖ ^ 2) := by
    refine (Continuous.norm ?_).pow 2
    unfold divAnisoOpND
    have hterm : ∀ i : Fin 3, Continuous (dirDeriv b3 i fun y => ∑ j : Fin 3,
        anisoRealToC A y i j * dirDeriv b3 j (fun z => (v z : ℂ)) y) := fun i =>
      continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j (Complex.ofRealCLM.contDiff.comp hv)))
    fun_prop
  have hlhs : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j w x‖ ^ 2 =
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ u x (b3 j)) ^ 2) +
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ v x (b3 j)) ^ 2 := by
    simp_rw [hgrad_pt]
    exact integral_add (integrableOn_boxSetND_real hcont_gu)
      (integrableOn_boxSetND_real hcont_gv)
  have hrhs : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) w x‖ ^ 2 =
      (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (u y : ℂ)) x‖ ^ 2) +
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) (fun y => (v y : ℂ)) x‖ ^ 2 := by
    simp_rw [hdiv_norm_pt]
    exact integral_add (integrableOn_boxSetND_real hcont_du)
      (integrableOn_boxSetND_real hcont_dv)
  rw [hlhs, hrhs, mul_add]
  linarith

/-- Corollary: for any `A`-harmonic `u` (`div(A ∇u) = 0` on `Q_L`) matching a quasimode `v`
on `∂Q_L`, the `H¹` approximation error is controlled by the `L²` PDE residual of `v`. -/
theorem aniso_harmonic_sub_quasimode_H1_est {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    {u v : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpde : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A) u x = 0)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u (boxPoint b3 j (L / 2) y) = v (boxPoint b3 j (L / 2) y) ∧
      u (boxPoint b3 j (-L / 2) y) = v (boxPoint b3 j (-L / 2) y)) :
    ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j (fun y => u y - v y) x‖ ^ 2 ≤
      (L ^ 2 / (12 * c_min ^ 2)) *
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 := by
  have hw := aniso_box_H1_apriori_est hL hc_min hA_c2 hA_ell (hu.sub hv) fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy; exact ⟨sub_eq_zero.mpr hp, sub_eq_zero.mpr hn⟩
  refine hw.trans_eq
    (congrArg _ (setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_))
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y => anisoRealToC A y i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_c2 i j)
  have hsub : divAnisoOpND b3 (anisoRealToC A) (fun y => u y - v y) x =
      divAnisoOpND b3 (anisoRealToC A) u x - divAnisoOpND b3 (anisoRealToC A) v x := by
    unfold divAnisoOpND
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfun : (fun y : R3 => ∑ j : Fin 3,
        anisoRealToC A y i j * dirDeriv b3 j (fun z => u z - v z) y) =
        fun y =>
          (∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j u y) -
            (∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j v y) := by
      funext y; simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dirDeriv
      change anisoRealToC A y i j * fderiv ℝ (u - v) y (b3 j) = _
      rw [fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y),
        sub_apply]; ring
    rw [hfun]
    have h1d : DifferentiableAt ℝ
        (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j u y) x :=
      (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b3 j hu)).differentiable one_ne_zero x
    have h2d : DifferentiableAt ℝ
        (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j v y) x :=
      (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b3 j hv)).differentiable one_ne_zero x
    unfold dirDeriv
    have hfd := (h1d.hasFDerivAt.fun_sub h2d.hasFDerivAt).fderiv
    have hap := congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 i)) hfd
    simpa only [sub_apply, dirDeriv] using hap
  rw [hsub, hpde x hx, zero_sub, norm_neg]

end BdryNormalGaugeAndCoercivity

/-! ## Section 2: Parabolic WKB polynomial algebra, exact 1D ODE solver, and Taylor expansion -/

section WkbPolyAndODE

/-- Polynomial in the scaled normal variable `t ≥ 0` whose coefficients are smooth functions
`R2 → ℂ` vanishing outside `‖y‖ < 1/2`. -/
structure WkbPoly where
  deg : ℕ
  coeff : ℕ → R2 → ℂ
  zero_of_gt : ∀ n, deg < n → ∀ y, coeff n y = 0
  smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (coeff n)
  supp : ∀ n y, (1 / 2 : ℝ) ≤ ‖y‖ → coeff n y = 0

namespace WkbPoly

/-- Evaluate a `WkbPoly` at `(y, t)`. -/
def eval (p : WkbPoly) (y : R2) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (p.deg + 1), p.coeff n y * (t : ℂ) ^ n

theorem eval_eq_sum_of_ge (p : WkbPoly) {N : ℕ} (hN : p.deg ≤ N) (y : R2) (t : ℝ) :
    p.eval y t = ∑ n ∈ Finset.range (N + 1), p.coeff n y * (t : ℂ) ^ n := by
  unfold eval
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun n _ hnot => ?_
  have hgt : p.deg < n := by
    rw [Finset.mem_range] at hnot; omega
  rw [p.zero_of_gt n hgt y, zero_mul]

theorem eval_zero_of_norm_ge (p : WkbPoly) {y : R2} (hy : (1 / 2 : ℝ) ≤ ‖y‖) (t : ℝ) :
    p.eval y t = 0 := by
  unfold eval
  exact Finset.sum_eq_zero fun n _ => by rw [p.supp n y hy, zero_mul]

/-- Zero `WkbPoly`. -/
def zero : WkbPoly where
  deg := 0
  coeff := fun _ _ => 0
  zero_of_gt := fun _ _ _ => rfl
  smooth := fun _ => contDiff_const
  supp := fun _ _ _ => rfl

theorem eval_zero (y : R2) (t : ℝ) : WkbPoly.zero.eval y t = 0 := by
  simp [WkbPoly.zero, eval]

/-- Constant-in-`t` `WkbPoly` initialized from a smooth bump `χ`. -/
def constT (χ : R2 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsupp : ∀ y, (1 / 2 : ℝ) ≤ ‖y‖ → χ y = 0) : WkbPoly where
  deg := 0
  coeff := fun n y => if n = 0 then χ y else 0
  zero_of_gt := fun n hn _ => by simp [Nat.ne_of_gt hn]
  smooth := fun n => by by_cases h : n = 0 <;> simp [h, hχ, contDiff_const]
  supp := fun n y hy => by by_cases h : n = 0 <;> simp [h, hsupp y hy]

theorem eval_constT (χ : R2 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsupp : ∀ y, (1 / 2 : ℝ) ≤ ‖y‖ → χ y = 0) (y : R2) (t : ℝ) :
    (constT χ hχ hsupp).eval y t = χ y := by
  simp [constT, eval]

/-- Addition of `WkbPoly`s. -/
def add (p q : WkbPoly) : WkbPoly where
  deg := max p.deg q.deg
  coeff := fun n y => p.coeff n y + q.coeff n y
  zero_of_gt := fun n hn y => by
    rw [p.zero_of_gt n (lt_of_le_of_lt (le_max_left _ _) hn) y,
      q.zero_of_gt n (lt_of_le_of_lt (le_max_right _ _) hn) y, add_zero]
  smooth := fun n => (p.smooth n).add (q.smooth n)
  supp := fun n y hy => by rw [p.supp n y hy, q.supp n y hy, add_zero]

theorem eval_add (p q : WkbPoly) (y : R2) (t : ℝ) :
    (p.add q).eval y t = p.eval y t + q.eval y t := by
  rw [p.eval_eq_sum_of_ge (le_max_left p.deg q.deg),
    q.eval_eq_sum_of_ge (le_max_right p.deg q.deg)]
  simp only [add, eval, add_mul, Finset.sum_add_distrib]

/-- Scalar multiplication of a `WkbPoly` by `c : ℂ`. -/
def smul (c : ℂ) (p : WkbPoly) : WkbPoly where
  deg := p.deg
  coeff := fun n y => c * p.coeff n y
  zero_of_gt := fun n hn y => by rw [p.zero_of_gt n hn y, mul_zero]
  smooth := fun n => contDiff_const.mul (p.smooth n)
  supp := fun n y hy => by rw [p.supp n y hy, mul_zero]

theorem eval_smul (c : ℂ) (p : WkbPoly) (y : R2) (t : ℝ) :
    (p.smul c).eval y t = c * p.eval y t := by
  simp only [smul, eval, Finset.mul_sum, mul_assoc]

/-- Negation of a `WkbPoly`. -/
def neg (p : WkbPoly) : WkbPoly := p.smul (-1)

theorem eval_neg (p : WkbPoly) (y : R2) (t : ℝ) : p.neg.eval y t = -p.eval y t := by
  simp [neg, eval_smul]

/-- Subtraction of `WkbPoly`s. -/
def sub (p q : WkbPoly) : WkbPoly := p.add q.neg

theorem eval_sub (p q : WkbPoly) (y : R2) (t : ℝ) :
    (p.sub q).eval y t = p.eval y t - q.eval y t := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

/-- Multiply a `WkbPoly` by a smooth function `g : R2 → ℂ`. -/
def mulSmooth (g : R2 → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p : WkbPoly) : WkbPoly where
  deg := p.deg
  coeff := fun n y => g y * p.coeff n y
  zero_of_gt := fun n hn y => by rw [p.zero_of_gt n hn y, mul_zero]
  smooth := fun n => hg.mul (p.smooth n)
  supp := fun n y hy => by rw [p.supp n y hy, mul_zero]

theorem eval_mulSmooth (g : R2 → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p : WkbPoly)
    (y : R2) (t : ℝ) :
    (p.mulSmooth g hg).eval y t = g y * p.eval y t := by
  simp only [mulSmooth, eval, Finset.mul_sum, mul_assoc]

/-- Multiply a `WkbPoly` by `t ^ r`. -/
def mulTPow (r : ℕ) (p : WkbPoly) : WkbPoly where
  deg := p.deg + r
  coeff := fun n y => if r ≤ n then p.coeff (n - r) y else 0
  zero_of_gt := fun n hn y => by
    split_ifs with hr
    · exact p.zero_of_gt (n - r) (by omega) y
    · rfl
  smooth := fun n => by
    split_ifs
    · exact p.smooth _
    · exact contDiff_const
  supp := fun n y hy => by
    split_ifs
    · exact p.supp _ y hy
    · rfl

theorem eval_mulTPow (r : ℕ) (p : WkbPoly) (y : R2) (t : ℝ) :
    (p.mulTPow r).eval y t = (t : ℂ) ^ r * p.eval y t := by
  unfold mulTPow eval
  dsimp only
  rw [show p.deg + r + 1 = r + (p.deg + 1) by omega, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range r, (if r ≤ x then p.coeff (x - r) y else 0) * (t : ℂ) ^ x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hlt : x < r := Finset.mem_range.mp hx
      simp [Nat.not_le.mpr hlt]
  rw [h1, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hle : r ≤ r + n := Nat.le_add_right r n
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
  ring

/-- Formal `t`-derivative `∂_t p` of a `WkbPoly`. -/
def derivT (p : WkbPoly) : WkbPoly where
  deg := p.deg
  coeff := fun n y => ((n + 1 : ℕ) : ℂ) * p.coeff (n + 1) y
  zero_of_gt := fun n hn y => by rw [p.zero_of_gt (n + 1) (by omega) y, mul_zero]
  smooth := fun n => contDiff_const.mul (p.smooth (n + 1))
  supp := fun n y hy => by rw [p.supp (n + 1) y hy, mul_zero]

theorem hasDerivAt_eval_t (p : WkbPoly) (y : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.eval y s) (p.derivT.eval y t) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ n ∈ Finset.range (p.deg + 1), p.coeff n y * (s : ℂ) ^ n)
      (∑ n ∈ Finset.range (p.deg + 1),
        p.coeff n y * ((n : ℂ) * (t : ℂ) ^ (n - 1))) t := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ n) ((n : ℂ) * (t : ℂ) ^ (n - 1)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using h1.fun_pow n
    exact hpow.const_mul (p.coeff n y)
  refine hsum.congr_deriv ?_
  unfold derivT eval
  dsimp only
  cases hdeg : p.deg with
  | zero =>
    have h1 := p.zero_of_gt 1 (by omega) y
    simp [h1]
  | succ d =>
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
    symm
    rw [Finset.sum_range_succ]
    have htop := p.zero_of_gt (d + 2) (by omega) y
    rw [htop, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Nat.add_sub_cancel]; ring

theorem deriv_eval_t (p : WkbPoly) (y : R2) (t : ℝ) :
    deriv (fun s : ℝ => p.eval y s) t = p.derivT.eval y t :=
  (p.hasDerivAt_eval_t y t).deriv

/-- Spatial partial derivative `∂_{y_α} p` (`α : Fin 2`) of a `WkbPoly`. -/
def derivY (α : Fin 2) (p : WkbPoly) : WkbPoly where
  deg := p.deg
  coeff := fun n y => fderiv ℝ (p.coeff n) y (e2 α)
  zero_of_gt := fun n hn y => by
    have hz : p.coeff n = 0 := funext fun z => p.zero_of_gt n hn z
    rw [hz]; simp
  smooth := fun n =>
    (ContinuousLinearMap.apply ℝ ℂ (e2 α)).contDiff.comp ((p.smooth n).fderiv_right (by simp))
  supp := fun n y hy => by
    have hopen : ∀ z ∈ {z : R2 | (1 / 2 : ℝ) < ‖z‖}, fderiv ℝ (p.coeff n) z (e2 α) = 0 := by
      intro z hz
      have hev : p.coeff n =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact p.supp n w (le_of_lt hw)
      rw [hev.fderiv_eq]; simp
    have hcont : Continuous (fun z : R2 => fderiv ℝ (p.coeff n) z (e2 α)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e2 α)).continuous.comp
        ((p.smooth n).continuous_fderiv (by norm_num))
    have hmem : y ∈ closure {z : R2 | (1 / 2 : ℝ) < ‖z‖} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hy
      set z : R2 := (1 + ε / (2 * ‖y‖)) • y
      refine ⟨z, ?_, ?_⟩
      · change (1 / 2 : ℝ) < ‖z‖
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : (1 + ε / (2 * ‖y‖)) * ‖y‖ = ‖y‖ + ε / 2 := by field_simp [hy_pos.ne']
        linarith
      · rw [dist_eq_norm]
        have hsub : y - z = -(ε / (2 * ‖y‖)) • y := by dsimp [z]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        have : ε / (2 * ‖y‖) * ‖y‖ = ε / 2 := by field_simp [hy_pos.ne']
        linarith
    exact isClosed_eq hcont continuous_const |>.closure_subset_iff.mpr hopen hmem

theorem hasFDerivAt_eval_y (p : WkbPoly) (y : R2) (t : ℝ) (α : Fin 2) :
    fderiv ℝ (fun z : R2 => p.eval z t) y (e2 α) = (p.derivY α).eval y t := by
  unfold eval derivY
  have hfd : HasFDerivAt
      (fun z : R2 => ∑ n ∈ Finset.range (p.deg + 1), p.coeff n z * (t : ℂ) ^ n)
      (∑ n ∈ Finset.range (p.deg + 1),
        (t : ℂ) ^ n • fderiv ℝ (p.coeff n) y) y := by
    refine HasFDerivAt.fun_sum fun n _ => ?_
    have h1 := ((p.smooth n).differentiable (by norm_num) y).hasFDerivAt
    have h2 : HasFDerivAt (fun z : R2 => (t : ℂ) ^ n * p.coeff n z)
        ((t : ℂ) ^ n • fderiv ℝ (p.coeff n) y) y := h1.const_mul ((t : ℂ) ^ n)
    simpa only [mul_comm] using h2
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_apply, smul_eq_mul, mul_comm]

/-- Finite sum of `WkbPoly`s over any `Finset`. -/
def sumFinset {ι : Type*} (s : Finset ι) (f : ι → WkbPoly) : WkbPoly where
  deg := s.sup fun i => (f i).deg
  coeff := fun n y => ∑ i ∈ s, (f i).coeff n y
  zero_of_gt := fun n hn y => Finset.sum_eq_zero fun i hi =>
    (f i).zero_of_gt n (lt_of_le_of_lt (Finset.le_sup (f := fun j => (f j).deg) hi) hn) y
  smooth := fun n => ContDiff.sum fun i _ => (f i).smooth n
  supp := fun n y hy => Finset.sum_eq_zero fun i _ => (f i).supp n y hy

theorem eval_sumFinset {ι : Type*} (s : Finset ι) (f : ι → WkbPoly) (y : R2) (t : ℝ) :
    (sumFinset s f).eval y t = ∑ i ∈ s, (f i).eval y t := by
  have h1 : ∀ i ∈ s, (f i).eval y t =
      ∑ n ∈ Finset.range ((s.sup fun j => (f j).deg) + 1), (f i).coeff n y * (t : ℂ) ^ n :=
    fun i hi => (f i).eval_eq_sum_of_ge (Finset.le_sup (f := fun j => (f j).deg) hi) y t
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp only [sumFinset, eval, Finset.sum_mul]

/-- Smoothness of `(y, t) ↦ p.eval y t` on `R2 × ℝ`. -/
theorem contDiff_eval (p : WkbPoly) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 × ℝ => p.eval z.1 z.2) := by
  unfold eval
  refine ContDiff.sum fun n _ => ?_
  exact ((p.smooth n).comp contDiff_fst).mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow n)

/-- Uniform polynomial bound `‖p.eval y t‖ ≤ C * (1 + |t|) ^ p.deg` on `R2 × ℝ`. -/
theorem exists_norm_eval_le (p : WkbPoly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : R2) (t : ℝ), ‖p.eval y t‖ ≤ C * (1 + |t|) ^ p.deg := by
  have hcoeff : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : R2, ‖p.coeff n y‖ ≤ M := fun n => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R2) (1 / 2)).exists_bound_of_continuousOn
      (p.smooth n).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ 1 / 2
    · exact (hM y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans
        (le_max_left _ _)
    · rw [p.supp n y (le_of_not_ge hy), norm_zero]; exact le_max_right _ _
  choose M hM_nn hM_le using hcoeff
  refine ⟨∑ n ∈ Finset.range (p.deg + 1), M n, Finset.sum_nonneg fun n _ => hM_nn n,
    fun y t => ?_⟩
  unfold eval
  calc ‖∑ n ∈ Finset.range (p.deg + 1), p.coeff n y * (t : ℂ) ^ n‖
      ≤ ∑ n ∈ Finset.range (p.deg + 1), ‖p.coeff n y * (t : ℂ) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (p.deg + 1), M n * (1 + |t|) ^ p.deg := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hle : n ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hpow : |t| ^ n ≤ (1 + |t|) ^ p.deg :=
          calc |t| ^ n ≤ (1 + |t|) ^ n :=
                pow_le_pow_left₀ (abs_nonneg t) (by linarith) n
            _ ≤ (1 + |t|) ^ p.deg :=
                pow_le_pow_right₀ (by linarith [abs_nonneg t]) hle
        exact mul_le_mul (hM_le n y) hpow (pow_nonneg (abs_nonneg t) n) (hM_nn n)
    _ = (∑ n ∈ Finset.range (p.deg + 1), M n) * (1 + |t|) ^ p.deg := (Finset.sum_mul ..).symm

/-- First-order intermediate coefficient
`r_m(y) = -∑_{s=0}^{d-m} ((m+s)! / (m! (2ρ)^{s+1})) f_{m+s}` solving `r' - 2 ρ r = f`. -/
def solveFirstOrderCoeff (ρ : ℝ) (f : WkbPoly) (m : ℕ) (y : R2) : ℂ :=
  if m ≤ f.deg then
    -(∑ s ∈ Finset.range (f.deg - m + 1),
      ((((Nat.factorial (m + s) : ℝ) / ((Nat.factorial m : ℝ) * (2 * ρ) ^ (s + 1))) : ℝ) : ℂ) *
        f.coeff (m + s) y)
  else 0

/-- **Exact closed-form polynomial ODE solver** for `q'' - 2 ρ q' = f` with `q(y, 0) = 0`:
returns a `WkbPoly` of degree `f.deg + 1` with `q.eval y 0 = 0` and
`(q.derivT.derivT.sub (q.derivT.smul (2 * ρ))).eval y t = f.eval y t`. -/
def solveODE (ρ : ℝ) (f : WkbPoly) : WkbPoly where
  deg := f.deg + 1
  coeff := fun n y =>
    match n with
    | 0 => 0
    | m + 1 => ((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * solveFirstOrderCoeff ρ f m y
  zero_of_gt := fun n hn y => by
    cases n with
    | zero => omega
    | succ m =>
      have hgt : ¬ (m ≤ f.deg) := by omega
      simp [solveFirstOrderCoeff, hgt]
  smooth := fun n => by
    cases n with
    | zero => exact contDiff_const
    | succ m =>
      refine contDiff_const.mul ?_
      unfold solveFirstOrderCoeff
      split_ifs
      · exact (ContDiff.sum fun s _ => contDiff_const.mul (f.smooth (m + s))).neg
      · exact contDiff_const
  supp := fun n y hy => by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [solveFirstOrderCoeff]
      split_ifs
      · have hs : ∑ s ∈ Finset.range (f.deg - m + 1),
            ((((Nat.factorial (m + s) : ℝ) /
              ((Nat.factorial m : ℝ) * (2 * ρ) ^ (s + 1))) : ℝ) : ℂ) *
              f.coeff (m + s) y = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [f.supp (m + s) y hy, mul_zero]
        rw [hs, neg_zero, mul_zero]
      · simp

theorem eval_solveODE_zero (ρ : ℝ) (f : WkbPoly) (y : R2) :
    (solveODE ρ f).eval y 0 = 0 := by
  unfold eval
  rw [Finset.sum_range_succ']
  have h1 : ∀ k ∈ Finset.range ((solveODE ρ f).deg),
      (solveODE ρ f).coeff (k + 1) y * ((0 : ℝ) : ℂ) ^ (k + 1) = 0 := fun k _ => by
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [Finset.sum_eq_zero h1, zero_add]
  simp [solveODE]

theorem eval_solveODE_ode {ρ : ℝ} (hρ : 0 < ρ) (f : WkbPoly) (y : R2) (t : ℝ) :
    ((solveODE ρ f).derivT.derivT.sub ((solveODE ρ f).derivT.smul ((2 * ρ : ℝ) : ℂ))).eval y t =
      f.eval y t := by
  have hderiv_coeff : ∀ m : ℕ,
      (solveODE ρ f).derivT.coeff m y = solveFirstOrderCoeff ρ f m y := fun m => by
    simp only [derivT, solveODE]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hne]
  have hode_coeff : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℂ) * solveFirstOrderCoeff ρ f (m + 1) y -
        ((2 * ρ : ℝ) : ℂ) * solveFirstOrderCoeff ρ f m y = f.coeff m y := fun m => by
    by_cases hm : m ≤ f.deg
    · have h2ρr : (2 * ρ : ℝ) ≠ 0 := by positivity
      by_cases htop : m = f.deg
      · subst htop
        have hnot : ¬ (f.deg + 1 ≤ f.deg) := by omega
        simp only [solveFirstOrderCoeff, le_refl, ↓reduceIte, hnot, Nat.sub_self, zero_add,
          Finset.sum_range_one, add_zero, pow_one, mul_zero, zero_sub]
        rw [mul_neg, neg_neg, ← mul_assoc, ← Complex.ofReal_mul]
        have hfac : (Nat.factorial f.deg : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show (2 * ρ) * ((Nat.factorial f.deg : ℝ) / ((Nat.factorial f.deg : ℝ) * (2 * ρ))) = 1
          by field_simp [hfac, h2ρr]]
        simp
      · have hsucc : m + 1 ≤ f.deg := by omega
        simp only [solveFirstOrderCoeff, hm, hsucc, ↓reduceIte]
        have hsub : f.deg - m + 1 = (f.deg - (m + 1) + 1) + 1 := by omega
        have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hsplit : ∑ s ∈ Finset.range (f.deg - m + 1),
            ((((Nat.factorial (m + s) : ℝ) /
                ((Nat.factorial m : ℝ) * (2 * ρ) ^ (s + 1))) : ℝ) : ℂ) *
              f.coeff (m + s) y =
            (∑ s ∈ Finset.range (f.deg - (m + 1) + 1),
              ((((Nat.factorial (m + (s + 1)) : ℝ) /
                  ((Nat.factorial m : ℝ) * (2 * ρ) ^ (s + 1 + 1))) : ℝ) : ℂ) *
                f.coeff (m + (s + 1)) y) +
            ((((Nat.factorial (m + 0) : ℝ) /
                ((Nat.factorial m : ℝ) * (2 * ρ) ^ (0 + 1))) : ℝ) : ℂ) *
              f.coeff (m + 0) y := by
          rw [hsub, Finset.sum_range_succ']
        rw [hsplit, mul_neg, mul_neg, sub_neg_eq_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have hmatch : ∀ s ∈ Finset.range (f.deg - (m + 1) + 1),
            ((m + 1 : ℕ) : ℂ) *
              (((((Nat.factorial (m + 1 + s) : ℝ) /
                  ((Nat.factorial (m + 1) : ℝ) * (2 * ρ) ^ (s + 1))) : ℝ) : ℂ) *
                f.coeff (m + 1 + s) y) =
            ((2 * ρ : ℝ) : ℂ) *
              (((((Nat.factorial (m + (s + 1)) : ℝ) /
                  ((Nat.factorial m : ℝ) * (2 * ρ) ^ (s + 1 + 1))) : ℝ) : ℂ) *
                f.coeff (m + (s + 1)) y) := fun s _ => by
          have hidx : m + 1 + s = m + (s + 1) := by omega
          rw [hidx, ← mul_assoc, ← mul_assoc]
          congr 1
          have hfac_succ : (Nat.factorial (m + 1) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hpow2 : (2 * ρ) ^ (s + 1 + 1) = (2 * ρ) ^ (s + 1) * (2 * ρ) := pow_succ _ _
          rw [hfac_succ, hpow2]
          field_simp [hfac, hm1, h2ρr]
        have hsum_eq := Finset.sum_congr rfl hmatch
        have htail : ((2 * ρ : ℝ) : ℂ) *
            (((((Nat.factorial (m + 0) : ℝ) /
                ((Nat.factorial m : ℝ) * (2 * ρ) ^ (0 + 1))) : ℝ) : ℂ) *
              f.coeff (m + 0) y) = f.coeff m y := by
          rw [← mul_assoc, ← Complex.ofReal_mul]
          simp only [add_zero, zero_add, pow_one]
          rw [show (2 * ρ) * ((Nat.factorial m : ℝ) / ((Nat.factorial m : ℝ) * (2 * ρ))) = 1
            by field_simp [hfac, h2ρr]]
          simp
        rw [hsum_eq, htail]; ring
    · have h1 : ¬ (m + 1 ≤ f.deg) := by omega
      simp [solveFirstOrderCoeff, hm, h1, f.zero_of_gt m (by omega) y]
  rw [eval_sub, eval_smul]
  have h1 := ((solveODE ρ f).derivT.derivT).eval_eq_sum_of_ge (N := f.deg + 1)
    (by simp [derivT, solveODE]) y t
  have h2 := ((solveODE ρ f).derivT).eval_eq_sum_of_ge (N := f.deg + 1)
    (by simp [derivT, solveODE]) y t
  have h3 := f.eval_eq_sum_of_ge (Nat.le_succ f.deg) y t
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc1 : (solveODE ρ f).derivT.derivT.coeff m y =
      ((m + 1 : ℕ) : ℂ) * solveFirstOrderCoeff ρ f (m + 1) y := by
    change ((m + 1 : ℕ) : ℂ) * (solveODE ρ f).derivT.coeff (m + 1) y = _
    rw [hderiv_coeff]
  rw [hc1, hderiv_coeff m, ← mul_assoc, ← sub_mul, hode_coeff m]

end WkbPoly

/-! ### Section 2b: Coordinate helpers & 3-step 1D parabolic Taylor expansion -/

/-- Embed `(y, z) ∈ R2 × ℝ` into `R3` as `y₀ e₀ + y₁ e₁ + z e₂`. -/
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2

/-- Project `x ∈ R3` onto its first two coordinates in `R2`. -/
def proj2 (x : R3) : R2 := x 0 • e2 0 + x 1 • e2 1

@[simp] theorem pt3_apply_0 (y : R2) (z : ℝ) : pt3 y z 0 = y 0 := by
  simp [pt3, b3]

@[simp] theorem pt3_apply_1 (y : R2) (z : ℝ) : pt3 y z 1 = y 1 := by
  simp [pt3, b3]

@[simp] theorem pt3_apply_2 (y : R2) (z : ℝ) : pt3 y z 2 = z := by
  simp [pt3, b3]

@[simp] theorem proj2_apply_0 (x : R3) : proj2 x 0 = x 0 := by
  simp [proj2, e2]

@[simp] theorem proj2_apply_1 (x : R3) : proj2 x 1 = x 1 := by
  simp [proj2, e2]

theorem pt3_proj2 (x : R3) : pt3 (proj2 x) (x 2) = x := by
  ext i; fin_cases i <;> simp [pt3, proj2, b3, e2]

theorem pt3_shift (x₀ : R2) (z₀ : ℝ) (h : R2) (hz : ℝ) :
    pt3 (x₀ + h) (z₀ + hz) =
      pt3 x₀ z₀ + h 0 • b3 0 + h 1 • b3 1 + hz • b3 2 := by
  ext i; fin_cases i <;> simp [pt3, b3]

theorem norm_pt3_sub_le (y₁ y₂ : R2) (z₁ z₂ : ℝ) :
    ‖pt3 y₁ z₁ - pt3 y₂ z₂‖ ≤ ‖y₁ - y₂‖ + |z₁ - z₂| := by
  have h1 : pt3 y₁ z₁ - pt3 y₂ z₂ =
      ((y₁ 0 - y₂ 0) • b3 0 + (y₁ 1 - y₂ 1) • b3 1) + (z₁ - z₂) • b3 2 := by
    ext i; fin_cases i <;> simp [pt3, b3]
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hsq : ‖(y₁ 0 - y₂ 0) • b3 0 + (y₁ 1 - y₂ 1) • b3 1‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, b3]
    have := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    exact this.le
  · rw [norm_smul, b3.norm_eq_one 2, mul_one, Real.norm_eq_abs]

/-- Iterated `n`-th directional derivative of `F : R3 → ℝ` along `b3 i`. -/
def iterDirDerivR (i : Fin 3) : ℕ → (R3 → ℝ) → (R3 → ℝ)
  | 0, F => F
  | n + 1, F => fun x => fderiv ℝ (iterDirDerivR i n F) x (b3 i)

theorem contDiff_iterDirDerivR (i : Fin 3) (n : ℕ) {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (iterDirDerivR i n F) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 i)).contDiff.comp (ih.fderiv_right (by simp))

theorem iteratedDeriv_comp_line (i : Fin 3) (n : ℕ) {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x : R3) (t : ℝ) :
    iteratedDeriv n (fun τ : ℝ => F (x + τ • b3 i)) t = iterDirDerivR i n F (x + t • b3 i) := by
  induction n generalizing t with
  | zero => simp [iterDirDerivR]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun τ : ℝ => F (x + τ • b3 i)) =
        fun τ : ℝ => iterDirDerivR i n F (x + τ • b3 i) := funext ih
    rw [hfn]
    have hline : HasDerivAt (fun τ : ℝ => x + τ • b3 i) (b3 i) t := by
      simpa using (hasDerivAt_id t).smul_const (b3 i) |>.const_add x
    have hd := ((contDiff_iterDirDerivR i n hF).differentiable (by norm_num)
      (x + t • b3 i)).hasFDerivAt
    exact (hd.comp_hasDerivAt t hline).deriv

private theorem taylorWithinEval_eq_sum_zero (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (h : ℝ) :
    taylorWithinEval f n s 0 h =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDerivWithin k f s 0 := by
  induction n with
  | zero => simp [taylor_within_zero_eval]
  | succ n ih =>
    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, sub_zero, smul_eq_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- 1D symmetric Taylor remainder bound around `0` for any smooth `f : ℝ → ℝ` and any `h ∈ ℝ`. -/
theorem taylor1D_abs_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (N : ℕ) {h M : ℝ}
    (hM : ∀ τ : ℝ, |τ| ≤ |h| → |iteratedDeriv (N + 1) f τ| ≤ M) :
    |f h - ∑ k ∈ Finset.range (N + 1),
        ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0| ≤
      M * |h| ^ (N + 1) / (Nat.factorial N : ℝ) := by
  by_cases hh0 : h = 0
  · subst hh0
    have hsum : ∑ k ∈ Finset.range (N + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (0 : ℝ) ^ k) * iteratedDeriv k f 0 = f 0 := by
      rw [Finset.sum_range_succ']
      have hz : ∀ k ∈ Finset.range N,
          ((Nat.factorial (k + 1) : ℝ)⁻¹ * (0 : ℝ) ^ (k + 1)) *
            iteratedDeriv (k + 1) f 0 = 0 := fun k _ => by simp [zero_pow (Nat.succ_ne_zero k)]
      rw [Finset.sum_eq_zero hz, zero_add]; simp
    rw [hsum, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero N), mul_zero, zero_div]
  have hpos_case : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℝ) (hr : 0 < r)
      (hMg : ∀ τ ∈ Set.Icc (0 : ℝ) r, |iteratedDeriv (N + 1) g τ| ≤ M),
      |g r - ∑ k ∈ Finset.range (N + 1),
          ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedDeriv k g 0| ≤
        M * r ^ (N + 1) / (Nat.factorial N : ℝ) := by
    intro g hg r hr hMg
    have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
    have hder_eq : ∀ (k : ℕ) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) r →
        iteratedDerivWithin k g (Set.Icc (0 : ℝ) r) τ = iteratedDeriv k g τ := fun k τ hτ =>
      iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le (by simp)) hτ
    have hrem := taylor_mean_remainder_bound (f := g) (a := 0) (b := r) (C := M) (x := r) (n := N)
      (hg.contDiffOn.of_le (by simp)) ⟨hr.le, le_rfl⟩ (fun τ hτ => by
        rw [Real.norm_eq_abs, hder_eq (N + 1) τ hτ]; exact hMg τ hτ)
    rw [Real.norm_eq_abs, sub_zero, taylorWithinEval_eq_sum_zero] at hrem
    have hcongr : ∑ k ∈ Finset.range (N + 1),
        ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedDerivWithin k g (Set.Icc 0 r) 0 =
        ∑ k ∈ Finset.range (N + 1),
          ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedDeriv k g 0 :=
      Finset.sum_congr rfl fun k _ => by rw [hder_eq k 0 ⟨le_rfl, hr.le⟩]
    rwa [hcongr] at hrem
  rcases lt_or_gt_of_ne hh0 with hneg | hpos
  · have hgn : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => f (-τ)) := hf.comp contDiff_neg
    have hr : 0 < -h := neg_pos.mpr hneg
    have hbound := hpos_case (fun τ => f (-τ)) hgn (-h) hr fun τ hτ => by
      rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
      refine hM (-τ) ?_
      rw [abs_neg, abs_of_nonneg hτ.1, abs_of_neg hneg]; exact hτ.2
    rw [neg_neg] at hbound
    rw [abs_of_neg hneg]
    refine (le_of_eq ?_).trans hbound
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    have hpow : (-h) ^ k * (-1 : ℝ) ^ k = h ^ k := by rw [← mul_pow]; ring
    calc ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0
        = ((Nat.factorial k : ℝ)⁻¹ * ((-h) ^ k * (-1 : ℝ) ^ k)) * iteratedDeriv k f 0 := by
          rw [hpow]
      _ = ((Nat.factorial k : ℝ)⁻¹ * (-h) ^ k) * ((-1 : ℝ) ^ k * iteratedDeriv k f 0) := by ring
  · rw [abs_of_pos hpos]
    exact hpos_case f hf h hpos fun τ hτ =>
      hM τ (by rw [abs_of_nonneg hτ.1, abs_of_pos hpos]; exact hτ.2)

/-- Parabolic Taylor coefficient of total weight `k = a + b + 2c` for `F : R3 → ℝ` at `p₀`. -/
def parabTaylorCoeff (F : R3 → ℝ) (p₀ : R3) (k : ℕ) (y : R2) (t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (k + 1),
    if a + b + 2 * c = k then
      ((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ *
        iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀ *
        (y 0) ^ a * (y 1) ^ b * t ^ c
    else 0

theorem parabTaylorCoeff_zero (F : R3 → ℝ) (p₀ : R3) (y : R2) (t : ℝ) :
    parabTaylorCoeff F p₀ 0 y t = F p₀ := by
  simp [parabTaylorCoeff, iterDirDerivR]

/-- Multiply a `WkbPoly` by the `k`-th parabolic Taylor polynomial of `F` at `p₀`. -/
def WkbPoly.mulParabTaylor (F : R3 → ℝ) (p₀ : R3) (k : ℕ) (p : WkbPoly) : WkbPoly :=
  WkbPoly.sumFinset (Finset.range (k + 1)) fun a =>
    WkbPoly.sumFinset (Finset.range (k + 1)) fun b =>
      WkbPoly.sumFinset (Finset.range (k + 1)) fun c =>
        if a + b + 2 * c = k then
          let coeffC : ℂ :=
            ((((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ *
              iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀ : ℝ) : ℂ)
          let g : R2 → ℂ := fun y => coeffC * ((y 0 : ℂ) ^ a) * ((y 1 : ℂ) ^ b)
          have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
            have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => (y 0 : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp
                (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => (y 1 : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp
                (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            exact (contDiff_const.mul (h0.pow a)).mul (h1.pow b)
          (p.mulSmooth g hg).mulTPow c
        else WkbPoly.zero

theorem WkbPoly.eval_mulParabTaylor (F : R3 → ℝ) (p₀ : R3) (k : ℕ) (p : WkbPoly)
    (y : R2) (t : ℝ) :
    (p.mulParabTaylor F p₀ k).eval y t =
      ((parabTaylorCoeff F p₀ k y t : ℝ) : ℂ) * p.eval y t := by
  unfold WkbPoly.mulParabTaylor parabTaylorCoeff
  simp only [WkbPoly.eval_sumFinset, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [WkbPoly.eval_mulTPow, WkbPoly.eval_mulSmooth]; push_cast; ring
  · rw [WkbPoly.eval_zero]; simp

/-- **3-Step 1D Parabolic Taylor Remainder Bound:** for any smooth `F : R3 → ℝ`, `p₀ = pt3 x₀' z₀`,
`r₀ > 0`, and order `N`, the parabolic Taylor expansion up to `s^N` has remainder
`≤ C * s ^ (N + 1) * (1 + |t|) ^ (N + 1)` uniformly for `s ∈ (0, 1]`, `‖y‖ ≤ 1/2`, `|s² t| ≤ r₀`. -/
theorem parab_taylor_remainder_bound {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x₀ : R2) (z₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |F (pt3 (x₀ + s • y) (z₀ + s ^ 2 * t)) -
            ∑ k ∈ Finset.range (N + 1), s ^ k * parabTaylorCoeff F (pt3 x₀ z₀) k y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
  set p₀ : R3 := pt3 x₀ z₀
  set R : ℝ := 2 + r₀
  -- Uniform C⁰ bound on all iterated directional derivatives of order ≤ N+1 in each direction
  have hexM : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ≤ N + 1, ∀ b ≤ N + 1, ∀ c ≤ N + 1,
      ∀ z ∈ Metric.closedBall p₀ R,
        |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) z| ≤ M := by
    have hpt : ∀ a b c : ℕ, ∃ m : ℝ, 0 ≤ m ∧ ∀ z ∈ Metric.closedBall p₀ R,
        |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) z| ≤ m := fun a b c => by
      have hc : Continuous (iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F))) :=
        (contDiff_iterDirDerivR 0 a
          (contDiff_iterDirDerivR 1 b (contDiff_iterDirDerivR 2 c hF))).continuous
      obtain ⟨m, hm⟩ := (isCompact_closedBall p₀ R).exists_bound_of_continuousOn hc.continuousOn
      exact ⟨max m 0, le_max_right _ _, fun z hz =>
        (by simpa [Real.norm_eq_abs] using hm z hz : |_| ≤ m).trans (le_max_left _ _)⟩
    choose m hm_nn hm_le using hpt
    refine ⟨∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2), ∑ c ∈ Finset.range (N + 2),
        m a b c,
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => hm_nn a b c,
      fun a ha b hb c hc z hz => ?_⟩
    have hmem : ∀ {k : ℕ}, k ≤ N + 1 → k ∈ Finset.range (N + 2) := fun hk =>
      Finset.mem_range.mpr (by omega)
    calc |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) z|
        ≤ m a b c := hm_le a b c z hz
      _ ≤ ∑ c' ∈ Finset.range (N + 2), m a b c' :=
          Finset.single_le_sum (fun c' _ => hm_nn a b c') (hmem hc)
      _ ≤ ∑ b' ∈ Finset.range (N + 2), ∑ c' ∈ Finset.range (N + 2), m a b' c' :=
          Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun c' _ => hm_nn a b' c') (hmem hb)
      _ ≤ _ := Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ =>
          Finset.sum_nonneg fun c' _ => hm_nn a' b' c') (hmem ha)
  obtain ⟨M, hM_nn, hM_le⟩ := hexM
  set K3 : ℝ := ((N + 1 : ℕ) : ℝ) ^ 3
  set C : ℝ := M * (1 + (N + 1 : ℝ) + (N + 1 : ℝ) ^ 2 + K3)
  refine ⟨C, by positivity, fun s hs hs1 y hy t ht => ?_⟩
  have hy0 : |y 0| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans hy
  have hy1 : |y 1| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y 1).trans hy
  have hy0_1 : |y 0| ≤ 1 := hy0.trans (by norm_num)
  have hy1_1 : |y 1| ≤ 1 := hy1.trans (by norm_num)
  have ht1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hfac_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (Nat.factorial k : ℝ) := fun k => by
    exact_mod_cast Nat.factorial_pos k
  have hfac_inv_le1 : ∀ k : ℕ, (Nat.factorial k : ℝ)⁻¹ ≤ 1 := fun k =>
    inv_le_one_of_one_le₀ (hfac_ge1 k)
  -- Key points along the 3 coordinate steps
  set q1 : R3 := p₀ + (s * y 0) • b3 0
  set q2 : R3 := q1 + (s * y 1) • b3 1
  set q3 : R3 := q2 + (s ^ 2 * t) • b3 2
  have hq3_eq : pt3 (x₀ + s • y) (z₀ + s ^ 2 * t) = q3 := by
    rw [pt3_shift]; simp only [q3, q2, q1, p₀, PiLp.smul_apply, smul_eq_mul]
  rw [hq3_eq]
  -- Helper: all intermediate points lie in closedBall p₀ R
  have hball_step : ∀ (α β γ : ℝ), |α| ≤ 1 → |β| ≤ 1 → |γ| ≤ r₀ →
      p₀ + α • b3 0 + β • b3 1 + γ • b3 2 ∈ Metric.closedBall p₀ R := fun α β γ hα hβ hγ => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : p₀ + α • b3 0 + β • b3 1 + γ • b3 2 - p₀ =
        α • b3 0 + β • b3 1 + γ • b3 2 := by abel
    rw [hsub]
    calc ‖α • b3 0 + β • b3 1 + γ • b3 2‖
        ≤ ‖α • b3 0 + β • b3 1‖ + ‖γ • b3 2‖ := norm_add_le _ _
      _ ≤ ‖α • b3 0‖ + ‖β • b3 1‖ + ‖γ • b3 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = |α| + |β| + |γ| := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ R := by dsimp [R]; linarith
  have hsy0 : |s * y 0| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs]; nlinarith [abs_nonneg (y 0)]
  have hsy1 : |s * y 1| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs]; nlinarith [abs_nonneg (y 1)]
  have hline_cd : ∀ (q : R3) (i : Fin 3), ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 i) :=
    fun q i => contDiff_const.add (contDiff_id.smul contDiff_const)
  -- Step 1: 1D Taylor in b3 2 at q2 with increment s² t
  have hstep1 : |F q3 - ∑ c ∈ Finset.range (N + 1),
        ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) * iterDirDerivR 2 c F q2| ≤
      M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
    have ht1d := taylor1D_abs_bound (f := fun τ : ℝ => F (q2 + τ • b3 2))
      (hF.comp (hline_cd q2 2)) N (h := s ^ 2 * t) (M := M) fun τ hτ => by
        rw [iteratedDeriv_comp_line 2 (N + 1) hF q2 τ]
        have hmem : q2 + τ • b3 2 ∈ Metric.closedBall p₀ R :=
          hball_step (s * y 0) (s * y 1) τ hsy0 hsy1 (hτ.trans ht)
        exact hM_le 0 (Nat.zero_le _) 0 (Nat.zero_le _) (N + 1) le_rfl _ hmem
    have hsum_eq : ∑ c ∈ Finset.range (N + 1),
        ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
          iteratedDeriv c (fun τ : ℝ => F (q2 + τ • b3 2)) 0 =
        ∑ c ∈ Finset.range (N + 1),
          ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) * iterDirDerivR 2 c F q2 :=
      Finset.sum_congr rfl fun c _ => by
        rw [iteratedDeriv_comp_line 2 c hF q2 0, zero_smul, add_zero]
    rw [hsum_eq] at ht1d
    refine ht1d.trans ?_
    have hs2 : |s ^ 2 * t| ^ (N + 1) ≤ s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hs), mul_pow]
      have hsp : (s ^ 2) ^ (N + 1) ≤ s ^ (N + 1) := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hs.le hs1 (by omega)
      have htp : |t| ^ (N + 1) ≤ (1 + |t|) ^ (N + 1) :=
        pow_le_pow_left₀ (abs_nonneg t) (by linarith) (N + 1)
      exact mul_le_mul hsp htp (pow_nonneg (abs_nonneg t) _) (pow_nonneg hs.le _)
    calc M * |s ^ 2 * t| ^ (N + 1) / (Nat.factorial N : ℝ)
        ≤ M * |s ^ 2 * t| ^ (N + 1) := div_le_self (mul_nonneg hM_nn (pow_nonneg (abs_nonneg _) _))
          (hfac_ge1 N)
      _ ≤ M * (s ^ (N + 1) * (1 + |t|) ^ (N + 1)) := mul_le_mul_of_nonneg_left hs2 hM_nn
      _ = M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by ring
  -- Step 2: for each c ≤ N, 1D Taylor of iterDirDerivR 2 c F in b3 1 at q1 with increment s * y 1
  have hstep2_c : ∀ c ∈ Finset.range (N + 1),
      |iterDirDerivR 2 c F q2 - ∑ b ∈ Finset.range (N + 1),
          ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
            iterDirDerivR 1 b (iterDirDerivR 2 c F) q1| ≤ M * s ^ (N + 1) := fun c hc => by
    have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hFc := contDiff_iterDirDerivR 2 c hF
    have ht1d := taylor1D_abs_bound (f := fun τ : ℝ => iterDirDerivR 2 c F (q1 + τ • b3 1))
      (hFc.comp (hline_cd q1 1)) N (h := s * y 1) (M := M) fun τ hτ => by
        rw [iteratedDeriv_comp_line 1 (N + 1) hFc q1 τ]
        have hmem : q1 + τ • b3 1 ∈ Metric.closedBall p₀ R := by
          simpa [q1] using hball_step (s * y 0) τ 0 hsy0 (hτ.trans hsy1) (by simpa using hr₀.le)
        exact hM_le 0 (Nat.zero_le _) (N + 1) le_rfl c (by omega) _ hmem
    have hsum_eq : ∑ b ∈ Finset.range (N + 1),
        ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
          iteratedDeriv b (fun τ : ℝ => iterDirDerivR 2 c F (q1 + τ • b3 1)) 0 =
        ∑ b ∈ Finset.range (N + 1),
          ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
            iterDirDerivR 1 b (iterDirDerivR 2 c F) q1 :=
      Finset.sum_congr rfl fun b _ => by
        rw [iteratedDeriv_comp_line 1 b hFc q1 0, zero_smul, add_zero]
    rw [hsum_eq] at ht1d
    refine ht1d.trans ?_
    have hsy : |s * y 1| ^ (N + 1) ≤ s ^ (N + 1) := by
      rw [abs_mul, abs_of_pos hs, mul_pow]
      have : |y 1| ^ (N + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hy1_1
      nlinarith [pow_nonneg hs.le (N + 1)]
    calc M * |s * y 1| ^ (N + 1) / (Nat.factorial N : ℝ)
        ≤ M * |s * y 1| ^ (N + 1) := div_le_self (mul_nonneg hM_nn (pow_nonneg (abs_nonneg _) _))
          (hfac_ge1 N)
      _ ≤ M * s ^ (N + 1) := mul_le_mul_of_nonneg_left hsy hM_nn
  -- Step 3: for each b, c ≤ N, 1D Taylor in b3 0 at p₀ with increment s * y 0
  have hstep3_bc : ∀ b ∈ Finset.range (N + 1), ∀ c ∈ Finset.range (N + 1),
      |iterDirDerivR 1 b (iterDirDerivR 2 c F) q1 - ∑ a ∈ Finset.range (N + 1),
          ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
            iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀| ≤
        M * s ^ (N + 1) := fun b hb c hc => by
    have hb_le : b ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hFbc := contDiff_iterDirDerivR 1 b (contDiff_iterDirDerivR 2 c hF)
    have ht1d := taylor1D_abs_bound
      (f := fun τ : ℝ => iterDirDerivR 1 b (iterDirDerivR 2 c F) (p₀ + τ • b3 0))
      (hFbc.comp (hline_cd p₀ 0)) N (h := s * y 0) (M := M) fun τ hτ => by
        rw [iteratedDeriv_comp_line 0 (N + 1) hFbc p₀ τ]
        have hmem : p₀ + τ • b3 0 ∈ Metric.closedBall p₀ R := by
          simpa using hball_step τ 0 0 (hτ.trans hsy0) (by norm_num) (by simpa using hr₀.le)
        exact hM_le (N + 1) le_rfl b (by omega) c (by omega) _ hmem
    have hsum_eq : ∑ a ∈ Finset.range (N + 1),
        ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
          iteratedDeriv a (fun τ : ℝ => iterDirDerivR 1 b (iterDirDerivR 2 c F) (p₀ + τ • b3 0)) 0 =
        ∑ a ∈ Finset.range (N + 1),
          ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
            iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀ :=
      Finset.sum_congr rfl fun a _ => by
        rw [iteratedDeriv_comp_line 0 a hFbc p₀ 0, zero_smul, add_zero]
    rw [hsum_eq] at ht1d
    refine ht1d.trans ?_
    have hsy : |s * y 0| ^ (N + 1) ≤ s ^ (N + 1) := by
      rw [abs_mul, abs_of_pos hs, mul_pow]
      have : |y 0| ^ (N + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hy0_1
      nlinarith [pow_nonneg hs.le (N + 1)]
    calc M * |s * y 0| ^ (N + 1) / (Nat.factorial N : ℝ)
        ≤ M * |s * y 0| ^ (N + 1) := div_le_self (mul_nonneg hM_nn (pow_nonneg (abs_nonneg _) _))
          (hfac_ge1 N)
      _ ≤ M * s ^ (N + 1) := mul_le_mul_of_nonneg_left hsy hM_nn
  -- Combine Steps 1, 2, 3 into the full cubic sum S3 and compare with parabolic sum Sp
  let term : ℕ → ℕ → ℕ → ℝ := fun a b c =>
    ((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ *
      iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀ *
      s ^ (a + b + 2 * c) * (y 0) ^ a * (y 1) ^ b * t ^ c
  set S1 : ℝ := ∑ c ∈ Finset.range (N + 1),
    ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) * iterDirDerivR 2 c F q2
  set S2 : ℝ := ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
      (((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
        iterDirDerivR 1 b (iterDirDerivR 2 c F) q1)
  set S3 : ℝ := ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    ∑ a ∈ Finset.range (N + 1), term a b c
  set Sp : ℝ := ∑ k ∈ Finset.range (N + 1), s ^ k * parabTaylorCoeff F p₀ k y t
  -- Bound |S1 - S2|
  have h12 : |S1 - S2| ≤ M * (N + 1 : ℝ) * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
    have hdiff : S1 - S2 = ∑ c ∈ Finset.range (N + 1),
        ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
          (iterDirDerivR 2 c F q2 - ∑ b ∈ Finset.range (N + 1),
            ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
              iterDirDerivR 1 b (iterDirDerivR 2 c F) q1) := by
      simp only [S1, S2, ← Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    rw [hdiff]
    calc |∑ c ∈ Finset.range (N + 1), _|
        ≤ ∑ c ∈ Finset.range (N + 1),
            |((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.range (N + 1), M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
            abs_pow, abs_mul, abs_of_pos (sq_pos_of_pos hs), mul_pow]
          have hcoef : (Nat.factorial c : ℝ)⁻¹ * ((s ^ 2) ^ c * |t| ^ c) ≤
              (1 + |t|) ^ (N + 1) := by
            have h1 : (Nat.factorial c : ℝ)⁻¹ ≤ 1 := hfac_inv_le1 c
            have h2 : (s ^ 2) ^ c ≤ 1 := pow_le_one₀ (sq_nonneg s) (by nlinarith)
            have h3 : |t| ^ c ≤ (1 + |t|) ^ (N + 1) :=
              (pow_le_pow_left₀ (abs_nonneg t) (by linarith) c).trans
                (pow_le_pow_right₀ ht1 (by omega))
            have h23 : (s ^ 2) ^ c * |t| ^ c ≤ 1 * (1 + |t|) ^ (N + 1) :=
              mul_le_mul h2 h3 (pow_nonneg (abs_nonneg t) c) zero_le_one
            rw [one_mul] at h23
            calc (Nat.factorial c : ℝ)⁻¹ * ((s ^ 2) ^ c * |t| ^ c)
                ≤ 1 * (1 + |t|) ^ (N + 1) := mul_le_mul h1 h23
                  (mul_nonneg (pow_nonneg (sq_nonneg s) c) (pow_nonneg (abs_nonneg t) c))
                  zero_le_one
              _ = (1 + |t|) ^ (N + 1) := one_mul _
          calc _ ≤ (1 + |t|) ^ (N + 1) * (M * s ^ (N + 1)) :=
                mul_le_mul hcoef (hstep2_c c hc) (abs_nonneg _) (pow_nonneg (by positivity) _)
            _ = M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by ring
      _ = M * (N + 1 : ℝ) * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Bound |S2 - S3|
  have h23 : |S2 - S3| ≤ M * (N + 1 : ℝ) ^ 2 * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
    have hS3_rew : S3 = ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
          (((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
            ∑ a ∈ Finset.range (N + 1),
              ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
                iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [term, Nat.cast_mul, _root_.mul_inv_rev, mul_pow, pow_add, pow_mul]; ring
    have hdiff : S2 - S3 = ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
          ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
          (iterDirDerivR 1 b (iterDirDerivR 2 c F) q1 - ∑ a ∈ Finset.range (N + 1),
            ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
              iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀) := by
      rw [hS3_rew]; simp only [S2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          |((Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c) *
            ((Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b) *
            (iterDirDerivR 1 b (iterDirDerivR 2 c F) q1 - ∑ a ∈ Finset.range (N + 1),
              ((Nat.factorial a : ℝ)⁻¹ * (s * y 0) ^ a) *
                iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀)| ≤
        ∑ _c ∈ Finset.range (N + 1), ∑ _b ∈ Finset.range (N + 1),
          M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
      refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb => ?_
      have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      rw [abs_mul, abs_mul]
      have hc_bd : |(Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c| ≤ (1 + |t|) ^ (N + 1) := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow, abs_mul,
          abs_of_pos (sq_pos_of_pos hs), mul_pow]
        have h1 : (Nat.factorial c : ℝ)⁻¹ ≤ 1 := hfac_inv_le1 c
        have h2 : (s ^ 2) ^ c ≤ 1 := pow_le_one₀ (sq_nonneg s) (by nlinarith)
        have h3 : |t| ^ c ≤ (1 + |t|) ^ (N + 1) :=
          (pow_le_pow_left₀ (abs_nonneg t) (by linarith) c).trans
            (pow_le_pow_right₀ ht1 (by omega))
        have h23 : (s ^ 2) ^ c * |t| ^ c ≤ (1 + |t|) ^ (N + 1) := by
          simpa using mul_le_mul h2 h3 (pow_nonneg (abs_nonneg t) c) zero_le_one
        simpa using mul_le_mul h1 h23
          (mul_nonneg (pow_nonneg (sq_nonneg s) c) (pow_nonneg (abs_nonneg t) c)) zero_le_one
      have hb_bd : |(Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow]
        have h1 : (Nat.factorial b : ℝ)⁻¹ ≤ 1 := hfac_inv_le1 b
        have h2 : |s * y 1| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) hsy1
        simpa using mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) b) zero_le_one
      have hcb : |(Nat.factorial c : ℝ)⁻¹ * (s ^ 2 * t) ^ c| *
          |(Nat.factorial b : ℝ)⁻¹ * (s * y 1) ^ b| ≤ (1 + |t|) ^ (N + 1) := by
        simpa using mul_le_mul hc_bd hb_bd (abs_nonneg _) (pow_nonneg (by positivity) _)
      calc _ ≤ (1 + |t|) ^ (N + 1) * (M * s ^ (N + 1)) :=
            mul_le_mul hcb (hstep3_bc b hb c hc) (abs_nonneg _) (pow_nonneg (by positivity) _)
        _ = M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by ring
    exact hterm_le.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  -- Bound |S3 - Sp|: Sp is the exact subset of S3 with a + b + 2*c ≤ N!
  have hSp_eq : Sp = ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      ∑ a ∈ Finset.range (N + 1), if a + b + 2 * c ≤ N then term a b c else 0 := by
    have h1 : Sp = ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
        ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
          if a + b + 2 * c = k then term a b c else 0 := by
      unfold Sp parabTaylorCoeff
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.mul_sum]
      have hexp : ∀ {m : ℕ} (hm : k ≤ m) (f : ℕ → ℝ),
          (∀ j, k < j → f j = 0) →
          ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (m + 1), f j :=
        fun hm f hf => Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun j _ hnot =>
          hf j (by rw [Finset.mem_range] at hnot; omega)
      refine (hexp hk_le _ fun a ha => by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun b _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun c _ => by
            have hne : a + b + 2 * c ≠ k := by omega
            simp [hne]).trans (Finset.sum_congr rfl fun a _ => ?_)
      rw [Finset.mul_sum]
      refine (hexp hk_le _ fun b hb => by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun c _ => by
          have hne : a + b + 2 * c ≠ k := by omega
          simp [hne]).trans (Finset.sum_congr rfl fun b _ => ?_)
      rw [Finset.mul_sum]
      refine (hexp hk_le _ fun c hc => by
        have hne : a + b + 2 * c ≠ k := by omega
        simp [hne]).trans (Finset.sum_congr rfl fun c _ => ?_)
      split_ifs with h
      · subst h; simp only [term]; ring
      · simp
    rw [h1, Finset.sum_comm]
    -- Reorder (a, k, b, c) -> (a, b, c, k) -> (c, b, a)
    trans ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N + 1), if a + b + 2 * c = k then term a b c else 0
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · have hcollapse : ∀ a b c : ℕ,
          (∑ k ∈ Finset.range (N + 1), if a + b + 2 * c = k then term a b c else 0) =
            if a + b + 2 * c ≤ N then term a b c else 0 := fun a b c => by
        by_cases hle : a + b + 2 * c ≤ N
        · rw [ite_eq_left hle, Finset.sum_eq_single (a + b + 2 * c)]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hle]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne : a + b + 2 * c ≠ k := by omega
          simp [hne]
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      trans ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
          if a + b + 2 * c ≤ N then term a b c else 0
      · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · exact Finset.sum_comm
  have h3p : |S3 - Sp| ≤ M * K3 * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
    have hdiff : S3 - Sp = ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ∑ a ∈ Finset.range (N + 1), if a + b + 2 * c ≤ N then 0 else term a b c := by
      rw [hSp_eq]; simp only [S3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [hdiff]
    calc |∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), _|
        ≤ ∑ c ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
            |if a + b + 2 * c ≤ N then 0 else term a b c| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _c ∈ Finset.range (N + 1), ∑ _b ∈ Finset.range (N + 1), ∑ _a ∈ Finset.range (N + 1),
            M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
          refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb =>
            Finset.sum_le_sum fun a ha => ?_
          have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hb_le : b ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          split_ifs with hle
          · rw [abs_zero]; positivity
          · have hgt : N + 1 ≤ a + b + 2 * c := by omega
            have hinv_nn : (0 : ℝ) ≤
                ((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ :=
              inv_nonneg.mpr (Nat.cast_nonneg _)
            simp only [term, abs_mul, abs_pow, abs_of_nonneg hinv_nn, abs_of_pos hs]
            have hinv : ((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ ≤ 1 := by
              refine inv_le_one_of_one_le₀ ?_
              exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
                (Nat.factorial_pos c)
            have hder : |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀| ≤ M :=
              hM_le a (by omega) b (by omega) c (by omega) p₀
                (Metric.mem_closedBall_self (by dsimp [R]; linarith))
            have hsp : s ^ (a + b + 2 * c) ≤ s ^ (N + 1) :=
              pow_le_pow_of_le_one hs.le hs1 hgt
            have hy0p : |y 0| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) hy0_1
            have hy1p : |y 1| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) hy1_1
            have htp : |t| ^ c ≤ (1 + |t|) ^ (N + 1) :=
              (pow_le_pow_left₀ (abs_nonneg t) (by linarith) c).trans
                (pow_le_pow_right₀ ht1 (by omega))
            have h1 : ((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ *
                |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀| ≤ M := by
              simpa using mul_le_mul hinv hder (abs_nonneg _) zero_le_one
            have h2 : |y 0| ^ a * |y 1| ^ b ≤ 1 := by
              simpa using mul_le_mul hy0p hy1p (pow_nonneg (abs_nonneg _) b) zero_le_one
            have h3 : s ^ (a + b + 2 * c) * |y 0| ^ a * |y 1| ^ b * |t| ^ c ≤
                s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
              calc s ^ (a + b + 2 * c) * |y 0| ^ a * |y 1| ^ b * |t| ^ c
                  = s ^ (a + b + 2 * c) * (|y 0| ^ a * |y 1| ^ b) * |t| ^ c := by ring
                _ ≤ s ^ (N + 1) * 1 * (1 + |t|) ^ (N + 1) := by
                    refine mul_le_mul (mul_le_mul hsp h2 (by positivity) (by positivity)) htp
                      (by positivity) (by positivity)
                _ = s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by ring
            calc _ = (((Nat.factorial a * Nat.factorial b * Nat.factorial c : ℕ) : ℝ)⁻¹ *
                  |iterDirDerivR 0 a (iterDirDerivR 1 b (iterDirDerivR 2 c F)) p₀|) *
                  (s ^ (a + b + 2 * c) * |y 0| ^ a * |y 1| ^ b * |t| ^ c) := by ring
              _ ≤ M * (s ^ (N + 1) * (1 + |t|) ^ (N + 1)) :=
                  mul_le_mul h1 h3 (by positivity) hM_nn
              _ = M * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by ring
      _ = M * K3 * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
          simp [K3, Finset.sum_const, nsmul_eq_mul]; ring
  -- Triangle inequality: |F q3 - Sp| ≤ |F q3 - S1| + |S1 - S2| + |S2 - S3| + |S3 - Sp|
  have htri : |F q3 - Sp| ≤ |F q3 - S1| + |S1 - S2| + |S2 - S3| + |S3 - Sp| := by
    have hsplit : F q3 - Sp = (F q3 - S1) + (S1 - S2) + (S2 - S3) + (S3 - Sp) := by ring
    rw [hsplit]
    calc |(F q3 - S1) + (S1 - S2) + (S2 - S3) + (S3 - Sp)|
        ≤ |(F q3 - S1) + (S1 - S2) + (S2 - S3)| + |S3 - Sp| := abs_add_le _ _
      _ ≤ |(F q3 - S1) + (S1 - S2)| + |S2 - S3| + |S3 - Sp| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |F q3 - S1| + |S1 - S2| + |S2 - S3| + |S3 - Sp| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  dsimp only [C]
  linarith

end WkbPolyAndODE

/-! ## Section 3: Arbitrary-order boundary-localized WKB quasimodes on `Q_L` -/

section WkbQuasimode

/-- Standard smooth tangential bump `χ` on `ℝ²` (`1` on `‖y‖ ≤ 1/4`, `0` on `‖y‖ ≥ 1/2`). -/
def chiBump : ContDiffBump (0 : R2) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Complex-valued tangential bump `χ : R2 → ℂ`. -/
def chiFun (y : R2) : ℂ := ((chiBump y : ℝ) : ℂ)

theorem contDiff_chiFun : ContDiff ℝ (⊤ : ℕ∞) chiFun :=
  Complex.ofRealCLM.contDiff.comp chiBump.contDiff

theorem chiFun_supp (y : R2) (hy : (1 / 2 : ℝ) ≤ ‖y‖) : chiFun y = 0 := by
  unfold chiFun
  rw [chiBump.zero_of_le_dist (by simpa [chiBump, dist_zero_right] using hy), Complex.ofReal_zero]

/-- Smooth 1D normal cutoff `η` (`1` on `|z| ≤ r₀/2`, `0` on `|z| ≥ r₀`). -/
def etaBump (r₀ : ℝ) (hr₀ : 0 < r₀) : ContDiffBump (0 : ℝ) :=
  ⟨r₀ / 2, r₀, by positivity, by linarith⟩

/-- Tangential `L²` mass `∫_{-1/2}^{1/2} ∫_{-1/2}^{1/2} χ(y₀, y₁)² dy₁ dy₀ > 0`. -/
def chiIntegral2D : ℝ :=
  ∫ y₀ in (-1 / 2 : ℝ)..(1 / 2), ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2),
    (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2

private theorem intervalIntegral_sub_le_of_nonneg {a b c d : ℝ} (hab : a ≤ b) (_hbc : b ≤ c)
    (hcd : c ≤ d) {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x) :
    ∫ x in b..c, g x ≤ ∫ x in a..d, g x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) a b) (hg.intervalIntegrable (μ := volume) b d)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) b c) (hg.intervalIntegrable (μ := volume) c d)
  have hnn1 : 0 ≤ ∫ x in a..b, g x := intervalIntegral.integral_nonneg hab fun x _ => hnn x
  have hnn2 : 0 ≤ ∫ x in c..d, g x := intervalIntegral.integral_nonneg hcd fun x _ => hnn x
  linarith

theorem chiIntegral2D_pos : 0 < chiIntegral2D := by
  unfold chiIntegral2D
  have hcont : Continuous (fun p : ℝ × ℝ => (chiBump (p.1 • e2 0 + p.2 • e2 1)) ^ 2) := by
    have hlin : Continuous (fun p : ℝ × ℝ => p.1 • e2 0 + p.2 • e2 1) := by fun_prop
    exact (chiBump.continuous.comp hlin).pow 2
  have hinner_ge : ∀ y₀ ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
      (1 / 4 : ℝ) ≤ ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 := by
    intro y₀ hy₀
    have hci : Continuous (fun y₁ : ℝ => (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) :=
      (chiBump.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).pow 2
    have hsub1 : ∫ y₁ in (-1 / 8 : ℝ)..(1 / 8), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 ≤
        ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 :=
      intervalIntegral_sub_le_of_nonneg (by norm_num) (by norm_num) (by norm_num) hci
        fun _ => sq_nonneg _
    have heq1 : ∫ y₁ in (-1 / 8 : ℝ)..(1 / 8), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 = 1 / 4 := by
      have hconst : Set.EqOn (fun y₁ : ℝ => (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) (fun _ => 1)
          (Set.uIcc (-1 / 8 : ℝ) (1 / 8)) := fun y₁ hy₁ => by
        rw [Set.uIcc_of_le (by norm_num)] at hy₁
        have hnorm : ‖y₀ • e2 0 + y₁ • e2 1‖ ≤ 1 / 4 := by
          have hsq : ‖y₀ • e2 0 + y₁ • e2 1‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, e2,
              EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
              Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
            have h0 : y₀ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith [hy₀.1]) hy₀.2
            have h1 : y₁ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith [hy₁.1]) hy₁.2
            nlinarith
          nlinarith [norm_nonneg (y₀ • e2 0 + y₁ • e2 1)]
        have hone := chiBump.one_of_mem_closedBall (x := y₀ • e2 0 + y₁ • e2 1)
          (by simpa [Metric.mem_closedBall, dist_zero_right, chiBump] using hnorm)
        dsimp only; rw [hone, one_pow]
      rw [intervalIntegral.integral_congr hconst]
      simp; norm_num
    linarith
  have houter_cont : Continuous (fun y₀ : ℝ =>
      ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _
  have houter_nn : ∀ y₀ : ℝ,
      0 ≤ ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 := fun y₀ =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hsub2 : ∫ y₀ in (-1 / 8 : ℝ)..(1 / 8),
        (∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) ≤
      ∫ y₀ in (-1 / 2 : ℝ)..(1 / 2),
        (∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) :=
    intervalIntegral_sub_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
      houter_cont houter_nn
  have hlb : (1 / 16 : ℝ) ≤ ∫ y₀ in (-1 / 8 : ℝ)..(1 / 8),
      (∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2) := by
    have hc : ∫ _y₀ in (-1 / 8 : ℝ)..(1 / 8), (1 / 4 : ℝ) = 1 / 16 := by simp; norm_num
    rw [← hc]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (houter_cont.intervalIntegrable _ _) hinner_ge
  linarith

/-- Elementary polynomial-vs-exponential absorption: for `c > 0` and `D : ℕ`,
`(1 + t)^D * exp(-c * t) ≤ C * exp(-(c/2) * t)` for all `t ≥ 0`. -/
theorem exp_poly_bound {c : ℝ} (hc : 0 < c) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ D * Real.exp (-c * t) ≤ C * Real.exp (-(c / 2) * t) := by
  set a : ℝ := c / 2
  have ha : 0 < a := by positivity
  set C : ℝ := (2 : ℝ) ^ D * (1 + (Nat.factorial D : ℝ) / a ^ D)
  refine ⟨C, by positivity, fun t ht => ?_⟩
  have hsplit : Real.exp (-c * t) = Real.exp (-a * t) * Real.exp (-a * t) := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1t : (1 + t) ^ D ≤ (2 : ℝ) ^ D * (1 + t ^ D) := by
    have hmax : 1 + t ≤ 2 * max 1 t := by
      have := le_max_left (1 : ℝ) t; have := le_max_right (1 : ℝ) t; linarith
    calc (1 + t) ^ D ≤ (2 * max 1 t) ^ D := pow_le_pow_left₀ (by linarith) hmax D
      _ = (2 : ℝ) ^ D * (max 1 t) ^ D := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ D * (1 + t ^ D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 t with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ht D]
  have hfac := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) D
  have htD : t ^ D * Real.exp (-a * t) ≤ (Nat.factorial D : ℝ) / a ^ D := by
    rw [neg_mul, Real.exp_neg, mul_comm (t ^ D), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    have h1 : (a * t) ^ D ≤ (Nat.factorial D : ℝ) * Real.exp (a * t) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos D))] at hfac
      linarith
    rw [mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha D)]
    nlinarith
  have h1e : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc (1 + t) ^ D * Real.exp (-a * t)
      ≤ ((2 : ℝ) ^ D * (1 + t ^ D)) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right h1t (Real.exp_pos _).le
    _ = (2 : ℝ) ^ D * (Real.exp (-a * t) + t ^ D * Real.exp (-a * t)) := by ring
    _ ≤ (2 : ℝ) ^ D * (1 + (Nat.factorial D : ℝ) / a ^ D) :=
        mul_le_mul_of_nonneg_left (add_le_add h1e htD) (by positivity)

/-- Super-polynomial exponential decay in the cutoff zone `t ≥ a / s²`:
`exp(-c * t) ≤ C * s^M * exp(-(c/2) * t)` for all `s ∈ (0, 1]` and `t ≥ a / s²`. -/
theorem exp_superpoly_bound {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ t : ℝ, a / s ^ 2 ≤ t →
      Real.exp (-c * t) ≤ C * s ^ M * Real.exp (-(c / 2) * t) := by
  set α : ℝ := c * a / 2
  have hα : 0 < α := by positivity
  set C : ℝ := (Nat.factorial M : ℝ) / α ^ M
  refine ⟨C, by positivity, fun s hs hs1 t ht => ?_⟩
  have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hlow : α / s ^ 2 ≤ (c / 2) * t := by
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ c / 2)
    have hrew : α / s ^ 2 = (c / 2) * (a / s ^ 2) := by dsimp [α]; ring
    linarith
  have hfac := Real.pow_div_factorial_le_exp (α / s ^ 2) (by positivity : (0 : ℝ) ≤ α / s ^ 2) M
  have hexp_le : (α / s ^ 2) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp ((c / 2) * t) :=
    hfac.trans (Real.exp_le_exp.mpr hlow)
  have hinv : Real.exp (-(c / 2) * t) ≤ C * (s ^ 2) ^ M := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hprod1 : (C * (s ^ 2) ^ M) * ((α / s ^ 2) ^ M / (Nat.factorial M : ℝ)) = 1 := by
      have hfac0 : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      have hα0 : α ^ M ≠ 0 := (pow_pos hα M).ne'
      have hs0 : (s ^ 2) ^ M ≠ 0 := (pow_pos (sq_pos_of_pos hs) M).ne'
      rw [div_pow]
      dsimp only [C]
      field_simp [hfac0, hα0, hs0]
    calc (1 : ℝ) = (C * (s ^ 2) ^ M) * ((α / s ^ 2) ^ M / (Nat.factorial M : ℝ)) := hprod1.symm
      _ ≤ (C * (s ^ 2) ^ M) * Real.exp ((c / 2) * t) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hs2 : (s ^ 2) ^ M ≤ s ^ M := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
  exact hinv.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))

/-- Exact 3D iterated interval-integral Fubini formula for `boxSetND b3 L` (`ℂ`-valued). -/
theorem integral_boxSetND_3D_eq {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ u₀ in (-L / 2)..(L / 2), ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2),
        f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) := by
  rw [integral_boxSetND_eq_iterated b3 hL 2 hf]
  let g : (ℝ × ℝ) → ℂ := fun p =>
    ∫ z in (-L / 2)..(L / 2), f (pt3 (p.1 • e2 0 + p.2 • e2 1) z)
  have hg_cont : Continuous g := by
    have hf3 : Continuous (fun q : (ℝ × ℝ) × ℝ => f (pt3 (q.1.1 • e2 0 + q.1.2 • e2 1) q.2)) := by
      refine hf.comp ?_
      unfold pt3; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf3 _ _
  have hbp : ∀ (y : Fin 2 → ℝ) (z : ℝ),
      boxPoint b3 2 z y = pt3 (y 0 • e2 0 + y 1 • e2 1) z := fun y z => by
    ext i
    have hi : ⟪b3 i, boxPoint b3 2 z y⟫ = boxPoint b3 2 z y i := by
      simp [b3, EuclideanSpace.inner_single_left]
    rw [← hi]
    match i with
    | 0 =>
      have h0 := boxPoint_inner_succAbove b3 2 z y 0
      simp only [Fin.succAbove, Fin.castSucc_zero, Fin.reduceLT, ↓reduceIte] at h0
      rw [h0]; simp [pt3, e2, EuclideanSpace.single]
    | 1 =>
      have h1 := boxPoint_inner_succAbove b3 2 z y 1
      have hlt : (1 : Fin 2).castSucc < (2 : Fin 3) := by decide
      simp only [Fin.succAbove, hlt, ↓reduceIte] at h1
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, h1]
      simp [pt3, e2, EuclideanSpace.single]
    | 2 =>
      rw [boxPoint_inner_same b3 2 z y]; simp [pt3]
  have hcongr : ∫ y in boxCube 2 L, ∫ z in (-L / 2)..(L / 2), f (boxPoint b3 2 z y) =
      ∫ y in boxCube 2 L, g (MeasurableEquiv.finTwoArrow y) := by
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    simp only [g, MeasurableEquiv.finTwoArrow_apply]
    exact intervalIntegral.integral_congr fun z _ => by rw [hbp]
  rw [hcongr]
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹'
      (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) = boxCube 2 L := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.finTwoArrow_apply, boxCube,
      Set.mem_univ_pi, Fin.forall_fin_two]
  rw [← hpre, (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding g _]
  have hint_prod : IntegrableOn g (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2))
      (volume.prod volume) := by
    refine (hg_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -L / 2) (b := L / 2)).prod
        (isCompact_Icc (a := -L / 2) (b := L / 2)))).mono_set ?_
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod g hint_prod]
  have hle : -L / 2 ≤ L / 2 := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  exact intervalIntegral.integral_congr fun u₀ _ => (intervalIntegral.integral_of_le hle).symm

/-- Real-valued 3D iterated interval-integral Fubini formula for `boxSetND b3 L`. -/
theorem integral_boxSetND_3D_eq_real {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ u₀ in (-L / 2)..(L / 2), ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2),
        f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) := by
  have hfc : Continuous (fun x : R3 => ((f x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf
  have hc := congrArg Complex.re (integral_boxSetND_3D_eq hL hfc)
  have hlhs : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)).re = ∫ x in boxSetND b3 L, f x := by
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (integrableOn_boxSetND_of_continuous b3 L hfc)]
    rfl
  rw [hlhs] at hc
  refine hc.trans ?_
  have h1 : ∀ u₀ u₁ : ℝ,
      (∫ z in (-L / 2)..(L / 2), ((f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ)) =
        ((∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ) := fun u₀ u₁ => by
    rw [← Complex.ofRealCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · rfl
    · exact (hf.comp (by unfold pt3; fun_prop)).intervalIntegrable _ _
  simp_rw [h1]
  have h2 : ∀ u₀ : ℝ,
      (∫ u₁ in (-L / 2)..(L / 2),
          ((∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ)) =
        ((∫ u₁ in (-L / 2)..(L / 2),
          ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ) := fun u₀ => by
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · rfl
    · have hcont_p : Continuous (fun p : ℝ × ℝ => f (pt3 (u₀ • e2 0 + p.1 • e2 1) p.2)) :=
        hf.comp (by unfold pt3; fun_prop)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_p _ _).intervalIntegrable _ _
  simp_rw [h2]
  have hcont_outer : Continuous (fun u₀ : ℝ =>
      ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)) := by
    have hcont_p : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        f (pt3 (p.1.1 • e2 0 + p.1.2 • e2 1) p.2)) :=
      hf.comp (by unfold pt3; fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_p _ _) _ _
  have h3 : (∫ u₀ in (-L / 2)..(L / 2),
        ((∫ u₁ in (-L / 2)..(L / 2),
          ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ)) =
      ((∫ u₀ in (-L / 2)..(L / 2), ∫ u₁ in (-L / 2)..(L / 2),
        ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · rfl
    · exact hcont_outer.intervalIntegrable _ _
  rw [h3, Complex.ofReal_re]

/-- Parabolic-scaled box integral bound: if `f ≥ 0` is continuous on `R3`, vanishes when
`1/2 ≤ ‖s⁻¹ • (proj2 x - x₀)‖`, and satisfies `f x ≤ A_bd * exp(-c * (s²)⁻¹ * (x 2 + L/2))`
on `x ∈ boxSetND b3 L`, then `∫_{Q_L} f ≤ A_bd * s⁴ / c`. -/
theorem boxSetND_parab_integral_bound {L : ℝ} (hL : 0 < L) {x₀ : R2}
    {s c A_bd : ℝ} (hs : 0 < s) (hc : 0 < c) (hA : 0 ≤ A_bd)
    (hs_box0 : s / 2 < L / 2 - |x₀ 0|) (hs_box1 : s / 2 < L / 2 - |x₀ 1|)
    {f : R3 → ℝ} (hf : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ → f x = 0)
    (hf_le : ∀ x ∈ boxSetND b3 L,
      f x ≤ A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) :
    ∫ x in boxSetND b3 L, f x ≤ A_bd * s ^ 4 / c := by
  rw [integral_boxSetND_3D_eq_real hL hf]
  have hleL : -L / 2 ≤ L / 2 := by linarith
  have hpt3_mem : ∀ {u₀ u₁ w : ℝ},
      u₀ ∈ Set.Ioo (-L / 2) (L / 2) → u₁ ∈ Set.Ioo (-L / 2) (L / 2) →
      w ∈ Set.Ioo (-L / 2) (L / 2) →
      pt3 (u₀ • e2 0 + u₁ • e2 1) w ∈ boxSetND b3 L := by
    intro u₀ u₁ w hu0 hu1 hw i
    have hi : ⟪b3 i, pt3 (u₀ • e2 0 + u₁ • e2 1) w⟫ = pt3 (u₀ • e2 0 + u₁ • e2 1) w i := by
      simp [b3, EuclideanSpace.inner_single_left]
    rw [hi]
    fin_cases i
    · simpa [pt3, e2, EuclideanSpace.single] using Set.Ioo_subset_Ioc_self hu0
    · simpa [pt3, e2, EuclideanSpace.single] using Set.Ioo_subset_Ioc_self hu1
    · simpa [pt3] using Set.Ioo_subset_Ioc_self hw
  -- Bound the z-integral for any (u₀, u₁)
  have hz_bound : ∀ (u₀ u₁ : ℝ),
      ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) ≤
        if |u₀ - x₀ 0| ≤ s / 2 ∧ |u₁ - x₀ 1| ≤ s / 2 then A_bd * s ^ 2 / c else 0 := by
    intro u₀ u₁
    by_cases hu : |u₀ - x₀ 0| ≤ s / 2 ∧ |u₁ - x₀ 1| ≤ s / 2
    · rw [ite_eq_left hu]
      have hu0_mem : u₀ ∈ Set.Ioo (-L / 2) (L / 2) := by
        have h1 := abs_le.mp hu.1
        have h2 := neg_abs_le (x₀ 0); have h3 := le_abs_self (x₀ 0)
        constructor <;> linarith
      have hu1_mem : u₁ ∈ Set.Ioo (-L / 2) (L / 2) := by
        have h1 := abs_le.mp hu.2
        have h2 := neg_abs_le (x₀ 1); have h3 := le_abs_self (x₀ 1)
        constructor <;> linarith
      have hmono : ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) ≤
          ∫ z in (-L / 2)..(L / 2), A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (z + L / 2))) := by
        rw [intervalIntegral.integral_of_le hleL, intervalIntegral.integral_of_le hleL]
        refine setIntegral_mono_on
          ((hf.comp (by unfold pt3; fun_prop)).integrableOn_Ioc)
          ((by fun_prop : Continuous fun z =>
            A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (z + L / 2)))).integrableOn_Ioc)
          measurableSet_Ioc fun z hz => ?_
        have hcont_l : Continuous (fun w : ℝ => f (pt3 (u₀ • e2 0 + u₁ • e2 1) w)) :=
          hf.comp (by unfold pt3; fun_prop)
        have hcont_r : Continuous (fun w : ℝ =>
            A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (w + L / 2)))) := by fun_prop
        have hle_ioo : ∀ w ∈ Set.Ioo (-L / 2) (L / 2),
            f (pt3 (u₀ • e2 0 + u₁ • e2 1) w) ≤
              A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (w + L / 2))) := fun w hw => by
          simpa [pt3] using hf_le _ (hpt3_mem hu0_mem hu1_mem hw)
        have hmem_cl : z ∈ closure (Set.Ioo (-L / 2) (L / 2)) := by
          rw [closure_Ioo (by linarith)]; exact ⟨hz.1.le, hz.2⟩
        exact isClosed_le hcont_l hcont_r |>.closure_subset_iff.mpr hle_ioo hmem_cl
      refine hmono.trans ?_
      let F : ℝ → ℝ := fun z =>
        -(A_bd * s ^ 2 / c) * Real.exp (-c * ((s ^ 2)⁻¹ * (z + L / 2)))
      have hderiv : ∀ z ∈ Set.uIcc (-L / 2) (L / 2),
          HasDerivAt F (A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (z + L / 2)))) z := fun z _ => by
        have hlin : HasDerivAt (fun w : ℝ => -c * ((s ^ 2)⁻¹ * (w + L / 2)))
            (-c * (s ^ 2)⁻¹) z := by
          have h1 : HasDerivAt (fun w : ℝ => w + L / 2) 1 z := (hasDerivAt_id z).add_const _
          simpa using (h1.const_mul (s ^ 2)⁻¹).const_mul (-c)
        have hexp := (hlin.exp).const_mul (-(A_bd * s ^ 2 / c))
        refine hexp.congr_deriv ?_
        have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
        field_simp [hc.ne', hs2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun z =>
          A_bd * Real.exp (-c * ((s ^ 2)⁻¹ * (z + L / 2)))).intervalIntegrable _ _)]
      dsimp only [F]
      have hzero : -L / 2 + L / 2 = 0 := by ring
      rw [hzero, mul_zero, mul_zero, Real.exp_zero, mul_one]
      have hexp_nn : 0 ≤ (A_bd * s ^ 2 / c) * Real.exp (-c * ((s ^ 2)⁻¹ * (L / 2 + L / 2))) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      linarith
    · rw [ite_eq_right hu]
      have hz0 : ∀ z : ℝ, f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) = 0 := fun z => by
        refine hf_supp _ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        have hbig : s / 2 ≤ ‖proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀‖ := by
          have hnot := not_and_or.mp hu
          rcases hnot with h0 | h1
          · have hgt : s / 2 < |u₀ - x₀ 0| := lt_of_not_ge h0
            have hle0 := PiLp.norm_apply_le (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀) 0
            have heq0 : (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀) 0 = u₀ - x₀ 0 := by
              simp [proj2, pt3, e2, EuclideanSpace.single]
            rw [heq0, Real.norm_eq_abs] at hle0; linarith
          · have hgt : s / 2 < |u₁ - x₀ 1| := lt_of_not_ge h1
            have hle1 := PiLp.norm_apply_le (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀) 1
            have heq1 : (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀) 1 = u₁ - x₀ 1 := by
              simp [proj2, pt3, e2, EuclideanSpace.single]
            rw [heq1, Real.norm_eq_abs] at hle1; linarith
        rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
      simp [hz0]
  -- Integrate the indicator bound over u₁ then u₀ using Set.indicator on Icc
  have hind_bound : ∀ {a b c₀ r M : ℝ} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
      (hlo : a < c₀ - r) (hhi : c₀ + r < b)
      {g : ℝ → ℝ} (hg : Continuous g)
      (hle : ∀ u : ℝ, g u ≤ if |u - c₀| ≤ r then M else 0),
      ∫ u in a..b, g u ≤ (2 * r) * M := by
    intro a b c₀ r M hab hr hM hlo hhi g hg hle
    rw [intervalIntegral.integral_of_le hab]
    let S : Set ℝ := Set.Icc (c₀ - r) (c₀ + r)
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hS_sub : S ⊆ Set.Ioc a b := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hint_ind : IntegrableOn (S.indicator fun _ : ℝ => M) (Set.Ioc a b) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS_meas
    have hmono : ∫ u in Set.Ioc a b, g u ≤
        ∫ u in Set.Ioc a b, S.indicator (fun _ : ℝ => M) u := by
      refine setIntegral_mono_on hg.integrableOn_Ioc hint_ind measurableSet_Ioc fun u _ => ?_
      have hmem : u ∈ S ↔ |u - c₀| ≤ r := by
        simp only [S, Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]; simpa [hmem.mp hu] using hle u
      · rw [Set.indicator_of_notMem hu]; simpa [mt hmem.mpr hu] using hle u
    refine hmono.trans_eq ?_
    rw [setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hS_sub, setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hcont_u1 : ∀ u₀ : ℝ, Continuous (fun u₁ : ℝ =>
      ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)) := fun u₀ => by
    have hcp : Continuous (fun p : ℝ × ℝ => f (pt3 (u₀ • e2 0 + p.1 • e2 1) p.2)) :=
      hf.comp (by unfold pt3; fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcp _ _
  have hcont_u0 : Continuous (fun u₀ : ℝ =>
      ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2),
        f (pt3 (u₀ • e2 0 + u₁ • e2 1) z)) := by
    have hf3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        f (pt3 (q.1.1 • e2 0 + q.1.2 • e2 1) q.2)) := hf.comp (by unfold pt3; fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf3 _ _) _ _
  have hstep1 : ∀ u₀ : ℝ,
      ∫ u₁ in (-L / 2)..(L / 2), ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) ≤
        if |u₀ - x₀ 0| ≤ s / 2 then A_bd * s ^ 3 / c else 0 := by
    intro u₀
    by_cases hu0 : |u₀ - x₀ 0| ≤ s / 2
    · rw [ite_eq_left hu0]
      have hlo : -L / 2 < x₀ 1 - s / 2 := by linarith [neg_abs_le (x₀ 1)]
      have hhi : x₀ 1 + s / 2 < L / 2 := by linarith [le_abs_self (x₀ 1)]
      have hb := hind_bound hleL (by positivity : 0 < s / 2) (by positivity : 0 ≤ A_bd * s ^ 2 / c)
        hlo hhi (hcont_u1 u₀) fun u₁ => by simpa [hu0] using hz_bound u₀ u₁
      refine hb.trans_eq ?_; ring
    · rw [ite_eq_right hu0]
      have hzero : ∀ u₁ : ℝ,
          ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) = 0 := fun u₁ => by
        have hnn : 0 ≤ ∫ z in (-L / 2)..(L / 2), f (pt3 (u₀ • e2 0 + u₁ • e2 1) z) :=
          intervalIntegral.integral_nonneg hleL fun _ _ => hf_nn _
        have hle0 := hz_bound u₀ u₁
        simp [hu0] at hle0
        linarith
      simp [hzero]
  have hlo0 : -L / 2 < x₀ 0 - s / 2 := by linarith [neg_abs_le (x₀ 0)]
  have hhi0 : x₀ 0 + s / 2 < L / 2 := by linarith [le_abs_self (x₀ 0)]
  have hb0 := hind_bound hleL (by positivity : 0 < s / 2) (by positivity : 0 ≤ A_bd * s ^ 3 / c)
    hlo0 hhi0 hcont_u0 hstep1
  refine hb0.trans_eq ?_; ring

/-- The `r`-th parabolic WKB perturbation operator `L_r` (`r ≥ 1`) acting on a `WkbPoly`,
representing the `O(s^r)` part of `s⁴ e^{-Φ_s} div(A ∇(e^{Φ_s} p))` in boundary normal gauge
around `p₀`. -/
def wkbOpTerm (A : AnisoMatR 3) (p₀ : R3) (ξ : R2) (ρ₀ : ℝ) (r : ℕ) (p : WkbPoly) : WkbPoly :=
  let A22 : R3 → ℝ := fun x => A x 2 2
  let dA22 : R3 → ℝ := iterDirDerivR 2 1 A22
  let Aαβ : Fin 2 → Fin 2 → R3 → ℝ := fun α β x => A x α.castSucc β.castSucc
  let dAαβ : Fin 2 → Fin 2 → R3 → ℝ := fun α β => iterDirDerivR α.castSucc 1 (Aαβ α β)
  -- Term 1 (r ≥ 1): (A₂₂(x) - A₂₂(p₀)) (p_tt - 2 ρ₀ p_t + ρ₀² p)
  let t1 : WkbPoly :=
    ((p.derivT.derivT.sub (p.derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).add
      (p.smul ((ρ₀ ^ 2 : ℝ) : ℂ))).mulParabTaylor A22 p₀ r
  -- Term 2 (r ≥ 1): - ∑_{α,β} (A_{αβ}(x) - A_{αβ}(p₀)) ξ_α ξ_β p
  let t2 : WkbPoly :=
    (WkbPoly.sumFinset Finset.univ fun α : Fin 2 =>
      WkbPoly.sumFinset Finset.univ fun β : Fin 2 =>
        (p.smul ((ξ α * ξ β : ℝ) : ℂ)).mulParabTaylor (Aαβ α β) p₀ r).neg
  -- Term 3 (r ≥ 1): i ∑_{α,β} A_{αβ}(x) (ξ_α ∂_{y_β} p + ξ_β ∂_{y_α} p) at order r - 1
  let t3 : WkbPoly :=
    (WkbPoly.sumFinset Finset.univ fun α : Fin 2 =>
      WkbPoly.sumFinset Finset.univ fun β : Fin 2 =>
        (((p.derivY β).smul ((ξ α : ℝ) : ℂ)).add
          ((p.derivY α).smul ((ξ β : ℝ) : ℂ))).mulParabTaylor (Aαβ α β) p₀ (r - 1)).smul
      Complex.I
  -- Term 4 (r ≥ 2): (∂₂ A₂₂)(p_t - ρ₀ p) + ∑ A_{αβ} ∂_{y_α}∂_{y_β} p + i ∑ (∂_α A_{αβ}) ξ_β p
  let t4 : WkbPoly :=
    if 2 ≤ r then
      let s4a := (p.derivT.sub (p.smul ((ρ₀ : ℝ) : ℂ))).mulParabTaylor dA22 p₀ (r - 2)
      let s4b := WkbPoly.sumFinset Finset.univ fun α : Fin 2 =>
        WkbPoly.sumFinset Finset.univ fun β : Fin 2 =>
          ((p.derivY β).derivY α).mulParabTaylor (Aαβ α β) p₀ (r - 2)
      let s4c := (WkbPoly.sumFinset Finset.univ fun α : Fin 2 =>
        WkbPoly.sumFinset Finset.univ fun β : Fin 2 =>
          (p.smul ((ξ β : ℝ) : ℂ)).mulParabTaylor (dAαβ α β) p₀ (r - 2)).smul Complex.I
      (s4a.add s4b).add s4c
    else WkbPoly.zero
  -- Term 5 (r ≥ 3): ∑_{α,β} (∂_α A_{αβ}) ∂_{y_β} p at order r - 3
  let t5 : WkbPoly :=
    if 3 ≤ r then
      WkbPoly.sumFinset Finset.univ fun α : Fin 2 =>
        WkbPoly.sumFinset Finset.univ fun β : Fin 2 =>
          (p.derivY β).mulParabTaylor (dAαβ α β) p₀ (r - 3)
    else WkbPoly.zero
  (((t1.add t2).add t3).add t4).add t5

/-- Recursive WKB amplitude sequence `w_0, w_1, w_2, ... : WkbPoly` around `p₀`:
`w_0 = χ(y)` (constant in `t`), and for `n ≥ 1`, `w_n` solves
`A₂₂(p₀) (w_n'' - 2 ρ₀ w_n') = -∑_{j=0}^{n-1} L_{n-j} w_j` with `w_n(y, 0) = 0`. -/
def wkbSeq (A : AnisoMatR 3) (p₀ : R3) (ξ : R2) (ρ₀ : ℝ) : ℕ → WkbPoly
  | 0 => WkbPoly.constT chiFun contDiff_chiFun chiFun_supp
  | n + 1 =>
    let rhs : WkbPoly :=
      WkbPoly.sumFinset Finset.univ fun j : Fin (n + 1) =>
        wkbOpTerm A p₀ ξ ρ₀ (n + 1 - j.1) (wkbSeq A p₀ ξ ρ₀ j.1)
    WkbPoly.solveODE ρ₀ (rhs.smul (-(A p₀ 2 2 : ℂ)⁻¹))

theorem eval_wkbSeq_zero (A : AnisoMatR 3) (p₀ : R3) (ξ : R2) (ρ₀ : ℝ) (y : R2) (t : ℝ) :
    (wkbSeq A p₀ ξ ρ₀ 0).eval y t = chiFun y := by
  rw [wkbSeq]; exact WkbPoly.eval_constT chiFun contDiff_chiFun chiFun_supp y t

theorem eval_wkbSeq_succ_at_zero (A : AnisoMatR 3) (p₀ : R3) (ξ : R2) (ρ₀ : ℝ)
    (n : ℕ) (y : R2) :
    (wkbSeq A p₀ ξ ρ₀ (n + 1)).eval y 0 = 0 := by
  rw [wkbSeq]; exact WkbPoly.eval_solveODE_zero _ _ y

theorem wkbSeq_zero_ode (A : AnisoMatR 3) (p₀ : R3) (ξ : R2) (ρ₀ : ℝ) (y : R2) (t : ℝ) :
    ((wkbSeq A p₀ ξ ρ₀ 0).derivT.derivT.sub
      ((wkbSeq A p₀ ξ ρ₀ 0).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t = 0 := by
  have hd : ∀ z τ, (wkbSeq A p₀ ξ ρ₀ 0).derivT.eval z τ = 0 := fun z τ => by
    rw [wkbSeq]; simp [WkbPoly.constT, WkbPoly.derivT, WkbPoly.eval]
  have hdd : (wkbSeq A p₀ ξ ρ₀ 0).derivT.derivT.eval y t = 0 := by
    rw [wkbSeq]; simp [WkbPoly.constT, WkbPoly.derivT, WkbPoly.eval]
  rw [WkbPoly.eval_sub, WkbPoly.eval_smul, hdd, hd, mul_zero, sub_zero]

theorem wkbSeq_succ_ode {A : AnisoMatR 3} {p₀ : R3} {ξ : R2} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hA22 : A p₀ 2 2 ≠ 0) (n : ℕ) (y : R2) (t : ℝ) :
    ((A p₀ 2 2 : ℝ) : ℂ) *
        ((wkbSeq A p₀ ξ ρ₀ (n + 1)).derivT.derivT.sub
          ((wkbSeq A p₀ ξ ρ₀ (n + 1)).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
      ∑ j ∈ Finset.range (n + 1),
        (wkbOpTerm A p₀ ξ ρ₀ (n + 1 - j) (wkbSeq A p₀ ξ ρ₀ j)).eval y t = 0 := by
  have hode := WkbPoly.eval_solveODE_ode hρ₀
    ((WkbPoly.sumFinset Finset.univ fun j : Fin (n + 1) =>
      wkbOpTerm A p₀ ξ ρ₀ (n + 1 - j.1) (wkbSeq A p₀ ξ ρ₀ j.1)).smul (-(A p₀ 2 2 : ℂ)⁻¹)) y t
  have hseq : wkbSeq A p₀ ξ ρ₀ (n + 1) = WkbPoly.solveODE ρ₀
      ((WkbPoly.sumFinset Finset.univ fun j : Fin (n + 1) =>
        wkbOpTerm A p₀ ξ ρ₀ (n + 1 - j.1) (wkbSeq A p₀ ξ ρ₀ j.1)).smul (-(A p₀ 2 2 : ℂ)⁻¹)) := by
    rw [wkbSeq]
  rw [hseq, hode, WkbPoly.eval_smul, WkbPoly.eval_sumFinset,
    Fin.sum_univ_eq_sum_range fun j =>
      (wkbOpTerm A p₀ ξ ρ₀ (n + 1 - j) (wkbSeq A p₀ ξ ρ₀ j)).eval y t]
  have hne : ((A p₀ 2 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA22
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; ring

/-- Parabolic WKB complex phase `Φ_s(x) = s⁻² (i ξ·(x' - x₀) - ρ₀ (x₂ + L/2))`. -/
def wkbPhase (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (x : R3) : ℂ :=
  Complex.I * (((s ^ 2)⁻¹ * (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) : ℝ) : ℂ) -
    (((s ^ 2)⁻¹ * ρ₀ * (x 2 + L / 2) : ℝ) : ℂ)

/-- Single WKB mode `e^{Φ_s(x)} p(s⁻¹ (x' - x₀), s⁻² (x₂ + L/2))`. -/
def wkbMode (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (p : WkbPoly) (x : R3) : ℂ :=
  Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) *
    p.eval (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2))

/-- Full `K`-th order boundary-localized WKB quasimode on `Q_L`. -/
def wkbQuasimode (A : AnisoMatR 3) (L : ℝ) (x₀ ξ : R2) (ρ₀ r₀ : ℝ) (hr₀ : 0 < r₀)
    (K : ℕ) (s : ℝ) (x : R3) : ℂ :=
  ((etaBump r₀ hr₀ (x 2 + L / 2) : ℝ) : ℂ) *
    ∑ n ∈ Finset.range (K + 1),
      ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A (pt3 x₀ (-L / 2)) ξ ρ₀ n) x

/-- Common `A`-independent boundary trace of `wkbQuasimode` on `∂Q_L`:
equals `χ(s⁻¹ (x' - x₀)) exp(i s⁻² ξ·(x' - x₀))` on the bottom face `x₂ = -L/2` and `0` on
all other faces (for small `s`). -/
def wkbBdryTrace (L : ℝ) (x₀ ξ : R2) (r₀ : ℝ) (hr₀ : 0 < r₀) (s : ℝ) (x : R3) : ℂ :=
  ((etaBump r₀ hr₀ (x 2 + L / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I *
      (((s ^ 2)⁻¹ * (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) : ℝ) : ℂ)) *
    chiFun (s⁻¹ • (proj2 x - x₀))

theorem contDiff_wkbPhase (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (wkbPhase L x₀ ξ ρ₀ s) := by
  unfold wkbPhase
  have hc : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  have hre1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : R3 => (s ^ 2)⁻¹ * (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1))) :=
    contDiff_const.mul ((contDiff_const.mul ((hc 0).sub contDiff_const)).add
      (contDiff_const.mul ((hc 1).sub contDiff_const)))
  have hre2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (s ^ 2)⁻¹ * ρ₀ * (x 2 + L / 2)) :=
    contDiff_const.mul ((hc 2).add contDiff_const)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hre1)).sub
    (Complex.ofRealCLM.contDiff.comp hre2)

theorem contDiff_proj2 : ContDiff ℝ (⊤ : ℕ∞) proj2 := by
  unfold proj2
  have hc : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  exact ((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const)

theorem contDiff_wkbMode (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (p : WkbPoly) :
    ContDiff ℝ (⊤ : ℕ∞) (wkbMode L x₀ ξ ρ₀ s p) := by
  unfold wkbMode
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => s⁻¹ • (proj2 x - x₀)) :=
    (contDiff_proj2.sub contDiff_const).const_smul s⁻¹
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (s ^ 2)⁻¹ * (x 2 + L / 2)) :=
    contDiff_const.mul ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add contDiff_const)
  exact ((contDiff_wkbPhase L x₀ ξ ρ₀ s).cexp).mul (p.contDiff_eval.comp (hy.prodMk ht))

theorem contDiff_wkbQuasimode (A : AnisoMatR 3) (L : ℝ) (x₀ ξ : R2) (ρ₀ r₀ : ℝ) (hr₀ : 0 < r₀)
    (K : ℕ) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) := by
  unfold wkbQuasimode
  have heta : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ((etaBump r₀ hr₀ (x 2 + L / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((etaBump r₀ hr₀).contDiff.comp
      ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add contDiff_const))
  exact heta.mul (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_wkbMode ..))

theorem contDiff_wkbBdryTrace (L : ℝ) (x₀ ξ : R2) (r₀ : ℝ) (hr₀ : 0 < r₀) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (wkbBdryTrace L x₀ ξ r₀ hr₀ s) := by
  unfold wkbBdryTrace
  have hc : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  have heta : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ((etaBump r₀ hr₀ (x 2 + L / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((etaBump r₀ hr₀).contDiff.comp ((hc 2).add contDiff_const))
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => Complex.exp (Complex.I *
      (((s ^ 2)⁻¹ * (ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_const.mul ((hc 0).sub contDiff_const)).add
        (contDiff_const.mul ((hc 1).sub contDiff_const)))))).cexp
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => chiFun (s⁻¹ • (proj2 x - x₀))) :=
    contDiff_chiFun.comp ((contDiff_proj2.sub contDiff_const).const_smul s⁻¹)
  exact (heta.mul hexp).mul hchi

/-- **`A`-Independent Boundary Trace:** for `0 < r₀ < L` and
`0 < s < 2 min(L/2 - |x₀ 0|, L/2 - |x₀ 1|)`, `wkbQuasimode` coincides with the `A`-independent
smooth trace `wkbBdryTrace` on EVERY face of `∂Q_L` (vanishing on the top and 4 side faces). -/
theorem wkbQuasimode_eq_bdryTrace_on_bdry (A : AnisoMatR 3) {L : ℝ} (hL : 0 < L)
    {x₀ ξ : R2} (ρ₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀L : r₀ < L) (K : ℕ) {s : ℝ} (hs : 0 < s)
    (hs0 : s / 2 < L / 2 - |x₀ 0|) (hs1 : s / 2 < L / 2 - |x₀ 1|) :
    ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s (boxPoint b3 j (L / 2) y) =
        wkbBdryTrace L x₀ ξ r₀ hr₀ s (boxPoint b3 j (L / 2) y) ∧
      wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s (boxPoint b3 j (-L / 2) y) =
        wkbBdryTrace L x₀ ξ r₀ hr₀ s (boxPoint b3 j (-L / 2) y) := by
  intro j y _
  have hzero_side : ∀ x : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
      wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s x = wkbBdryTrace L x₀ ξ r₀ hr₀ s x := fun x hx => by
    have hq0 : wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s x = 0 := by
      unfold wkbQuasimode wkbMode
      have hsum0 : ∑ n ∈ Finset.range (K + 1),
          ((s ^ n : ℝ) : ℂ) * (Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) *
            (wkbSeq A (pt3 x₀ (-L / 2)) ξ ρ₀ n).eval (s⁻¹ • (proj2 x - x₀))
              ((s ^ 2)⁻¹ * (x 2 + L / 2))) = 0 :=
        Finset.sum_eq_zero fun n _ => by
          rw [(wkbSeq A (pt3 x₀ (-L / 2)) ξ ρ₀ n).eval_zero_of_norm_ge hx, mul_zero, mul_zero]
      rw [hsum0, mul_zero]
    have hb0 : wkbBdryTrace L x₀ ξ r₀ hr₀ s x = 0 := by
      unfold wkbBdryTrace; rw [chiFun_supp _ hx, mul_zero]
    rw [hq0, hb0]
  have hcoord_same : ∀ (i : Fin 3) (v : ℝ), boxPoint b3 i v y i = v := fun i v => by
    have h := boxPoint_inner_same b3 i v y
    simpa [b3, EuclideanSpace.inner_single_left] using h
  have hnorm_of_coord0 : ∀ x : R3, (x 0 = L / 2 ∨ x 0 = -L / 2) →
      (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs]
    have hle := PiLp.norm_apply_le (proj2 x - x₀) 0
    simp only [PiLp.sub_apply, proj2_apply_0, Real.norm_eq_abs] at hle
    have hab : s / 2 < |x 0 - x₀ 0| := by
      have hlo := neg_abs_le (x₀ 0); have hhi := le_abs_self (x₀ 0)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    linarith
  have hnorm_of_coord1 : ∀ x : R3, (x 1 = L / 2 ∨ x 1 = -L / 2) →
      (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs]
    have hle := PiLp.norm_apply_le (proj2 x - x₀) 1
    simp only [PiLp.sub_apply, proj2_apply_1, Real.norm_eq_abs] at hle
    have hab : s / 2 < |x 1 - x₀ 1| := by
      have hlo := neg_abs_le (x₀ 1); have hhi := le_abs_self (x₀ 1)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    linarith
  match j with
  | 0 => exact ⟨hzero_side _ (hnorm_of_coord0 _ (Or.inl (hcoord_same 0 _))),
                hzero_side _ (hnorm_of_coord0 _ (Or.inr (hcoord_same 0 _)))⟩
  | 1 => exact ⟨hzero_side _ (hnorm_of_coord1 _ (Or.inl (hcoord_same 1 _))),
                hzero_side _ (hnorm_of_coord1 _ (Or.inr (hcoord_same 1 _)))⟩
  | 2 =>
    constructor
    · have heta0 : etaBump r₀ hr₀ (boxPoint b3 2 (L / 2) y 2 + L / 2) = 0 := by
        rw [hcoord_same 2 (L / 2)]
        refine (etaBump r₀ hr₀).zero_of_le_dist ?_
        simp only [etaBump, dist_zero_right, Real.norm_eq_abs]
        rw [show L / 2 + L / 2 = L by ring, abs_of_pos hL]
        exact hr₀L.le
      simp [wkbQuasimode, wkbBdryTrace, heta0]
    · have hx2 : boxPoint b3 2 (-L / 2) y 2 + L / 2 = 0 := by
        rw [hcoord_same 2 (-L / 2)]; ring
      unfold wkbQuasimode wkbBdryTrace wkbMode wkbPhase
      rw [hx2, mul_zero, mul_zero, Complex.ofReal_zero, sub_zero]
      rw [Finset.sum_range_succ']
      have hsucc0 : ∑ k ∈ Finset.range K,
          ((s ^ (k + 1) : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
              (((s ^ 2)⁻¹ * (ξ 0 * (boxPoint b3 2 (-L / 2) y 0 - x₀ 0) +
                ξ 1 * (boxPoint b3 2 (-L / 2) y 1 - x₀ 1)) : ℝ) : ℂ)) *
            (wkbSeq A (pt3 x₀ (-L / 2)) ξ ρ₀ (k + 1)).eval
              (s⁻¹ • (proj2 (boxPoint b3 2 (-L / 2) y) - x₀)) 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [eval_wkbSeq_succ_at_zero, mul_zero, mul_zero]
      rw [hsucc0, zero_add, pow_zero, Complex.ofReal_one, one_mul, eval_wkbSeq_zero]
      ring

/-- Exact tangential directional derivative `∂_{x_α}` (`α : Fin 2`) of a single `wkbMode`. -/
theorem dirDeriv_wkbMode_tan (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ)
    (p : WkbPoly) (α : Fin 2) (x : R3) :
    dirDeriv b3 α.castSucc (wkbMode L x₀ ξ ρ₀ s p) x =
      (Complex.I * (((s ^ 2)⁻¹ * ξ α : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p x +
        ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY α) x := by
  let φ : ℝ → R3 := fun τ => x + τ • b3 α.castSucc
  have hφ0 : φ 0 = x := by simp [φ]
  have hφ_deriv : HasDerivAt φ (b3 α.castSucc) (0 : ℝ) := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 α.castSucc)).const_add x
  have hdir : dirDeriv b3 α.castSucc (wkbMode L x₀ ξ ρ₀ s p) x =
      deriv (fun τ : ℝ => wkbMode L x₀ ξ ρ₀ s p (φ τ)) (0 : ℝ) := by
    unfold dirDeriv
    have h1 := ((contDiff_wkbMode L x₀ ξ ρ₀ s p).differentiable (by norm_num) (φ 0)).hasFDerivAt
    have hcomp := h1.comp_hasDerivAt (0 : ℝ) hφ_deriv
    rw [hφ0] at hcomp
    exact hcomp.deriv.symm
  rw [hdir]
  let cα : ℂ := Complex.I * (((s ^ 2)⁻¹ * ξ α : ℝ) : ℂ)
  have hphase_eq : ∀ τ : ℝ, wkbPhase L x₀ ξ ρ₀ s (φ τ) =
      wkbPhase L x₀ ξ ρ₀ s x + cα * (τ : ℂ) := fun τ => by
    unfold wkbPhase φ cα
    fin_cases α <;> simp [b3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hphase_d : HasDerivAt (fun τ : ℝ => Complex.exp (wkbPhase L x₀ ξ ρ₀ s (φ τ)))
      (cα * Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)) (0 : ℝ) := by
    have hlin : HasDerivAt (fun τ : ℝ => wkbPhase L x₀ ξ ρ₀ s (φ τ)) cα (0 : ℝ) := by
      simp_rw [hphase_eq]
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) (1 : ℂ) (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
      exact ((h1.const_mul cα).const_add (wkbPhase L x₀ ξ ρ₀ s x)).congr_deriv (mul_one cα)
    have hexp := hlin.cexp
    rw [hφ0] at hexp
    exact hexp.congr_deriv (mul_comm _ _)
  have hy_eq : ∀ τ : ℝ, s⁻¹ • (proj2 (φ τ) - x₀) =
      s⁻¹ • (proj2 x - x₀) + (s⁻¹ * τ) • e2 α := fun τ => by
    ext j; fin_cases α <;> fin_cases j <;>
      simp [φ, proj2, b3, e2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have ht_eq : ∀ τ : ℝ, (s ^ 2)⁻¹ * (φ τ 2 + L / 2) = (s ^ 2)⁻¹ * (x 2 + L / 2) := fun τ => by
    fin_cases α <;> simp [φ, b3]
  have hp_d : HasDerivAt (fun τ : ℝ =>
        p.eval (s⁻¹ • (proj2 (φ τ) - x₀)) ((s ^ 2)⁻¹ * (φ τ 2 + L / 2)))
      (((s⁻¹ : ℝ) : ℂ) *
        (p.derivY α).eval (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2))) (0 : ℝ) := by
    simp_rw [hy_eq, ht_eq]
    let ψ : ℝ → R2 := fun τ => s⁻¹ • (proj2 x - x₀) + (s⁻¹ * τ) • e2 α
    have hψ0 : ψ 0 = s⁻¹ • (proj2 x - x₀) := by simp [ψ]
    have hline : HasDerivAt ψ (s⁻¹ • e2 α) (0 : ℝ) := by
      have h1 : HasDerivAt (fun τ : ℝ => s⁻¹ * τ) s⁻¹ (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul s⁻¹
      simpa [ψ] using (h1.smul_const (e2 α)).const_add (s⁻¹ • (proj2 x - x₀))
    have hp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 => p.eval z ((s ^ 2)⁻¹ * (x 2 + L / 2))) :=
      p.contDiff_eval.comp (contDiff_id.prodMk contDiff_const)
    have hfd := (hp_sm.differentiable (by norm_num) (ψ 0)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    rw [hψ0] at hcomp
    refine hcomp.congr_deriv ?_
    rw [map_smul, p.hasFDerivAt_eval_y, Complex.real_smul]
  have hmul := hphase_d.fun_mul hp_d
  have hfn : (fun τ : ℝ => wkbMode L x₀ ξ ρ₀ s p (φ τ)) =
      fun τ => Complex.exp (wkbPhase L x₀ ξ ρ₀ s (φ τ)) *
        p.eval (s⁻¹ • (proj2 (φ τ) - x₀)) ((s ^ 2)⁻¹ * (φ τ 2 + L / 2)) := rfl
  rw [hfn, hmul.deriv, hφ0]
  unfold wkbMode cα; ring

/-- Exact normal directional derivative `∂_{x₂}` of a single `wkbMode`. -/
theorem dirDeriv_wkbMode_norm (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (p : WkbPoly) (x : R3) :
    dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p) x =
      (((s ^ 2)⁻¹ : ℝ) : ℂ) *
        (wkbMode L x₀ ξ ρ₀ s p.derivT x - ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x) := by
  let φ : ℝ → R3 := fun τ => x + τ • b3 2
  have hφ0 : φ 0 = x := by simp [φ]
  have hφ_deriv : HasDerivAt φ (b3 2) (0 : ℝ) := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add x
  have hdir : dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p) x =
      deriv (fun τ : ℝ => wkbMode L x₀ ξ ρ₀ s p (φ τ)) (0 : ℝ) := by
    unfold dirDeriv
    have h1 := ((contDiff_wkbMode L x₀ ξ ρ₀ s p).differentiable (by norm_num) (φ 0)).hasFDerivAt
    have hcomp := h1.comp_hasDerivAt (0 : ℝ) hφ_deriv
    rw [hφ0] at hcomp
    exact hcomp.deriv.symm
  rw [hdir]
  let c2 : ℂ := (((s ^ 2)⁻¹ * ρ₀ : ℝ) : ℂ)
  have hphase_eq : ∀ τ : ℝ, wkbPhase L x₀ ξ ρ₀ s (φ τ) =
      wkbPhase L x₀ ξ ρ₀ s x - c2 * (τ : ℂ) := fun τ => by
    unfold wkbPhase φ c2
    simp [b3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hphase_d : HasDerivAt (fun τ : ℝ => Complex.exp (wkbPhase L x₀ ξ ρ₀ s (φ τ)))
      ((-c2) * Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)) (0 : ℝ) := by
    have hlin : HasDerivAt (fun τ : ℝ => wkbPhase L x₀ ξ ρ₀ s (φ τ)) (-c2) (0 : ℝ) := by
      simp_rw [hphase_eq]
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) (1 : ℂ) (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
      exact ((hasDerivAt_const (0 : ℝ) (wkbPhase L x₀ ξ ρ₀ s x)).fun_sub
        (h1.const_mul c2)).congr_deriv (by ring)
    have hexp := hlin.cexp
    rw [hφ0] at hexp
    exact hexp.congr_deriv (mul_comm _ _)
  have hy_eq : ∀ τ : ℝ, s⁻¹ • (proj2 (φ τ) - x₀) = s⁻¹ • (proj2 x - x₀) := fun τ => by
    ext j; fin_cases j <;> simp [φ, proj2, b3, e2]
  have ht_eq : ∀ τ : ℝ, (s ^ 2)⁻¹ * (φ τ 2 + L / 2) =
      (s ^ 2)⁻¹ * (x 2 + L / 2) + (s ^ 2)⁻¹ * τ := fun τ => by
    simp [φ, b3]; ring
  have hp_d : HasDerivAt (fun τ : ℝ =>
        p.eval (s⁻¹ • (proj2 (φ τ) - x₀)) ((s ^ 2)⁻¹ * (φ τ 2 + L / 2)))
      ((((s ^ 2)⁻¹ : ℝ) : ℂ) *
        p.derivT.eval (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2))) (0 : ℝ) := by
    simp_rw [hy_eq, ht_eq]
    let ψ : ℝ → ℝ := fun τ => (s ^ 2)⁻¹ * (x 2 + L / 2) + (s ^ 2)⁻¹ * τ
    have hψ0 : ψ 0 = (s ^ 2)⁻¹ * (x 2 + L / 2) := by simp [ψ]
    have hlin : HasDerivAt ψ (s ^ 2)⁻¹ (0 : ℝ) := by
      simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).const_mul (s ^ 2)⁻¹).const_add
        ((s ^ 2)⁻¹ * (x 2 + L / 2))
    have hcomp := (p.hasDerivAt_eval_t (s⁻¹ • (proj2 x - x₀)) (ψ 0)).scomp (0 : ℝ) hlin
    rw [hψ0] at hcomp
    refine hcomp.congr_deriv ?_
    rw [Complex.real_smul]
  have hmul := hphase_d.fun_mul hp_d
  have hfn : (fun τ : ℝ => wkbMode L x₀ ξ ρ₀ s p (φ τ)) =
      fun τ => Complex.exp (wkbPhase L x₀ ξ ρ₀ s (φ τ)) *
        p.eval (s⁻¹ • (proj2 (φ τ) - x₀)) ((s ^ 2)⁻¹ * (φ τ 2 + L / 2)) := rfl
  rw [hfn, hmul.deriv, hφ0]
  unfold wkbMode c2; push_cast; ring

/-! ### Section 3b: WKB PDE residual `O(s^{2(K-1)})` in `L²(Q_L)` and uniform `O(1)` `H¹` bound -/

private theorem dirDeriv_const_mul (i : Fin 3) (c : ℂ) {f : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) :
    dirDeriv b3 i (fun y => c * f y) x = c * dirDeriv b3 i f x := by
  unfold dirDeriv
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  have hap := congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 i)) h
  simpa only [smul_apply, smul_eq_mul] using hap

private theorem dirDeriv_sum_finset {ι : Type*} (s : Finset ι) (i : Fin 3)
    (f : ι → R3 → ℂ) {x : R3} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    dirDeriv b3 i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, dirDeriv b3 i (f k) x := by
  unfold dirDeriv
  have h := (HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt).fderiv
  have hap := congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 i)) h
  simpa only [sum_apply] using hap

private theorem dirDeriv_ofReal_eq (i : Fin 3) {F : R3 → ℝ} {x : R3}
    (hF : DifferentiableAt ℝ F x) :
    dirDeriv b3 i (fun y => ((F y : ℝ) : ℂ)) x = ((iterDirDerivR i 1 F x : ℝ) : ℂ) := by
  unfold dirDeriv iterDirDerivR
  have hfd := Complex.ofRealCLM.hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ F) x (b3 i) = _
  rw [hfd.fderiv]; rfl

private theorem dirDeriv_eq_of_eventuallyEq (i : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hfg : f =ᶠ[𝓝 x] g) : dirDeriv b3 i f x = dirDeriv b3 i g x := by
  unfold dirDeriv; rw [hfg.fderiv_eq]

private theorem divAnisoOpND_eq_of_eventuallyEq (A : AnisoMat 3) {u v : R3 → ℂ} {x : R3}
    (huv : u =ᶠ[𝓝 x] v) :
    divAnisoOpND b3 A u x = divAnisoOpND b3 A v x := by
  unfold divAnisoOpND
  refine Finset.sum_congr rfl fun i _ => ?_
  refine dirDeriv_eq_of_eventuallyEq i ?_
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp huv
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine dirDeriv_eq_of_eventuallyEq j ?_
  filter_upwards [hU_open.mem_nhds hy] with z hz
  exact hU_sub z hz

private theorem divAnisoOpND_zero (A : AnisoMat 3) (x : R3) :
    divAnisoOpND b3 A (fun _ => 0) x = 0 := by
  unfold divAnisoOpND dirDeriv
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (fun y : R3 => ∑ j : Fin 3, A y i j * fderiv ℝ (fun _ : R3 => (0 : ℂ)) y (b3 j)) =
      fun _ => 0 := funext fun y => by simp
  rw [h1]; simp

private theorem divAnisoOpND_finset_sum_const_mul {ι : Type*} (s : Finset ι)
    {A : AnisoMat 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A x i j))
    (c : ι → ℂ) (f : ι → R3 → ℂ) (hf : ∀ k ∈ s, ContDiff ℝ 2 (f k)) (x : R3) :
    divAnisoOpND b3 A (fun y => ∑ k ∈ s, c k * f k y) x =
      ∑ k ∈ s, c k * divAnisoOpND b3 A (f k) x := by
  unfold divAnisoOpND
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : (fun y : R3 => ∑ j : Fin 3,
        A y i j * dirDeriv b3 j (fun z => ∑ k ∈ s, c k * f k z) y) =
      fun y => ∑ k ∈ s, c k * (∑ j : Fin 3, A y i j * dirDeriv b3 j (f k) y) := by
    funext y
    have hdj : ∀ j : Fin 3, dirDeriv b3 j (fun z => ∑ k ∈ s, c k * f k z) y =
        ∑ k ∈ s, c k * dirDeriv b3 j (f k) y := fun j => by
      rw [dirDeriv_sum_finset s j (fun k z => c k * f k z)
        fun k hk => ((hf k hk).differentiable (by norm_num) y).const_mul (c k)]
      exact Finset.sum_congr rfl fun k hk =>
        dirDeriv_const_mul j (c k) ((hf k hk).differentiable (by norm_num) y)
    simp_rw [hdj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hinner]
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ
      (fun y => c k * ∑ j : Fin 3, A y i j * dirDeriv b3 j (f k) y) x := fun k hk =>
    (ContDiff.sum fun j _ => (hA i j).mul (contDiff_dirDeriv b3 j (hf k hk))).differentiable
      one_ne_zero x |>.const_mul (c k)
  rw [dirDeriv_sum_finset s i _ hdiff]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact dirDeriv_const_mul i (c k)
    ((ContDiff.sum fun j _ => (hA i j).mul (contDiff_dirDeriv b3 j (hf k hk))).differentiable
      one_ne_zero x)

/-- Exact divergence operator formula in boundary normal gauge on an open ball `B(p₀, r_g)`:
all normal-tangential mixed terms vanish identically. -/
theorem divAnisoOpND_bdryNormal_eq {A : AnisoMatR 3} {p₀ : R3} {r_g : ℝ}
    (hA_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hBNG : IsBdryNormalGauge (Metric.ball p₀ r_g) A)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) {x : R3} (hx : x ∈ Metric.ball p₀ r_g) :
    divAnisoOpND b3 (anisoRealToC A) u x =
      ((iterDirDerivR 2 1 (fun y => A y 2 2) x : ℝ) : ℂ) * dirDeriv b3 2 u x +
      ((A x 2 2 : ℝ) : ℂ) * dirDeriv b3 2 (dirDeriv b3 2 u) x +
      ∑ α : Fin 2, ∑ β : Fin 2,
        (((iterDirDerivR α.castSucc 1 (fun y => A y α.castSucc β.castSucc) x : ℝ) : ℂ) *
            dirDeriv b3 β.castSucc u x +
          ((A x α.castSucc β.castSucc : ℝ) : ℂ) *
            dirDeriv b3 α.castSucc (dirDeriv b3 β.castSucc u) x) := by
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y => anisoRealToC A y i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_c2 i j)
  have hexp : divAnisoOpND b3 (anisoRealToC A) u x =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (((iterDirDerivR i 1 (fun y => A y i j) x : ℝ) : ℂ) * dirDeriv b3 j u x +
          ((A x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j u) x) := by
    unfold divAnisoOpND
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirDeriv_sum_finset Finset.univ i (fun j y => anisoRealToC A y i j * dirDeriv b3 j u y)
      fun j _ => ((hAc i j).differentiable (by norm_num) x).fun_mul
        ((contDiff_dirDeriv b3 j hu).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_mul b3 i ((hAc i j).differentiable (by norm_num) x)
      ((contDiff_dirDeriv b3 j hu).differentiable one_ne_zero x)]
    have hda := dirDeriv_ofReal_eq i ((hA_c2 i j).differentiable (by norm_num) x)
    exact congrArg₂ (· + ·) (congrArg (· * _) hda) rfl
  rw [hexp]
  have hz : ∀ {F : R3 → ℝ} (k : Fin 3), (∀ y ∈ Metric.ball p₀ r_g, F y = 0) →
      F x = 0 ∧ iterDirDerivR k 1 F x = 0 := fun {F} k hF => by
    refine ⟨hF x hx, ?_⟩
    unfold iterDirDerivR iterDirDerivR
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using hF y hy
    rw [hev.fderiv_eq]; simp
  obtain ⟨h02, hd02⟩ := hz 0 fun y hy => (hBNG y hy).1
  obtain ⟨h12, hd12⟩ := hz 1 fun y hy => (hBNG y hy).2.1
  obtain ⟨h20, hd20⟩ := hz 2 fun y hy => (hBNG y hy).2.2.1
  obtain ⟨h21, hd21⟩ := hz 2 fun y hy => (hBNG y hy).2.2.2.1
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    h02, hd02, h12, hd12, h20, hd20, h21, hd21, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  ring

/-- Second normal derivative `∂_{x₂}²` of a single `wkbMode`. -/
theorem dirDeriv_wkbMode_norm_norm (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (p : WkbPoly) (x : R3) :
    dirDeriv b3 2 (dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p)) x =
      (((s ^ 4)⁻¹ : ℝ) : ℂ) *
        (wkbMode L x₀ ξ ρ₀ s p.derivT.derivT x -
          ((2 * ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p.derivT x +
          ((ρ₀ ^ 2 : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x) := by
  have hfn : dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p) = fun y =>
      (((s ^ 2)⁻¹ : ℝ) : ℂ) *
        (wkbMode L x₀ ξ ρ₀ s p.derivT y - ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p y) :=
    funext (dirDeriv_wkbMode_norm L x₀ ξ ρ₀ s p)
  rw [hfn]
  have hd1 := (contDiff_wkbMode L x₀ ξ ρ₀ s p.derivT).differentiable (by norm_num) x
  have hd0 := (contDiff_wkbMode L x₀ ξ ρ₀ s p).differentiable (by norm_num) x
  rw [dirDeriv_const_mul 2 _ (hd1.fun_sub (hd0.const_mul _)),
    dirDeriv_sub b3 2 hd1 (hd0.const_mul _),
    dirDeriv_const_mul 2 _ hd0,
    dirDeriv_wkbMode_norm, dirDeriv_wkbMode_norm]
  have hpow4 : (((s ^ 4)⁻¹ : ℝ) : ℂ) = (((s ^ 2)⁻¹ : ℝ) : ℂ) * (((s ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv]; congr 2; ring
  rw [hpow4]; push_cast; ring

/-- Second tangential derivative `∂_{x_α} ∂_{x_β}` of a single `wkbMode`. -/
theorem dirDeriv_wkbMode_tan_tan (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (p : WkbPoly)
    (α β : Fin 2) (x : R3) :
    dirDeriv b3 α.castSucc (dirDeriv b3 β.castSucc (wkbMode L x₀ ξ ρ₀ s p)) x =
      -(((s ^ 4)⁻¹ * (ξ α * ξ β) : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x +
        Complex.I * (((s ^ 3)⁻¹ : ℝ) : ℂ) *
          (((ξ α : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) x +
            ((ξ β : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY α) x) +
        (((s ^ 2)⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((p.derivY β).derivY α) x := by
  have hfn : dirDeriv b3 β.castSucc (wkbMode L x₀ ξ ρ₀ s p) = fun y =>
      (Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p y +
        ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) y :=
    funext (dirDeriv_wkbMode_tan L x₀ ξ ρ₀ s p β)
  rw [hfn]
  have hd0 := (contDiff_wkbMode L x₀ ξ ρ₀ s p).differentiable (by norm_num) x
  have hd1 := (contDiff_wkbMode L x₀ ξ ρ₀ s (p.derivY β)).differentiable (by norm_num) x
  have hadd : dirDeriv b3 α.castSucc
      (fun y => (Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p y +
        ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) y) x =
      dirDeriv b3 α.castSucc
        (fun y => (Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p y) x +
      dirDeriv b3 α.castSucc
        (fun y => ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) y) x := by
    unfold dirDeriv
    have hfd := ((hd0.hasFDerivAt.const_mul (Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ))).fun_add
      (hd1.hasFDerivAt.const_mul ((s⁻¹ : ℝ) : ℂ))).fderiv
    have hap := congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 α.castSucc)) hfd
    have h1 := (hd0.hasFDerivAt.const_mul (Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ))).fderiv
    have h2 := (hd1.hasFDerivAt.const_mul ((s⁻¹ : ℝ) : ℂ)).fderiv
    rw [h1, h2]
    simpa only [add_apply] using hap
  rw [hadd, dirDeriv_const_mul _ _ hd0, dirDeriv_const_mul _ _ hd1,
    dirDeriv_wkbMode_tan, dirDeriv_wkbMode_tan]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  linear_combination (ξ α : ℂ) * (ξ β : ℂ) * ((s : ℂ)⁻¹) ^ 4 * wkbMode L x₀ ξ ρ₀ s p x * hI2

/-- Shifted parabolic Taylor remainder bound for `s^d * F(pt3 (x₀ + s y) (z₀ + s² t))`. -/
theorem parab_taylor_shifted_bound {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x₀ : R2) (z₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (d N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ d * F (pt3 (x₀ + s • y) (z₀ + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc d N, s ^ r * parabTaylorCoeff F (pt3 x₀ z₀) (r - d) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := by
  by_cases hdN : d ≤ N
  · obtain ⟨C, hC_nn, hC⟩ := parab_taylor_remainder_bound hF x₀ z₀ hr₀ (N - d)
    refine ⟨C, hC_nn, fun s hs hs1 y hy t ht => ?_⟩
    have hsum : ∑ r ∈ Finset.Icc d N, s ^ r * parabTaylorCoeff F (pt3 x₀ z₀) (r - d) y t =
        s ^ d * ∑ k ∈ Finset.range (N - d + 1), s ^ k * parabTaylorCoeff F (pt3 x₀ z₀) k y t := by
      have hico : Finset.Icc d N = Finset.Ico d (N + 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hico, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      have hlen : N + 1 - d = N - d + 1 := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel_left, pow_add]; ring
    rw [hsum, ← mul_sub, abs_mul, abs_pow, abs_of_pos hs]
    have hrem := hC s hs hs1 y hy t ht
    have hpow_s : s ^ d * s ^ (N - d + 1) = s ^ (N + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_t : (1 + |t|) ^ (N - d + 1) ≤ (1 + |t|) ^ (N + 1) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)
    calc s ^ d * |F (pt3 (x₀ + s • y) (z₀ + s ^ 2 * t)) -
            ∑ k ∈ Finset.range (N - d + 1), s ^ k * parabTaylorCoeff F (pt3 x₀ z₀) k y t|
        ≤ s ^ d * (C * s ^ (N - d + 1) * (1 + |t|) ^ (N - d + 1)) :=
          mul_le_mul_of_nonneg_left hrem (pow_nonneg hs.le d)
      _ = C * (s ^ d * s ^ (N - d + 1)) * (1 + |t|) ^ (N - d + 1) := by ring
      _ = C * s ^ (N + 1) * (1 + |t|) ^ (N - d + 1) := by rw [hpow_s]
      _ ≤ C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hpow_t (mul_nonneg hC_nn (pow_nonneg hs.le _))
  · have hlt : N < d := Nat.lt_of_not_ge hdN
    obtain ⟨M, hM⟩ := (isCompact_closedBall (pt3 x₀ z₀) (2 + r₀)).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun s hs hs1 y hy t ht => ?_⟩
    have hemp : Finset.Icc d N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, sub_zero, abs_mul, abs_pow, abs_of_pos hs]
    have hmem : pt3 (x₀ + s • y) (z₀ + s ^ 2 * t) ∈ Metric.closedBall (pt3 x₀ z₀) (2 + r₀) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_pt3_sub_le (x₀ + s • y) x₀ (z₀ + s ^ 2 * t) z₀
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs] at h1
      have hsy : s * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
      linarith
    have hF_le : |F (pt3 (x₀ + s • y) (z₀ + s ^ 2 * t))| ≤ max M 0 :=
      (by simpa [Real.norm_eq_abs] using hM _ hmem : |_| ≤ M).trans (le_max_left _ _)
    have hsp : s ^ d ≤ s ^ (N + 1) := pow_le_pow_of_le_one hs.le hs1 (by omega)
    have htp : (1 : ℝ) ≤ (1 + |t|) ^ (N + 1) := one_le_pow₀ (by linarith [abs_nonneg t])
    calc s ^ d * |F (pt3 (x₀ + s • y) (z₀ + s ^ 2 * t))|
        ≤ s ^ (N + 1) * max M 0 := mul_le_mul hsp hF_le (abs_nonneg _) (pow_nonneg hs.le _)
      _ = max M 0 * s ^ (N + 1) * 1 := by ring
      _ ≤ max M 0 * s ^ (N + 1) * (1 + |t|) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left htp (mul_nonneg (le_max_right _ _) (pow_nonneg hs.le _))

private lemma sum_Icc_ite_eq {α : Type*} [AddCommMonoid α] (d N : ℕ) (hd : 1 ≤ d) (f : ℕ → α) :
    ∑ r ∈ Finset.Icc 1 N, (if d ≤ r then f r else 0) = ∑ r ∈ Finset.Icc d N, f r := by
  rw [← Finset.sum_filter]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Single-mode WKB Taylor residual bound: for any `p : WkbPoly` and expansion order `N`,
`s⁴ div(A ∇(wkbMode p))` agrees with `e^{Φ_s} (L₀ p + ∑_{r=1}^N s^r L_r p)` up to
`C * exp(-ρ₀ t) * s^{N+1} * (1 + |t|)^D` whenever `ρ₀` solves the eikonal equation. -/
theorem wkbMode_divAniso_taylor_bound {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    {L : ℝ} {x₀ ξ : R2} {ρ₀ r_g r₀ : ℝ} (hr₀ : 0 < r₀)
    (hBNG : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A)
    (heik : A (pt3 x₀ (-L / 2)) 2 2 * ρ₀ ^ 2 =
      ∑ α : Fin 2, ∑ β : Fin 2, A (pt3 x₀ (-L / 2)) α.castSucc β.castSucc * ξ α * ξ β)
    (p : WkbPoly) (N : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ x ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g,
        ‖s⁻¹ • (proj2 x - x₀)‖ ≤ 1 / 2 → |x 2 + L / 2| ≤ r₀ →
          ‖(((s ^ 4 : ℝ) : ℂ)) * divAnisoOpND b3 (anisoRealToC A) (wkbMode L x₀ ξ ρ₀ s p) x -
            Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) *
              (((A (pt3 x₀ (-L / 2)) 2 2 : ℝ) : ℂ) *
                  (p.derivT.derivT.sub (p.derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval
                    (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2)) +
                ∑ r ∈ Finset.Icc 1 N, ((s ^ r : ℝ) : ℂ) *
                  (wkbOpTerm A (pt3 x₀ (-L / 2)) ξ ρ₀ r p).eval
                    (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2)))‖ ≤
            C * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
              s ^ (N + 1) * (1 + |(s ^ 2)⁻¹ * (x 2 + L / 2)|) ^ D := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  let A22 : R3 → ℝ := fun x => A x 2 2
  let dA22 : R3 → ℝ := iterDirDerivR 2 1 A22
  let Aαβ : Fin 2 → Fin 2 → R3 → ℝ := fun α β x => A x α.castSucc β.castSucc
  let dAαβ : Fin 2 → Fin 2 → R3 → ℝ := fun α β => iterDirDerivR α.castSucc 1 (Aαβ α β)
  have hA22_sm : ContDiff ℝ (⊤ : ℕ∞) A22 := hA 2 2
  have hdA22_sm : ContDiff ℝ (⊤ : ℕ∞) dA22 := contDiff_iterDirDerivR 2 1 hA22_sm
  have hAαβ_sm : ∀ α β : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (Aαβ α β) := fun α β =>
    hA α.castSucc β.castSucc
  have hdAαβ_sm : ∀ α β : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (dAαβ α β) := fun α β =>
    contDiff_iterDirDerivR α.castSucc 1 (hAαβ_sm α β)
  -- Parabolic Taylor shifted bounds for all 7 coefficient families
  obtain ⟨C1, hC1_nn, hC1⟩ := parab_taylor_shifted_bound hA22_sm x₀ (-L / 2) hr₀ 0 N
  obtain ⟨C4a, hC4a_nn, hC4a⟩ := parab_taylor_shifted_bound hdA22_sm x₀ (-L / 2) hr₀ 2 N
  have hT0 : ∀ α β : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ 0 * Aαβ α β (pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc 0 N, s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 0) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := fun α β =>
    parab_taylor_shifted_bound (hAαβ_sm α β) x₀ (-L / 2) hr₀ 0 N
  have hT1 : ∀ α β : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ 1 * Aαβ α β (pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc 1 N, s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 1) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := fun α β =>
    parab_taylor_shifted_bound (hAαβ_sm α β) x₀ (-L / 2) hr₀ 1 N
  have hT2 : ∀ α β : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ 2 * Aαβ α β (pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc 2 N, s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 2) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := fun α β =>
    parab_taylor_shifted_bound (hAαβ_sm α β) x₀ (-L / 2) hr₀ 2 N
  have hT2d : ∀ α β : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ 2 * dAαβ α β (pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc 2 N, s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 2) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := fun α β =>
    parab_taylor_shifted_bound (hdAαβ_sm α β) x₀ (-L / 2) hr₀ 2 N
  have hT3d : ∀ α β : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (y : R2), ‖y‖ ≤ 1 / 2 → ∀ (t : ℝ), |s ^ 2 * t| ≤ r₀ →
        |s ^ 3 * dAαβ α β (pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t)) -
            ∑ r ∈ Finset.Icc 3 N, s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 3) y t| ≤
          C * s ^ (N + 1) * (1 + |t|) ^ (N + 1) := fun α β =>
    parab_taylor_shifted_bound (hdAαβ_sm α β) x₀ (-L / 2) hr₀ 3 N
  choose C0 hC0_nn hC0 using hT0
  choose C1t hC1t_nn hC1t using hT1
  choose C2t hC2t_nn hC2t using hT2
  choose C2d hC2d_nn hC2d using hT2d
  choose C3d hC3d_nn hC3d using hT3d
  -- Uniform polynomial bounds on the WkbPoly factors
  let qA22 : WkbPoly := (p.derivT.derivT.sub (p.derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).add
    (p.smul ((ρ₀ ^ 2 : ℝ) : ℂ))
  let qdA22 : WkbPoly := p.derivT.sub (p.smul ((ρ₀ : ℝ) : ℂ))
  obtain ⟨M1, hM1_nn, hM1⟩ := qA22.exists_norm_eval_le
  obtain ⟨M4a, hM4a_nn, hM4a⟩ := qdA22.exists_norm_eval_le
  obtain ⟨Mp, hMp_nn, hMp⟩ := p.exists_norm_eval_le
  have hMdy : ∀ α : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ y t,
      ‖(p.derivY α).eval y t‖ ≤ M * (1 + |t|) ^ (p.derivY α).deg := fun α =>
    (p.derivY α).exists_norm_eval_le
  have hMdy2 : ∀ α β : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ y t,
      ‖((p.derivY β).derivY α).eval y t‖ ≤ M * (1 + |t|) ^ ((p.derivY β).derivY α).deg :=
    fun α β => ((p.derivY β).derivY α).exists_norm_eval_le
  choose Mdy hMdy_nn hMdy using hMdy
  choose Mdy2 hMdy2_nn hMdy2 using hMdy2
  -- Common polynomial degree D ≥ max of all degrees + N + 1
  set D : ℕ := p.deg + (N + 1)
  have hdeg_qA22 : qA22.deg = p.deg := by simp [qA22, WkbPoly.add, WkbPoly.sub, WkbPoly.neg,
    WkbPoly.smul, WkbPoly.derivT]
  have hdeg_qdA22 : qdA22.deg = p.deg := by simp [qdA22, WkbPoly.add, WkbPoly.sub, WkbPoly.neg,
    WkbPoly.smul, WkbPoly.derivT]
  have hdeg_dy : ∀ α, (p.derivY α).deg = p.deg := fun _ => rfl
  have hdeg_dy2 : ∀ α β, ((p.derivY β).derivY α).deg = p.deg := fun _ _ => rfl
  set Ctot : ℝ := C1 * M1 + C4a * M4a +
    ∑ α : Fin 2, ∑ β : Fin 2,
      (C0 α β * (|ξ α * ξ β| * Mp) +
        C1t α β * (|ξ α| * Mdy β + |ξ β| * Mdy α) +
        C2t α β * Mdy2 α β +
        C2d α β * (|ξ β| * Mp) +
        C3d α β * Mdy β)
  have hCtot_nn : 0 ≤ Ctot := by
    refine add_nonneg (add_nonneg (mul_nonneg hC1_nn hM1_nn) (mul_nonneg hC4a_nn hM4a_nn))
      (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => ?_)
    have := hC0_nn α β; have := hC1t_nn α β; have := hC2t_nn α β
    have := hC2d_nn α β; have := hC3d_nn α β
    have := hMdy_nn α; have := hMdy_nn β; have := hMdy2_nn α β
    positivity
  refine ⟨Ctot, D, hCtot_nn, fun s hs hs1 x hx hy hxr => ?_⟩
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  set E : ℂ := Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)
  have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
  have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
  have hs4 : s ^ 4 ≠ 0 := (pow_pos hs 4).ne'
  have hst : s ^ 2 * t = x 2 + L / 2 := by dsimp [t]; field_simp [hs2]
  have hpt : pt3 (x₀ + s • y) (-L / 2 + s ^ 2 * t) = x := by
    ext i; fin_cases i
    · simp [pt3, proj2, b3, e2, y]; field_simp [hs.ne']; ring
    · simp [pt3, proj2, b3, e2, y]; field_simp [hs.ne']; ring
    · simp [pt3, b3, hst]; ring
  have hE_norm : ‖E‖ = Real.exp (-ρ₀ * t) := by
    dsimp only [E]
    rw [Complex.norm_exp]
    congr 1
    simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
    dsimp only [t]; ring
  -- Expand s⁴ * div(A ∇(wkbMode p)) using divAnisoOpND_bdryNormal_eq
  have hdiv := divAnisoOpND_bdryNormal_eq (fun i j => (hA i j).of_le (by simp)) hBNG
    ((contDiff_wkbMode L x₀ ξ ρ₀ s p).of_le (by simp)) hx
  rw [hdiv, dirDeriv_wkbMode_norm, dirDeriv_wkbMode_norm_norm]
  simp_rw [dirDeriv_wkbMode_tan, dirDeriv_wkbMode_tan_tan]
  -- Simplify s⁴ * wkbMode factors by factoring out E
  have hwm : ∀ q : WkbPoly, wkbMode L x₀ ξ ρ₀ s q x = E * q.eval y t := fun _ => rfl
  -- Helper: real Taylor remainder bound lifted to ℂ
  have hdiff_eq : (((s ^ 4 : ℝ) : ℂ)) *
        (((dA22 x : ℝ) : ℂ) *
            ((((s ^ 2)⁻¹ : ℝ) : ℂ) * (wkbMode L x₀ ξ ρ₀ s p.derivT x -
              ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x)) +
          ((A22 x : ℝ) : ℂ) *
            ((((s ^ 4)⁻¹ : ℝ) : ℂ) * (wkbMode L x₀ ξ ρ₀ s p.derivT.derivT x -
              ((2 * ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p.derivT x +
              ((ρ₀ ^ 2 : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x)) +
          ∑ α : Fin 2, ∑ β : Fin 2,
            (((dAαβ α β x : ℝ) : ℂ) *
                ((Complex.I * (((s ^ 2)⁻¹ * ξ β : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p x +
                  ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) x) +
              ((Aαβ α β x : ℝ) : ℂ) *
                (-(((s ^ 4)⁻¹ * (ξ α * ξ β) : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x +
                  Complex.I * (((s ^ 3)⁻¹ : ℝ) : ℂ) *
                    (((ξ α : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY β) x +
                      ((ξ β : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY α) x) +
                  (((s ^ 2)⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((p.derivY β).derivY α) x))) -
      E * (((A p₀ 2 2 : ℝ) : ℂ) *
            (p.derivT.derivT.sub (p.derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
          ∑ r ∈ Finset.Icc 1 N, ((s ^ r : ℝ) : ℂ) *
            (wkbOpTerm A p₀ ξ ρ₀ r p).eval y t) =
      E * (
        (((s ^ 0 * A22 x - ∑ r ∈ Finset.Icc 0 N,
              s ^ r * parabTaylorCoeff A22 p₀ (r - 0) y t : ℝ) : ℂ) * qA22.eval y t) +
        (((s ^ 2 * dA22 x - ∑ r ∈ Finset.Icc 2 N,
              s ^ r * parabTaylorCoeff dA22 p₀ (r - 2) y t : ℝ) : ℂ) * qdA22.eval y t) +
        ∑ α : Fin 2, ∑ β : Fin 2, (
          -(((s ^ 0 * Aαβ α β x - ∑ r ∈ Finset.Icc 0 N,
                s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 0) y t : ℝ) : ℂ) *
              (((ξ α * ξ β : ℝ) : ℂ) * p.eval y t)) +
          Complex.I * (((s ^ 1 * Aαβ α β x - ∑ r ∈ Finset.Icc 1 N,
                s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 1) y t : ℝ) : ℂ) *
              (((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t +
                ((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t)) +
          (((s ^ 2 * Aαβ α β x - ∑ r ∈ Finset.Icc 2 N,
                s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
              ((p.derivY β).derivY α).eval y t) +
          Complex.I * (((s ^ 2 * dAαβ α β x - ∑ r ∈ Finset.Icc 2 N,
                s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
              (((ξ β : ℝ) : ℂ) * p.eval y t)) +
          (((s ^ 3 * dAαβ α β x - ∑ r ∈ Finset.Icc 3 N,
                s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 3) y t : ℝ) : ℂ) *
              (p.derivY β).eval y t))) := by
    -- Expand wkbOpTerm sum over Icc 1 N and split Icc 0 N into 0 + Icc 1 N
    have hsplit0 : ∀ F : R3 → ℝ,
        ∑ r ∈ Finset.Icc 0 N, s ^ r * parabTaylorCoeff F p₀ (r - 0) y t =
          F p₀ + ∑ r ∈ Finset.Icc 1 N, s ^ r * parabTaylorCoeff F p₀ r y t := fun F => by
      have h0mem : (0 : ℕ) ∈ Finset.Icc 0 N := Finset.left_mem_Icc.mpr (Nat.zero_le N)
      rw [← Finset.add_sum_erase _ _ h0mem, pow_zero, one_mul, Nat.sub_zero, parabTaylorCoeff_zero]
      have hers : (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := by
        ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      simp only [hers, Nat.sub_zero]
    have hwkb_sum : ∑ r ∈ Finset.Icc 1 N, ((s ^ r : ℝ) : ℂ) * (wkbOpTerm A p₀ ξ ρ₀ r p).eval y t =
        (((∑ r ∈ Finset.Icc 1 N, s ^ r * parabTaylorCoeff A22 p₀ r y t : ℝ) : ℂ) * qA22.eval y t) +
        (((∑ r ∈ Finset.Icc 2 N, s ^ r * parabTaylorCoeff dA22 p₀ (r - 2) y t : ℝ) : ℂ) *
          qdA22.eval y t) +
        ∑ α : Fin 2, ∑ β : Fin 2, (
          -(((∑ r ∈ Finset.Icc 1 N, s ^ r * parabTaylorCoeff (Aαβ α β) p₀ r y t : ℝ) : ℂ) *
              (((ξ α * ξ β : ℝ) : ℂ) * p.eval y t)) +
          Complex.I * (((∑ r ∈ Finset.Icc 1 N,
                s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 1) y t : ℝ) : ℂ) *
              (((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t +
                ((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t)) +
          (((∑ r ∈ Finset.Icc 2 N,
                s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
              ((p.derivY β).derivY α).eval y t) +
          Complex.I * (((∑ r ∈ Finset.Icc 2 N,
                s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
              (((ξ β : ℝ) : ℂ) * p.eval y t)) +
          (((∑ r ∈ Finset.Icc 3 N,
                s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 3) y t : ℝ) : ℂ) *
              (p.derivY β).eval y t)) := by
      have heval_r : ∀ r : ℕ, ((s ^ r : ℝ) : ℂ) * (wkbOpTerm A p₀ ξ ρ₀ r p).eval y t =
          (((s ^ r * parabTaylorCoeff A22 p₀ r y t : ℝ) : ℂ) * qA22.eval y t) +
          (if 2 ≤ r then (((s ^ r * parabTaylorCoeff dA22 p₀ (r - 2) y t : ℝ) : ℂ) *
            qdA22.eval y t) else 0) +
          ∑ α : Fin 2, ∑ β : Fin 2, (
            -(((s ^ r * parabTaylorCoeff (Aαβ α β) p₀ r y t : ℝ) : ℂ) *
                (((ξ α * ξ β : ℝ) : ℂ) * p.eval y t)) +
            Complex.I * (((s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 1) y t : ℝ) : ℂ) *
                (((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t +
                  ((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t)) +
            (if 2 ≤ r then (((s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
                ((p.derivY β).derivY α).eval y t) else 0) +
            (if 2 ≤ r then Complex.I *
                (((s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
                (((ξ β : ℝ) : ℂ) * p.eval y t)) else 0) +
            (if 3 ≤ r then (((s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 3) y t : ℝ) : ℂ) *
                (p.derivY β).eval y t) else 0)) := fun r => by
        unfold wkbOpTerm
        simp only [WkbPoly.eval_add, WkbPoly.eval_sub, WkbPoly.eval_neg, WkbPoly.eval_smul,
          WkbPoly.eval_sumFinset, WkbPoly.eval_mulParabTaylor, qA22, qdA22,
          A22, dA22, Aαβ, dAαβ]
        split_ifs <;> simp only [WkbPoly.eval_add, WkbPoly.eval_sub, WkbPoly.eval_smul,
          WkbPoly.eval_sumFinset, WkbPoly.eval_mulParabTaylor, WkbPoly.eval_zero,
          Fin.sum_univ_two, Complex.ofReal_mul] <;> ring
      simp_rw [heval_r]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hcomm : ∀ (F : Fin 2 → Fin 2 → ℕ → ℂ),
          (∑ r ∈ Finset.Icc 1 N, ∑ α : Fin 2, ∑ β : Fin 2, F α β r) =
            ∑ α : Fin 2, ∑ β : Fin 2, ∑ r ∈ Finset.Icc 1 N, F α β r := fun F => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      simp_rw [hcomm, sum_Icc_ite_eq 2 N (by norm_num), sum_Icc_ite_eq 3 N (by norm_num),
        ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [hwkb_sum]
    simp_rw [hsplit0, hwm]
    have hqA : qA22.eval y t = (p.derivT.derivT.sub (p.derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
        ((ρ₀ ^ 2 : ℝ) : ℂ) * p.eval y t := by
      simp [qA22, WkbPoly.eval_add, WkbPoly.eval_smul]
    have hqdA : qdA22.eval y t = p.derivT.eval y t - ((ρ₀ : ℝ) : ℂ) * p.eval y t := by
      simp [qdA22, WkbPoly.eval_sub, WkbPoly.eval_smul]
    have heikC : ((A p₀ 2 2 : ℝ) : ℂ) * ((ρ₀ ^ 2 : ℝ) : ℂ) =
        ∑ α : Fin 2, ∑ β : Fin 2, ((Aαβ α β p₀ : ℝ) : ℂ) * ((ξ α * ξ β : ℝ) : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) heik
      simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Aαβ, mul_assoc] using this
    simp only [hqA, hqdA, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_inv, pow_zero, pow_one, one_mul, Fin.sum_univ_two,
      WkbPoly.eval_sub, WkbPoly.eval_smul, A22] at heikC ⊢
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp [hsC]
    linear_combination E * p.eval y t * heikC
  rw [hdiff_eq, norm_mul, hE_norm]
  -- Bound each of the 7 remainder products using parab_taylor_shifted_bound and WkbPoly bounds
  have hpow_comb : (1 + |t|) ^ (N + 1) * (1 + |t|) ^ p.deg = (1 + |t|) ^ D := by
    rw [← pow_add]; congr 1; dsimp [D]; omega
  have ht_abs : |s ^ 2 * t| ≤ r₀ := by rwa [hst]
  have h1_le : ‖(((s ^ 0 * A22 x - ∑ r ∈ Finset.Icc 0 N,
          s ^ r * parabTaylorCoeff A22 p₀ (r - 0) y t : ℝ) : ℂ) * qA22.eval y t)‖ ≤
      C1 * M1 * s ^ (N + 1) * (1 + |t|) ^ D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha := hC1 s hs hs1 y hy t ht_abs; rw [hpt] at ha
    have hb := hM1 y t; rw [hdeg_qA22] at hb
    calc _ ≤ (C1 * s ^ (N + 1) * (1 + |t|) ^ (N + 1)) * (M1 * (1 + |t|) ^ p.deg) :=
          mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = C1 * M1 * s ^ (N + 1) * ((1 + |t|) ^ (N + 1) * (1 + |t|) ^ p.deg) := by ring
      _ = C1 * M1 * s ^ (N + 1) * (1 + |t|) ^ D := by rw [hpow_comb]
  have h4a_le : ‖(((s ^ 2 * dA22 x - ∑ r ∈ Finset.Icc 2 N,
          s ^ r * parabTaylorCoeff dA22 p₀ (r - 2) y t : ℝ) : ℂ) * qdA22.eval y t)‖ ≤
      C4a * M4a * s ^ (N + 1) * (1 + |t|) ^ D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha := hC4a s hs hs1 y hy t ht_abs; rw [hpt] at ha
    have hb := hM4a y t; rw [hdeg_qdA22] at hb
    calc _ ≤ (C4a * s ^ (N + 1) * (1 + |t|) ^ (N + 1)) * (M4a * (1 + |t|) ^ p.deg) :=
          mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = C4a * M4a * s ^ (N + 1) * ((1 + |t|) ^ (N + 1) * (1 + |t|) ^ p.deg) := by ring
      _ = C4a * M4a * s ^ (N + 1) * (1 + |t|) ^ D := by rw [hpow_comb]
  have hαβ_le : ∀ α β : Fin 2,
      ‖-(((s ^ 0 * Aαβ α β x - ∑ r ∈ Finset.Icc 0 N,
              s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 0) y t : ℝ) : ℂ) *
            (((ξ α * ξ β : ℝ) : ℂ) * p.eval y t)) +
        Complex.I * (((s ^ 1 * Aαβ α β x - ∑ r ∈ Finset.Icc 1 N,
              s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 1) y t : ℝ) : ℂ) *
            (((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t +
              ((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t)) +
        (((s ^ 2 * Aαβ α β x - ∑ r ∈ Finset.Icc 2 N,
              s ^ r * parabTaylorCoeff (Aαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
            ((p.derivY β).derivY α).eval y t) +
        Complex.I * (((s ^ 2 * dAαβ α β x - ∑ r ∈ Finset.Icc 2 N,
              s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 2) y t : ℝ) : ℂ) *
            (((ξ β : ℝ) : ℂ) * p.eval y t)) +
        (((s ^ 3 * dAαβ α β x - ∑ r ∈ Finset.Icc 3 N,
              s ^ r * parabTaylorCoeff (dAαβ α β) p₀ (r - 3) y t : ℝ) : ℂ) *
            (p.derivY β).eval y t)‖ ≤
      (C0 α β * (|ξ α * ξ β| * Mp) +
        C1t α β * (|ξ α| * Mdy β + |ξ β| * Mdy α) +
        C2t α β * Mdy2 α β +
        C2d α β * (|ξ β| * Mp) +
        C3d α β * Mdy β) * s ^ (N + 1) * (1 + |t|) ^ D := fun α β => by
    have ha0 := hC0 α β s hs hs1 y hy t ht_abs; rw [hpt] at ha0
    have ha1 := hC1t α β s hs hs1 y hy t ht_abs; rw [hpt] at ha1
    have ha2 := hC2t α β s hs hs1 y hy t ht_abs; rw [hpt] at ha2
    have ha2d := hC2d α β s hs hs1 y hy t ht_abs; rw [hpt] at ha2d
    have ha3d := hC3d α β s hs hs1 y hy t ht_abs; rw [hpt] at ha3d
    have hb0 : ‖(((ξ α * ξ β : ℝ) : ℂ) * p.eval y t)‖ ≤
        (|ξ α * ξ β| * Mp) * (1 + |t|) ^ p.deg := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hMp y t) (abs_nonneg _)
    have hb1 : ‖(((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t +
          ((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t)‖ ≤
        (|ξ α| * Mdy β + |ξ β| * Mdy α) * (1 + |t|) ^ p.deg := by
      calc _ ≤ ‖((ξ α : ℝ) : ℂ) * (p.derivY β).eval y t‖ +
            ‖((ξ β : ℝ) : ℂ) * (p.derivY α).eval y t‖ := norm_add_le _ _
        _ ≤ |ξ α| * (Mdy β * (1 + |t|) ^ p.deg) + |ξ β| * (Mdy α * (1 + |t|) ^ p.deg) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (by simpa [hdeg_dy] using hMdy β y t) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (by simpa [hdeg_dy] using hMdy α y t) (abs_nonneg _))
        _ = (|ξ α| * Mdy β + |ξ β| * Mdy α) * (1 + |t|) ^ p.deg := by ring
    have hb2 : ‖((p.derivY β).derivY α).eval y t‖ ≤ Mdy2 α β * (1 + |t|) ^ p.deg := by
      simpa [hdeg_dy2] using hMdy2 α β y t
    have hb2d : ‖(((ξ β : ℝ) : ℂ) * p.eval y t)‖ ≤ (|ξ β| * Mp) * (1 + |t|) ^ p.deg := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hMp y t) (abs_nonneg _)
    have hb3d : ‖(p.derivY β).eval y t‖ ≤ Mdy β * (1 + |t|) ^ p.deg := by
      simpa [hdeg_dy] using hMdy β y t
    have hstep : ∀ {c₁ c₂ : ℝ} {z : ℂ} {r : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ →
        |r| ≤ c₁ * s ^ (N + 1) * (1 + |t|) ^ (N + 1) → ‖z‖ ≤ c₂ * (1 + |t|) ^ p.deg →
        ‖((r : ℝ) : ℂ) * z‖ ≤ c₁ * c₂ * s ^ (N + 1) * (1 + |t|) ^ D :=
      fun {c₁ c₂ z r} hc1 hc2 hr hz => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (c₁ * s ^ (N + 1) * (1 + |t|) ^ (N + 1)) * (c₂ * (1 + |t|) ^ p.deg) :=
              mul_le_mul hr hz (norm_nonneg _) (by positivity)
          _ = c₁ * c₂ * s ^ (N + 1) * ((1 + |t|) ^ (N + 1) * (1 + |t|) ^ p.deg) := by ring
          _ = c₁ * c₂ * s ^ (N + 1) * (1 + |t|) ^ D := by rw [hpow_comb]
    have ht0 := hstep (hC0_nn α β) (by positivity) ha0 hb0
    have ht1 := hstep (hC1t_nn α β) (by have := hMdy_nn α; have := hMdy_nn β; positivity) ha1 hb1
    have ht2 := hstep (hC2t_nn α β) (hMdy2_nn α β) ha2 hb2
    have ht2d := hstep (hC2d_nn α β) (by positivity) ha2d hb2d
    have ht3d := hstep (hC3d_nn α β) (hMdy_nn β) ha3d hb3d
    have hmulI : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by
      rw [norm_mul, Complex.norm_I, one_mul]
    have ht0' := (norm_neg _).trans_le ht0
    have ht1' := (hmulI _).trans_le ht1
    have ht2d' := (hmulI _).trans_le ht2d
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ht0' ht1')) ht2)) ht2d')) ht3d) |>.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1_le h4a_le))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hαβ_le α β)))))
    (Real.exp_pos _).le).trans_eq ?_
  dsimp only [Ctot]
  simp only [Fin.sum_univ_two]
  ring

private lemma wkb_double_sum_reindex (K : ℕ) (c : ℂ) (f : ℕ → ℂ) (g : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.range (K + 1), c ^ n * (f n + ∑ r ∈ Finset.Icc 1 (K - n), c ^ r * g n r) =
      ∑ m ∈ Finset.range (K + 1), c ^ m * (f m + ∑ j ∈ Finset.range m, g j (m - j)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : Finset.Icc 1 (K + 1 - (K + 1)) = ∅ := by simp
    rw [hlast, Finset.sum_empty, add_zero]
    have hsplit : ∀ n ∈ Finset.range (K + 1),
        c ^ n * (f n + ∑ r ∈ Finset.Icc 1 (K + 1 - n), c ^ r * g n r) =
          c ^ n * (f n + ∑ r ∈ Finset.Icc 1 (K - n), c ^ r * g n r) +
            c ^ (K + 1) * g n (K + 1 - n) := fun n hn => by
      have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hins : Finset.Icc 1 (K + 1 - n) = insert (K + 1 - n) (Finset.Icc 1 (K - n)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (K + 1 - n) ∉ Finset.Icc 1 (K - n) := by
        simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot]
      have hpow : c ^ n * c ^ (K + 1 - n) = c ^ (K + 1) := by
        rw [← pow_add]; congr 1; omega
      calc c ^ n * (f n + (c ^ (K + 1 - n) * g n (K + 1 - n) +
              ∑ r ∈ Finset.Icc 1 (K - n), c ^ r * g n r))
          = c ^ n * (f n + ∑ r ∈ Finset.Icc 1 (K - n), c ^ r * g n r) +
              (c ^ n * c ^ (K + 1 - n)) * g n (K + 1 - n) := by ring
        _ = c ^ n * (f n + ∑ r ∈ Finset.Icc 1 (K - n), c ^ r * g n r) +
              c ^ (K + 1) * g n (K + 1 - n) := by rw [hpow]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, ← Finset.mul_sum]
    ring

private lemma etaBump_deriv_bounds (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ,
      |etaBump r₀ hr₀ z| ≤ M ∧
      |deriv (etaBump r₀ hr₀) z| ≤ M ∧
      |deriv (deriv (etaBump r₀ hr₀)) z| ≤ M := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (etaBump r₀ hr₀) := (etaBump r₀ hr₀).contDiff
  have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (etaBump r₀ hr₀)) :=
    (contDiff_infty_iff_deriv.mp hsm).2
  have h0c : Continuous (etaBump r₀ hr₀) := hsm.continuous
  have h1c : Continuous (deriv (etaBump r₀ hr₀)) := hsm1.continuous
  have h2c : Continuous (deriv (deriv (etaBump r₀ hr₀))) :=
    (contDiff_infty_iff_deriv.mp hsm1).2.continuous
  obtain ⟨M0, hM0⟩ :=
    (isCompact_closedBall (0 : ℝ) r₀).exists_bound_of_continuousOn h0c.continuousOn
  obtain ⟨M1, hM1⟩ :=
    (isCompact_closedBall (0 : ℝ) r₀).exists_bound_of_continuousOn h1c.continuousOn
  obtain ⟨M2, hM2⟩ :=
    (isCompact_closedBall (0 : ℝ) r₀).exists_bound_of_continuousOn h2c.continuousOn
  set M : ℝ := max (max M0 M1) (max M2 0)
  have hM_nn : 0 ≤ M := le_trans (le_max_right M2 0) (le_max_right _ _)
  refine ⟨M, hM_nn, fun z => ?_⟩
  by_cases hz : |z| ≤ r₀
  · have hmem : z ∈ Metric.closedBall (0 : ℝ) r₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz
    exact ⟨(by simpa [Real.norm_eq_abs] using hM0 z hmem : |_| ≤ M0).trans
        ((le_max_left _ _).trans (le_max_left _ _)),
      (by simpa [Real.norm_eq_abs] using hM1 z hmem : |_| ≤ M1).trans
        ((le_max_right _ _).trans (le_max_left _ _)),
      (by simpa [Real.norm_eq_abs] using hM2 z hmem : |_| ≤ M2).trans
        ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hgt : r₀ < |z| := lt_of_not_ge hz
    have hev0 : (etaBump r₀ hr₀ : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with w hw
      exact (etaBump r₀ hr₀).zero_of_le_dist
        (by simpa [etaBump, dist_zero_right, Real.norm_eq_abs] using hw.le)
    have hev1 : deriv (etaBump r₀ hr₀) =ᶠ[𝓝 z] 0 := by
      obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hev0
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      have hevw : (etaBump r₀ hr₀ : ℝ → ℝ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hU_open.mem_nhds hw] with u hu using hU_sub u hu
      rw [hevw.deriv_eq]; simp
    have h0z : etaBump r₀ hr₀ z = 0 := hev0.eq_of_nhds
    have h1z : deriv (etaBump r₀ hr₀) z = 0 := hev1.eq_of_nhds
    have h2z : deriv (deriv (etaBump r₀ hr₀)) z = 0 := by rw [hev1.deriv_eq]; simp
    simp [h0z, h1z, h2z, hM_nn]

private lemma dirDeriv_etaC_gen (L : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : R3) :
    (∀ α : Fin 2, dirDeriv b3 α.castSucc (fun y : R3 => ((g (y 2 + L / 2) : ℝ) : ℂ)) x = 0) ∧
    dirDeriv b3 2 (fun y : R3 => ((g (y 2 + L / 2) : ℝ) : ℂ)) x =
      ((deriv g (x 2 + L / 2) : ℝ) : ℂ) := by
  have hfd_g : ∀ j : Fin 3, dirDeriv b3 j (fun y : R3 => ((g (y 2 + L / 2) : ℝ) : ℂ)) x =
      ((deriv g (x 2 + L / 2) * (b3 j 2) : ℝ) : ℂ) := fun j => by
    let φ : ℝ → R3 := fun τ => x + τ • b3 j
    have hφ0 : φ 0 = x := by simp [φ]
    have hφd : HasDerivAt φ (b3 j) (0 : ℝ) := by
      simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have hsm : ContDiff ℝ 1 (fun y : R3 => ((g (y 2 + L / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg.comp
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add contDiff_const))
    have hdir : dirDeriv b3 j (fun y : R3 => ((g (y 2 + L / 2) : ℝ) : ℂ)) x =
        deriv (fun τ : ℝ => ((g (φ τ 2 + L / 2) : ℝ) : ℂ)) (0 : ℝ) := by
      unfold dirDeriv
      have hcomp := (hsm.differentiable one_ne_zero (φ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφd
      rw [hφ0] at hcomp; exact hcomp.deriv.symm
    rw [hdir]
    let ψ : ℝ → ℝ := fun τ => (x 2 + L / 2) + b3 j 2 * τ
    have hψ_eq : (fun τ : ℝ => φ τ 2 + L / 2) = ψ :=
      funext fun τ => by simp [φ, ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hψ0 : ψ 0 = x 2 + L / 2 := by simp [ψ]
    have hlin : HasDerivAt ψ (b3 j 2) (0 : ℝ) := by
      simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).const_mul (b3 j 2)).const_add (x 2 + L / 2)
    have hdg : HasDerivAt (fun τ : ℝ => g (ψ τ)) (deriv g (x 2 + L / 2) * b3 j 2) (0 : ℝ) := by
      have h1 := (hg.differentiable one_ne_zero (ψ 0)).hasDerivAt.comp (0 : ℝ) hlin
      rwa [hψ0] at h1
    have hcompC : HasDerivAt (fun τ : ℝ => ((g (ψ τ) : ℝ) : ℂ))
        (((deriv g (x 2 + L / 2) * b3 j 2 : ℝ) : ℂ)) (0 : ℝ) := by
      have hc := Complex.ofRealCLM.hasDerivAt.scomp (0 : ℝ) hdg
      refine hc.congr_deriv ?_
      simp [Complex.real_smul]; split_ifs <;> simp
    have hfn : (fun τ : ℝ => ((g (φ τ 2 + L / 2) : ℝ) : ℂ)) = fun τ => ((g (ψ τ) : ℝ) : ℂ) := by
      funext τ; rw [congrFun hψ_eq τ]
    rw [hfn, hcompC.deriv]
  refine ⟨fun α => by rw [hfd_g α.castSucc]; fin_cases α <;> simp [b3], ?_⟩
  rw [hfd_g 2]; simp [b3]

private lemma dirDeriv_etaC (L r₀ : ℝ) (hr₀ : 0 < r₀) (x : R3) :
    (∀ α : Fin 2, dirDeriv b3 α.castSucc
      (fun y : R3 => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ)) x = 0) ∧
    dirDeriv b3 2 (fun y : R3 => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ)) x =
      ((deriv (etaBump r₀ hr₀) (x 2 + L / 2) : ℝ) : ℂ) ∧
    dirDeriv b3 2 (dirDeriv b3 2
      (fun y : R3 => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ))) x =
      ((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ) := by
  have hsm0 : ContDiff ℝ (⊤ : ℕ∞) (etaBump r₀ hr₀) := (etaBump r₀ hr₀).contDiff
  have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (etaBump r₀ hr₀)) := (contDiff_infty_iff_deriv.mp hsm0).2
  have h1 := dirDeriv_etaC_gen L (hsm0.of_le (by simp)) x
  have h2 := dirDeriv_etaC_gen L (hsm1.of_le (by simp)) x
  have hfun : dirDeriv b3 2 (fun y : R3 => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ)) =
      fun y : R3 => ((deriv (etaBump r₀ hr₀) (y 2 + L / 2) : ℝ) : ℂ) :=
    funext fun y => (dirDeriv_etaC_gen L (hsm0.of_le (by simp)) y).2
  exact ⟨h1.1, h1.2, by rw [hfun]; exact h2.2⟩

private lemma wkbQuasimode_norm_supp_closure {x₀ : R2}
    {s : ℝ} (hs : 0 < s)
    {g : R3 → ℝ} (hg_cont : Continuous g)
    (hg_open : ∀ x : R3, (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 x - x₀)‖ → g x = 0)
    (x : R3) (hx : (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖) : g x = 0 := by
  have hmem : x ∈ closure {z : R3 | (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 z - x₀)‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set y : R2 := proj2 x - x₀
    have hy_pos : 0 < ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs] at hx
      linarith
    set δ : ℝ := ε / (2 * ‖y‖)
    set z : R3 := pt3 (x₀ + (1 + δ) • y) (x 2)
    refine ⟨z, ?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 z - x₀)‖
      have hproj : proj2 z - x₀ = (1 + δ) • y := by
        ext j; fin_cases j <;> simp [z, proj2, pt3, b3, e2]
      rw [hproj, smul_comm, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + δ)]
      have hδ : 0 < δ := by positivity
      have hgt : 1 < 1 + δ := by linarith
      have hxpos : 0 < ‖s⁻¹ • y‖ := lt_of_lt_of_le (by norm_num) hx
      nlinarith
    · rw [dist_eq_norm]
      have hsub : x - z = pt3 (proj2 x) (x 2) - pt3 (x₀ + (1 + δ) • y) (x 2) := by
        rw [pt3_proj2]
      rw [hsub]
      have hle := norm_pt3_sub_le (proj2 x) (x₀ + (1 + δ) • y) (x 2) (x 2)
      rw [sub_self, abs_zero, add_zero] at hle
      have hdiff : proj2 x - (x₀ + (1 + δ) • y) = (-δ) • y := by dsimp [y]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at hle
      have heq : δ * ‖y‖ = ε / 2 := by dsimp [δ]; field_simp [hy_pos.ne']
      linarith
  exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr
    (fun z hz => hg_open z hz) hmem

/-- **Uniform `O(1)` `H¹(Q_L)` Bound for WKB Quasimodes:**
for every order `K`, `∫_{Q_L} ∑_j ‖∂_j v_K‖² ≤ C` uniformly for all `s ∈ (0, s_max]`. -/
theorem wkbQuasimode_H1_uniform_bound (A : AnisoMatR 3) {L : ℝ} (hL : 0 < L)
    {x₀ ξ : R2} {ρ₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (K : ℕ)
    {s_max : ℝ} (hs_le1 : s_max ≤ 1)
    (hs_box0 : s_max / 2 < L / 2 - |x₀ 0|) (hs_box1 : s_max / 2 < L / 2 - |x₀ 1|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max →
      ∫ x in boxSetND b3 L, ∑ j : Fin 3,
        ‖dirDeriv b3 j (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ^ 2 ≤ C := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  obtain ⟨Mη, hMη_nn, hMη⟩ := etaBump_deriv_bounds r₀ hr₀
  -- Uniform polynomial bounds on w_n, ∂_t w_n, ∂_{y_α} w_n for n ≤ K
  have hmode_bd : ∀ n : ℕ, ∃ (Cn : ℝ) (Dn : ℕ), 0 ≤ Cn ∧
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
        ‖wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) x‖ ≤
          Cn * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ Dn ∧
        ∀ j : Fin 3, ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x‖ ≤
          Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ Dn := fun n => by
    let wn := wkbSeq A p₀ ξ ρ₀ n
    obtain ⟨C0, hC0_nn, hC0⟩ := wn.exists_norm_eval_le
    obtain ⟨Ct, hCt_nn, hCt⟩ := wn.derivT.exists_norm_eval_le
    obtain ⟨Cy0, hCy0_nn, hCy0⟩ := (wn.derivY 0).exists_norm_eval_le
    obtain ⟨Cy1, hCy1_nn, hCy1⟩ := (wn.derivY 1).exists_norm_eval_le
    set Cn : ℝ := C0 + Ct + |ρ₀| * C0 + |ξ 0| * C0 + |ξ 1| * C0 + Cy0 + Cy1
    refine ⟨Cn, wn.deg, by positivity, fun s hs hs1 x hx2 => ?_⟩
    set y : R2 := s⁻¹ • (proj2 x - x₀)
    set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
    have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2
    have hE : ‖Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)‖ = Real.exp (-ρ₀ * t) := by
      rw [Complex.norm_exp]; congr 1
      simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
      dsimp [t]; ring
    have hs_inv_le : s⁻¹ ≤ (s ^ 2)⁻¹ := by
      have hs2_le : s ^ 2 ≤ s := by nlinarith
      exact inv_anti₀ (sq_pos_of_pos hs) hs2_le
    have h1_le : 1 ≤ (s ^ 2)⁻¹ := one_le_inv₀ (sq_pos_of_pos hs) |>.mpr (by nlinarith)
    have h0_le : ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
        C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      unfold wkbMode; rw [norm_mul, hE]
      have h := hC0 y t; rw [abs_of_nonneg ht_nn] at h
      calc Real.exp (-ρ₀ * t) * ‖wn.eval y t‖
          ≤ Real.exp (-ρ₀ * t) * (C0 * (1 + t) ^ wn.deg) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
    have hC0_le : C0 ≤ Cn := by
      dsimp [Cn]
      have h1 : 0 ≤ |ρ₀| * C0 := mul_nonneg (abs_nonneg _) hC0_nn
      have h2 : 0 ≤ |ξ 0| * C0 := mul_nonneg (abs_nonneg _) hC0_nn
      have h3 : 0 ≤ |ξ 1| * C0 := mul_nonneg (abs_nonneg _) hC0_nn
      linarith
    refine ⟨h0_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC0_le (Real.exp_pos _).le) (by positivity)), fun j => ?_⟩
    match j with
    | 0 =>
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
      have hd0 : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 0) x‖ ≤
          Cy0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCy0 y t; rw [abs_of_nonneg ht_nn] at h
        calc Real.exp (-ρ₀ * t) * ‖(wn.derivY 0).eval y t‖
            ≤ Real.exp (-ρ₀ * t) * (Cy0 * (1 + t) ^ wn.deg) :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = Cy0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos hs), abs_inv, abs_of_pos hs]
      have t1 : (s ^ 2)⁻¹ * |ξ 0| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (|ξ 0| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        calc _ ≤ (s ^ 2)⁻¹ * |ξ 0| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
              mul_le_mul_of_nonneg_left h0_le (by positivity)
          _ = _ := by ring
      have t2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 0) x‖ ≤
          Cy0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        calc _ ≤ (s ^ 2)⁻¹ * (Cy0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
              mul_le_mul hs_inv_le hd0 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc _ ≤ (|ξ 0| * C0 + Cy0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by linarith
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
            have hle : |ξ 0| * C0 + Cy0 ≤ Cn := by
              dsimp [Cn]
              linarith [mul_nonneg (abs_nonneg ρ₀) hC0_nn, mul_nonneg (abs_nonneg (ξ 1)) hC0_nn]
            gcongr
    | 1 =>
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
      have hd1 : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 1) x‖ ≤
          Cy1 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCy1 y t; rw [abs_of_nonneg ht_nn] at h
        calc Real.exp (-ρ₀ * t) * ‖(wn.derivY 1).eval y t‖
            ≤ Real.exp (-ρ₀ * t) * (Cy1 * (1 + t) ^ wn.deg) :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = Cy1 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos hs), abs_inv, abs_of_pos hs]
      have t1 : (s ^ 2)⁻¹ * |ξ 1| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (|ξ 1| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        calc _ ≤ (s ^ 2)⁻¹ * |ξ 1| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
              mul_le_mul_of_nonneg_left h0_le (by positivity)
          _ = _ := by ring
      have t2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 1) x‖ ≤
          Cy1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        calc _ ≤ (s ^ 2)⁻¹ * (Cy1 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
              mul_le_mul hs_inv_le hd1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc _ ≤ (|ξ 1| * C0 + Cy1) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by linarith
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
            have hle : |ξ 1| * C0 + Cy1 ≤ Cn := by
              dsimp [Cn]
              linarith [mul_nonneg (abs_nonneg ρ₀) hC0_nn, mul_nonneg (abs_nonneg (ξ 0)) hC0_nn]
            gcongr
    | 2 =>
      rw [dirDeriv_wkbMode_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (sq_pos_of_pos hs)]
      have hdt : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x‖ ≤
          Ct * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCt y t; rw [abs_of_nonneg ht_nn] at h
        calc Real.exp (-ρ₀ * t) * ‖wn.derivT.eval y t‖
            ≤ Real.exp (-ρ₀ * t) * (Ct * (1 + t) ^ wn.deg) :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = Ct * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
      have hsub : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x -
            ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : |ρ₀| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
            |ρ₀| * C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
          calc _ ≤ |ρ₀| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
                mul_le_mul_of_nonneg_left h0_le (abs_nonneg _)
            _ = _ := by ring
        linarith
      calc (s ^ 2)⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x -
              ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖
          ≤ (s ^ 2)⁻¹ * ((Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (Ct + |ρ₀| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
            have hle : Ct + |ρ₀| * C0 ≤ Cn := by
              dsimp [Cn]
              linarith [mul_nonneg (abs_nonneg (ξ 0)) hC0_nn, mul_nonneg (abs_nonneg (ξ 1)) hC0_nn]
            gcongr
  choose Cn Dn hCn_nn hCn using hmode_bd
  set Dmax : ℕ := (Finset.range (K + 1)).sup Dn
  set Csum : ℝ := ∑ n ∈ Finset.range (K + 1), Cn n
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun n _ => hCn_nn n
  obtain ⟨Cexp, hCexp_nn, hCexp⟩ := exp_poly_bound hρ₀ Dmax
  set B : ℝ := 2 * Mη * Csum * Cexp
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨3 * B ^ 2 / ρ₀, by positivity, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  have hs_box0' : s / 2 < L / 2 - |x₀ 0| := by linarith
  have hs_box1' : s / 2 < L / 2 - |x₀ 1| := by linarith
  let v := wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s
  have hv_sm : ContDiff ℝ 2 v := (contDiff_wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
  have hf_cont : Continuous (fun x : R3 => ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) := by
    have hd := fun j => continuous_dirDeriv b3 j hv_sm
    fun_prop
  have hf_supp : ∀ x : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
      ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 = 0 := fun x hx =>
    wkbQuasimode_norm_supp_closure hs hf_cont (fun z hz => by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : v =ᶠ[𝓝 z] (fun _ => 0) := by
        have hopen : IsOpen {w : R3 | (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 w - x₀)‖} :=
          isOpen_lt continuous_const (((contDiff_proj2.continuous.sub continuous_const).const_smul
            s⁻¹).norm)
        filter_upwards [hopen.mem_nhds hz] with w hw
        unfold v wkbQuasimode wkbMode
        have hs0 : ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
            (Complex.exp (wkbPhase L x₀ ξ ρ₀ s w) *
              (wkbSeq A p₀ ξ ρ₀ n).eval (s⁻¹ • (proj2 w - x₀)) ((s ^ 2)⁻¹ * (w 2 + L / 2))) = 0 :=
          Finset.sum_eq_zero fun n _ => by
            rw [(wkbSeq A p₀ ξ ρ₀ n).eval_zero_of_norm_ge hw.le, mul_zero, mul_zero]
        rw [hs0, mul_zero]
      rw [dirDeriv_eq_of_eventuallyEq j hev]
      unfold dirDeriv; simp) x hx
  have hf_le : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
        (3 * B ^ 2 * (s ^ 4)⁻¹) * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := fun x hx => by
    have hx2 : 0 ≤ x 2 + L / 2 := by
      have h2 := hx 2
      have hi : ⟪b3 2, x⟫ = x 2 := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at h2; linarith [h2.1]
    set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
    have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2
    have h1t : (1 : ℝ) ≤ 1 + t := by linarith
    have h1_s2 : 1 ≤ (s ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hs)).mpr (by nlinarith)
    let ηC : R3 → ℂ := fun z => ((etaBump r₀ hr₀ (z 2 + L / 2) : ℝ) : ℂ)
    let uK : R3 → ℂ := fun z => ∑ n ∈ Finset.range (K + 1),
      ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) z
    have hη_sm : ContDiff ℝ 2 ηC :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞)).comp
        ((etaBump r₀ hr₀).contDiff.comp
          ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add
            contDiff_const))).of_le (by simp)
    have huK_sm : ContDiff ℝ 2 uK := ContDiff.sum fun n _ =>
      contDiff_const.mul ((contDiff_wkbMode ..).of_le (by simp))
    have huK_bd : ‖uK x‖ ≤ Csum * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range (K + 1), Cn n * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
            have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
            have hDn : (1 + t) ^ Dn n ≤ (1 + t) ^ Dmax :=
              pow_le_pow_right₀ h1t (Finset.le_sup (f := Dn) hn)
            have h0 := (hCn n s hs hs1 x hx2).1
            calc s ^ n * ‖wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) x‖
                ≤ 1 * (Cn n * Real.exp (-ρ₀ * t) * (1 + t) ^ Dn n) :=
                  mul_le_mul hsn h0 (norm_nonneg _) zero_le_one
              _ ≤ Cn n * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left hDn (by have := hCn_nn n; positivity)
        _ = Csum * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            simp only [Csum, Finset.sum_mul]
    have hduK_bd : ∀ j : Fin 3, ‖dirDeriv b3 j uK x‖ ≤
        Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := fun j => by
      have hdj : dirDeriv b3 j uK x = ∑ n ∈ Finset.range (K + 1),
          ((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x := by
        rw [dirDeriv_sum_finset _ j _ fun n _ =>
          ((contDiff_wkbMode ..).differentiable (by norm_num) x).const_mul _]
        exact Finset.sum_congr rfl fun n _ =>
          dirDeriv_const_mul j _ ((contDiff_wkbMode ..).differentiable (by norm_num) x)
      rw [hdj]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range (K + 1),
              Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
            have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
            have hDn : (1 + t) ^ Dn n ≤ (1 + t) ^ Dmax :=
              pow_le_pow_right₀ h1t (Finset.le_sup (f := Dn) hn)
            have h1 := (hCn n s hs hs1 x hx2).2 j
            calc s ^ n * ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x‖
                ≤ 1 * (Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dn n) :=
                  mul_le_mul hsn h1 (norm_nonneg _) zero_le_one
              _ ≤ Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left hDn (by have := hCn_nn n; positivity)
        _ = Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            simp only [Csum, Finset.sum_mul]
    have hdv_j : ∀ j : Fin 3, ‖dirDeriv b3 j v x‖ ≤ B * (s ^ 2)⁻¹ * Real.exp (-(ρ₀ / 2) * t) := by
      intro j
      have hv_eq : v = fun z => ηC z * uK z := rfl
      rw [hv_eq, dirDeriv_mul b3 j (hη_sm.differentiable (by norm_num) x)
        (huK_sm.differentiable (by norm_num) x)]
      have hdη : ‖dirDeriv b3 j ηC x‖ ≤ Mη := by
        obtain ⟨htan, hnorm, _⟩ := dirDeriv_etaC L r₀ hr₀ x
        match j with
        | 0 =>
          rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, htan 0, norm_zero]; exact hMη_nn
        | 1 =>
          rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, htan 1, norm_zero]; exact hMη_nn
        | 2 => rw [hnorm, Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).2.1
      have hη0 : ‖ηC x‖ ≤ Mη := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).1
      have hpt_j : ‖dirDeriv b3 j ηC x * uK x + ηC x * dirDeriv b3 j uK x‖ ≤
          2 * Mη * Csum * (s ^ 2)⁻¹ * ((1 + t) ^ Dmax * Real.exp (-ρ₀ * t)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have t1 : ‖dirDeriv b3 j ηC x‖ * ‖uK x‖ ≤
            Mη * (Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax) := by
          have huK' : ‖uK x‖ ≤ Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            calc ‖uK x‖ ≤ Csum * 1 * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
                  simpa [mul_one] using huK_bd
              _ ≤ Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by gcongr
          exact mul_le_mul hdη huK' (norm_nonneg _) hMη_nn
        have t2 : ‖ηC x‖ * ‖dirDeriv b3 j uK x‖ ≤
            Mη * (Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax) :=
          mul_le_mul hη0 (hduK_bd j) (norm_nonneg _) hMη_nn
        linarith
      calc _ ≤ 2 * Mη * Csum * (s ^ 2)⁻¹ * ((1 + t) ^ Dmax * Real.exp (-ρ₀ * t)) := hpt_j
        _ ≤ 2 * Mη * Csum * (s ^ 2)⁻¹ * (Cexp * Real.exp (-(ρ₀ / 2) * t)) :=
            mul_le_mul_of_nonneg_left (hCexp t ht_nn) (by positivity)
        _ = B * (s ^ 2)⁻¹ * Real.exp (-(ρ₀ / 2) * t) := by dsimp [B]; ring
    have hsq_j : ∀ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
        (B ^ 2 * (s ^ 4)⁻¹) * Real.exp (-ρ₀ * t) := fun j => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hdv_j j) 2
      refine h.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      have hinv4 : ((s ^ 2)⁻¹) ^ 2 = (s ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
      rw [hinv4]; congr 1; congr 1; push_cast; ring
    calc ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2
        ≤ ∑ _j : Fin 3, (B ^ 2 * (s ^ 4)⁻¹) * Real.exp (-ρ₀ * t) :=
          Finset.sum_le_sum fun j _ => hsq_j j
      _ = (3 * B ^ 2 * (s ^ 4)⁻¹) * Real.exp (-ρ₀ * t) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hbd := boxSetND_parab_integral_bound hL hs hρ₀ (by positivity) hs_box0' hs_box1'
    hf_cont (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hf_supp hf_le
  refine hbd.trans_eq ?_
  have hs4 : s ^ 4 ≠ 0 := (pow_pos hs 4).ne'
  field_simp [hs4]

/-- Pointwise 0th, 1st, and 2nd derivative uniform bounds on a single WKB mode `wkbMode`. -/
private lemma wkbMode_deriv2_uniform_bound (L : ℝ) (x₀ ξ : R2) (ρ₀ : ℝ) (wn : WkbPoly) :
    ∃ (Bn : ℝ) (EBn : ℕ), 0 ≤ Bn ∧
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
        ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ EBn ∧
        (∀ j : Fin 3, ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s wn) x‖ ≤
          Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ EBn) ∧
        ‖dirDeriv b3 2 (dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s wn)) x‖ ≤
          Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ EBn ∧
        (∀ α β : Fin 2, ‖dirDeriv b3 α.castSucc
            (dirDeriv b3 β.castSucc (wkbMode L x₀ ξ ρ₀ s wn)) x‖ ≤
          Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ EBn) := by
  obtain ⟨M0, hM0_nn, hM0⟩ := wn.exists_norm_eval_le
  obtain ⟨Mt, hMt_nn, hMt⟩ := wn.derivT.exists_norm_eval_le
  obtain ⟨Mtt, hMtt_nn, hMtt⟩ := wn.derivT.derivT.exists_norm_eval_le
  choose My hMy_nn hMy using fun α : Fin 2 => (wn.derivY α).exists_norm_eval_le
  choose Myy hMyy_nn hMyy using fun α β : Fin 2 => ((wn.derivY β).derivY α).exists_norm_eval_le
  set ξm : ℝ := 1 + |ξ 0| + |ξ 1|
  set ρm : ℝ := 1 + |ρ₀|
  set MyM : ℝ := My 0 + My 1
  set MyyM : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, Myy α β
  set Bn : ℝ := (1 + ρm ^ 2 + ξm ^ 2) * (M0 + Mt + Mtt + MyM + MyyM) +
    2 * ρm * Mt + 2 * ξm * MyM
  have hBn_nn : 0 ≤ Bn := by
    have := hMy_nn 0; have := hMy_nn 1
    have hMyyM_nn : 0 ≤ MyyM := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
      hMyy_nn α β
    positivity
  refine ⟨Bn, wn.deg, hBn_nn, fun s hs hs1 x hx2 => ?_⟩
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2
  have hE : ‖Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)‖ = Real.exp (-ρ₀ * t) := by
    rw [Complex.norm_exp]; congr 1
    simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
    dsimp [t]; ring
  have hs14 : 1 ≤ (s ^ 4)⁻¹ := (one_le_inv₀ (pow_pos hs 4)).mpr (pow_le_one₀ hs.le hs1)
  have hsi4 : s⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4) (by
    have := pow_le_pow_of_le_one hs.le hs1 (show 1 ≤ 4 by omega); simpa using this)
  have hs24 : (s ^ 2)⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4)
    (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hs34 : (s ^ 3)⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4)
    (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hwm_bd : ∀ (q : WkbPoly) (Mq : ℝ), q.deg = wn.deg →
      (∀ y' t', ‖q.eval y' t'‖ ≤ Mq * (1 + |t'|) ^ q.deg) →
      ‖wkbMode L x₀ ξ ρ₀ s q x‖ ≤ Mq * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
    fun q Mq hdeg hq => by
      unfold wkbMode; rw [norm_mul, hE]
      have h := hq y t; rw [hdeg, abs_of_nonneg ht_nn] at h
      calc _ ≤ Real.exp (-ρ₀ * t) * (Mq * (1 + t) ^ wn.deg) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = Mq * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
  have h0 := hwm_bd wn M0 rfl hM0
  have ht0 := hwm_bd wn.derivT Mt rfl hMt
  have htt0 := hwm_bd wn.derivT.derivT Mtt rfl hMtt
  have hy0 : ∀ α : Fin 2, ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x‖ ≤
      My α * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := fun α => hwm_bd _ _ rfl (hMy α)
  have hyy0 : ∀ α β : Fin 2, ‖wkbMode L x₀ ξ ρ₀ s ((wn.derivY β).derivY α) x‖ ≤
      Myy α β * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := fun α β => hwm_bd _ _ rfl (hMyy α β)
  have hMy_le : ∀ α : Fin 2, My α ≤ MyM := fun α => by
    fin_cases α <;> dsimp [MyM] <;> linarith [hMy_nn 0, hMy_nn 1]
  have hMyy_le : ∀ α β : Fin 2, Myy α β ≤ MyyM := fun α β =>
    (Finset.single_le_sum (fun β' _ => hMyy_nn α β') (Finset.mem_univ β)).trans
      (Finset.single_le_sum (fun α' _ => Finset.sum_nonneg fun β' _ => hMyy_nn α' β')
        (Finset.mem_univ α))
  have hξ_le : ∀ α : Fin 2, |ξ α| ≤ ξm := fun α => by
    fin_cases α <;> dsimp [ξm] <;> linarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
  have hMyM_nn : 0 ≤ MyM := add_nonneg (hMy_nn 0) (hMy_nn 1)
  have hMyyM_nn : 0 ≤ MyyM := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    hMyy_nn α β
  have hET_nn : 0 ≤ Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by positivity
  have hξm1 : 1 ≤ ξm := by dsimp [ξm]; linarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
  have hρm1 : 1 ≤ ρm := by dsimp [ρm]; linarith [abs_nonneg ρ₀]
  have hξm2 : ξm ≤ ξm ^ 2 := by nlinarith only [hξm1]
  have hρm2 : ρm ≤ ρm ^ 2 := by nlinarith only [hρm1]
  have hBn_M0 : M0 ≤ Bn := by
    dsimp [Bn]; nlinarith only [hM0_nn, hMt_nn, hMtt_nn, hMyM_nn, hMyyM_nn, hρm1, hξm1]
  have hBn_tan : ξm * M0 + MyM ≤ Bn := by
    dsimp [Bn]; nlinarith only [hM0_nn, hMt_nn, hMtt_nn, hMyM_nn, hMyyM_nn, hρm1, hξm1, hξm2]
  have hBn_norm : Mt + ρm * M0 ≤ Bn := by
    dsimp [Bn]; nlinarith only [hM0_nn, hMt_nn, hMtt_nn, hMyM_nn, hMyyM_nn, hρm1, hξm1, hρm2]
  have hBn_nn2 : Mtt + 2 * ρm * Mt + ρm ^ 2 * M0 ≤ Bn := by
    dsimp [Bn]; nlinarith only [hM0_nn, hMt_nn, hMtt_nn, hMyM_nn, hMyyM_nn, hρm1, hξm1]
  have hBn_tt : ξm ^ 2 * M0 + 2 * ξm * MyM + MyyM ≤ Bn := by
    dsimp [Bn]; nlinarith only [hM0_nn, hMt_nn, hMtt_nn, hMyM_nn, hMyyM_nn, hρm1, hξm1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖wkbMode L x₀ ξ ρ₀ s wn x‖
        ≤ M0 * 1 * (Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) := by linarith
      _ ≤ Bn * (s ^ 4)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hBn_M0 hs14 zero_le_one hBn_nn) hET_nn
      _ = Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
  · intro j
    have htan_bd : ∀ α : Fin 2, ‖dirDeriv b3 α.castSucc (wkbMode L x₀ ξ ρ₀ s wn) x‖ ≤
        Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := fun α => by
      rw [dirDeriv_wkbMode_tan]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos hs), abs_inv, abs_of_pos hs]
      have t1 : (s ^ 2)⁻¹ * |ξ α| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (s ^ 4)⁻¹ * ξm * (M0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
        mul_le_mul (mul_le_mul hs24 (hξ_le α) (abs_nonneg _) (by positivity)) h0
          (norm_nonneg _) (by positivity)
      have t2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x‖ ≤
          (s ^ 4)⁻¹ * (MyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
        mul_le_mul hsi4 ((hy0 α).trans (by gcongr; exact hMy_le α))
          (norm_nonneg _) (by positivity)
      calc _ ≤ (ξm * M0 + MyM) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by linarith
        _ ≤ Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
    match j with
    | 0 => exact htan_bd 0
    | 1 => exact htan_bd 1
    | 2 =>
      rw [dirDeriv_wkbMode_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (sq_pos_of_pos hs)]
      have hsub : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x -
            ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (Mt + ρm * M0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |ρ₀| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
            ρm * (M0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
          mul_le_mul (by dsimp [ρm]; linarith) h0 (norm_nonneg _) (by dsimp [ρm]; positivity)
        linarith
      calc (s ^ 2)⁻¹ * _
          ≤ (s ^ 4)⁻¹ * ((Mt + ρm * M0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
            mul_le_mul hs24 hsub (norm_nonneg _) (by positivity)
        _ = (Mt + ρm * M0) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
        _ ≤ Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
  · rw [dirDeriv_wkbMode_norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos (pow_pos hs 4)]
    have htri : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT.derivT x -
          ((2 * ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn.derivT x +
          ((ρ₀ ^ 2 : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
        (Mtt + 2 * ρm * Mt + ρm ^ 2 * M0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      have htr1 : ‖((2 * ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn.derivT x‖ ≤
          (2 * ρm * Mt) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
        exact (mul_le_mul (show 2 * |ρ₀| ≤ 2 * ρm by dsimp [ρm]; linarith) ht0
          (norm_nonneg _) (by dsimp [ρm]; positivity)).trans_eq (by ring)
      have htr2 : ‖((ρ₀ ^ 2 : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (ρm ^ 2 * M0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        have hρ2 : |ρ₀| ^ 2 ≤ ρm ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by dsimp [ρm]; linarith) 2
        exact (mul_le_mul hρ2 h0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      refine ((norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add htt0 htr1)) htr2)).trans_eq (by ring)
    calc (s ^ 4)⁻¹ * _
        ≤ (s ^ 4)⁻¹ * ((Mtt + 2 * ρm * Mt + ρm ^ 2 * M0) *
            Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (Mtt + 2 * ρm * Mt + ρm ^ 2 * M0) * (s ^ 4)⁻¹ *
            Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
      _ ≤ Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
  · intro α β
    rw [dirDeriv_wkbMode_tan_tan]
    have ha1 : ‖(-(((s ^ 4)⁻¹ * (ξ α * ξ β) : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
        (ξm ^ 2 * M0) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (pow_pos hs 4), abs_mul]
      have hξ2 : |ξ α| * |ξ β| ≤ ξm ^ 2 := by
        rw [sq]; exact mul_le_mul (hξ_le α) (hξ_le β) (abs_nonneg _) (by dsimp [ξm]; positivity)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hξ2 (by positivity)) h0 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ha2 : ‖Complex.I * ((s ^ 3)⁻¹ : ℝ) *
          (((ξ α : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn.derivY β) x +
            ((ξ β : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x)‖ ≤
        (2 * ξm * MyM) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos (pow_pos hs 3)]
      have hmid : ‖((ξ α : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn.derivY β) x +
            ((ξ β : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x‖ ≤
          (2 * ξm * MyM) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have hyβ : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY β) x‖ ≤
            MyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
          (hy0 β).trans (by gcongr; exact hMy_le β)
        have hyα : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x‖ ≤
            MyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
          (hy0 α).trans (by gcongr; exact hMy_le α)
        have h1 : |ξ α| * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY β) x‖ ≤
            ξm * (MyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
          mul_le_mul (hξ_le α) hyβ (norm_nonneg _) (by dsimp [ξm]; positivity)
        have h2 : |ξ β| * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY α) x‖ ≤
            ξm * (MyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
          mul_le_mul (hξ_le β) hyα (norm_nonneg _) (by dsimp [ξm]; positivity)
        linarith
      exact (mul_le_mul hs34 hmid (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ha3 : ‖((s ^ 2)⁻¹ : ℝ) * wkbMode L x₀ ξ ρ₀ s ((wn.derivY β).derivY α) x‖ ≤
        MyyM * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (sq_pos_of_pos hs)]
      have hyy0' : ‖wkbMode L x₀ ξ ρ₀ s ((wn.derivY β).derivY α) x‖ ≤
          MyyM * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
        (hyy0 α β).trans (by gcongr; exact hMyy_le α β)
      exact (mul_le_mul hs24 hyy0' (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomb := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha1 ha2)) ha3)
    calc _ ≤ (ξm ^ 2 * M0 + 2 * ξm * MyM + MyyM) * (s ^ 4)⁻¹ *
            Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := hcomb.trans_eq (by ring)
      _ ≤ Bn * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr

/-- **Arbitrary-Order `L²(Q_L)` PDE Residual Estimate (`O(s^{2(K-1)})`):**
for any smooth real-analytic/smooth tensor `A` in boundary normal gauge on `B(p₀, r_g)` with
`A(p₀)₂₂ > 0`, eikonal `ρ₀ > 0`, cutoff `0 < r₀ < r_g`, and order `K ≥ 1`, the `K`-th order
WKB quasimode satisfies `∫_{Q_L} ‖div(A ∇ v_K)‖² ≤ C * s ^ (2 * (K - 1))` uniformly for
all `0 < s ≤ s_max`. -/
theorem wkbQuasimode_L2_residual {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    {L : ℝ} (hL : 0 < L) {x₀ ξ : R2} {ρ₀ r_g r₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hA22 : A (pt3 x₀ (-L / 2)) 2 2 ≠ 0)
    (hBNG : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A)
    (heik : A (pt3 x₀ (-L / 2)) 2 2 * ρ₀ ^ 2 =
      ∑ α : Fin 2, ∑ β : Fin 2, A (pt3 x₀ (-L / 2)) α.castSucc β.castSucc * ξ α * ξ β)
    {K : ℕ} (hK : 1 ≤ K) {s_max : ℝ} (hs_le1 : s_max ≤ 1)
    (hs_rg : s_max / 2 + r₀ < r_g)
    (hs_box0 : s_max / 2 < L / 2 - |x₀ 0|) (hs_box1 : s_max / 2 < L / 2 - |x₀ 1|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A) (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ^ 2 ≤
          C * s ^ (2 * (K - 1)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  -- Zone A (interior, x₂ + L/2 < r₀/2): Taylor cancellation of order K
  choose CA_n DA_n hCA_n_nn hCA_n using fun n =>
    wkbMode_divAniso_taylor_bound hA hr₀ hBNG heik (wkbSeq A p₀ ξ ρ₀ n) (K - n)
  set DA : ℕ := (Finset.range (K + 1)).sup DA_n
  set CA : ℝ := ∑ n ∈ Finset.range (K + 1), CA_n n
  have hCA_nn : 0 ≤ CA := Finset.sum_nonneg fun n _ => hCA_n_nn n
  obtain ⟨CE_A, hCE_A_nn, hCE_A⟩ := exp_poly_bound hρ₀ DA
  -- Zone B (cutoff transition, r₀/2 ≤ x₂ + L/2 ≤ r₀): super-polynomial decay
  obtain ⟨Mη, hMη_nn, hMη⟩ := etaBump_deriv_bounds r₀ hr₀
  have hMA : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ (i j : Fin 3) (x : R3), x ∈ Metric.closedBall p₀ (2 + r₀) →
      |A x i j| ≤ MA ∧ |iterDirDerivR i 1 (fun y => A y i j) x| ≤ MA := by
    have hpt : ∀ i j : Fin 3, ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ Metric.closedBall p₀ (2 + r₀),
        |A x i j| ≤ m ∧ |iterDirDerivR i 1 (fun y => A y i j) x| ≤ m := fun i j => by
      obtain ⟨m1, hm1⟩ := (isCompact_closedBall p₀ (2 + r₀)).exists_bound_of_continuousOn
        (hA i j).continuous.continuousOn
      obtain ⟨m2, hm2⟩ := (isCompact_closedBall p₀ (2 + r₀)).exists_bound_of_continuousOn
        (contDiff_iterDirDerivR i 1 (hA i j)).continuous.continuousOn
      exact ⟨max (max m1 m2) 0, le_max_right _ _, fun x hx =>
        ⟨(by simpa [Real.norm_eq_abs] using hm1 x hx : |_| ≤ m1).trans
          ((le_max_left _ _).trans (le_max_left _ _)),
        (by simpa [Real.norm_eq_abs] using hm2 x hx : |_| ≤ m2).trans
          ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
    choose m hm_nn hm_le using hpt
    refine ⟨∑ i : Fin 3, ∑ j : Fin 3, m i j,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hm_nn i j, fun i j x hx => ?_⟩
    have hle : m i j ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, m i' j' :=
      (Finset.single_le_sum (fun j' _ => hm_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hm_nn i' j')
          (Finset.mem_univ i))
    exact ⟨(hm_le i j x hx).1.trans hle, (hm_le i j x hx).2.trans hle⟩
  obtain ⟨MA, hMA_nn, hMA_le⟩ := hMA
  -- Pointwise 0th/1st/2nd derivative bounds on wkbMode w_n for Zone B
  choose Bn EBn hBn_nn hBn using fun n : ℕ =>
    wkbMode_deriv2_uniform_bound L x₀ ξ ρ₀ (wkbSeq A p₀ ξ ρ₀ n)
  set DB : ℕ := (Finset.range (K + 1)).sup EBn
  set Bsum : ℝ := ∑ n ∈ Finset.range (K + 1), Bn n
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun n _ => hBn_nn n
  obtain ⟨CE_B, hCE_B_nn, hCE_B⟩ := exp_poly_bound hρ₀ DB
  obtain ⟨CS_B, hCS_B_nn, hCS_B⟩ := exp_superpoly_bound (by positivity : 0 < ρ₀ / 2)
    (by positivity : 0 < r₀ / 2) (K + 1)
  set C_A : ℝ := CA * CE_A
  set C_B : ℝ := 14 * MA * Mη * Bsum * CE_B * CS_B
  set C_all : ℝ := max C_A C_B
  have hC_all_nn : 0 ≤ C_all := le_trans (by positivity : 0 ≤ C_A) (le_max_left _ _)
  refine ⟨C_all ^ 2 / (ρ₀ / 2), by positivity, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  have hs_box0' : s / 2 < L / 2 - |x₀ 0| := by linarith
  have hs_box1' : s / 2 < L / 2 - |x₀ 1| := by linarith
  let v := wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s
  have hv_sm : ContDiff ℝ 2 v := (contDiff_wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp ((hA i j).of_le (by simp))
  have hdiv_cont : Continuous (divAnisoOpND b3 (anisoRealToC A) v) := by
    unfold divAnisoOpND
    have hterm : ∀ i : Fin 3, Continuous (dirDeriv b3 i fun y => ∑ j : Fin 3,
        anisoRealToC A y i j * dirDeriv b3 j v y) := fun i =>
      continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul (contDiff_dirDeriv b3 j hv_sm))
    fun_prop
  have hf_cont : Continuous (fun x : R3 => ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2) :=
    hdiv_cont.norm.pow 2
  have hf_supp : ∀ x : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
      ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 = 0 := fun x hx =>
    wkbQuasimode_norm_supp_closure hs hf_cont (fun z hz => by
      have hev : v =ᶠ[𝓝 z] (fun _ => 0) := by
        have hopen : IsOpen {w : R3 | (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 w - x₀)‖} :=
          isOpen_lt continuous_const (((contDiff_proj2.continuous.sub continuous_const).const_smul
            s⁻¹).norm)
        filter_upwards [hopen.mem_nhds hz] with w hw
        unfold v wkbQuasimode wkbMode
        have hs0 : ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
            (Complex.exp (wkbPhase L x₀ ξ ρ₀ s w) *
              (wkbSeq A p₀ ξ ρ₀ n).eval (s⁻¹ • (proj2 w - x₀)) ((s ^ 2)⁻¹ * (w 2 + L / 2))) = 0 :=
          Finset.sum_eq_zero fun n _ => by
            rw [(wkbSeq A p₀ ξ ρ₀ n).eval_zero_of_norm_ge hw.le, mul_zero, mul_zero]
        rw [hs0, mul_zero]
      rw [divAnisoOpND_eq_of_eventuallyEq _ hev, divAnisoOpND_zero, norm_zero,
        zero_pow (by norm_num)])
      x hx
  -- Pointwise residual bound on all of boxSetND b3 L
  have hpt_res : ∀ x ∈ boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ≤
        C_all * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 4) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := by
    intro x hx
    have hx2_pos : 0 < x 2 + L / 2 := by
      have h2 := hx 2
      have hi : ⟪b3 2, x⟫ = x 2 := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at h2; linarith [h2.1]
    set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
    have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2_pos.le
    by_cases hy : ‖s⁻¹ • (proj2 x - x₀)‖ ≤ 1 / 2
    · by_cases hxr : x 2 + L / 2 ≤ r₀
      · have hx_ball : x ∈ Metric.ball p₀ r_g := by
          rw [Metric.mem_ball, dist_eq_norm, ← pt3_proj2 x]
          have h1 := norm_pt3_sub_le (proj2 x) x₀ (x 2) (-L / 2)
          have h2 : ‖proj2 x - x₀‖ ≤ s / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div,
              div_le_iff₀ hs] at hy
            linarith
          have h3 : |x 2 - -L / 2| = x 2 + L / 2 := by
            rw [show x 2 - -L / 2 = x 2 + L / 2 by ring, abs_of_pos hx2_pos]
          linarith
        have hx_cl : x ∈ Metric.closedBall p₀ (2 + r₀) := by
          rw [Metric.mem_closedBall, dist_eq_norm, ← pt3_proj2 x]
          have h1 := norm_pt3_sub_le (proj2 x) x₀ (x 2) (-L / 2)
          have h2 : ‖proj2 x - x₀‖ ≤ s / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div,
              div_le_iff₀ hs] at hy
            linarith
          have h3 : |x 2 - -L / 2| = x 2 + L / 2 := by
            rw [show x 2 - -L / 2 = x 2 + L / 2 by ring, abs_of_pos hx2_pos]
          linarith
        by_cases hzone : x 2 + L / 2 < r₀ / 2
        · -- Zone A: η ≡ 1 near x, exact WKB cancellation!
          let uK : R3 → ℂ := fun z => ∑ n ∈ Finset.range (K + 1),
            ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) z
          have hev : v =ᶠ[𝓝 x] uK := by
            have hopen : IsOpen {z : R3 | |z 2 + L / 2| < r₀ / 2} :=
              isOpen_lt ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add
                continuous_const).abs continuous_const
            have hx_in : x ∈ {z : R3 | |z 2 + L / 2| < r₀ / 2} := by
              change |x 2 + L / 2| < r₀ / 2; rwa [abs_of_pos hx2_pos]
            filter_upwards [hopen.mem_nhds hx_in] with z hz
            have hone : etaBump r₀ hr₀ (z 2 + L / 2) = 1 :=
              (etaBump r₀ hr₀).one_of_mem_closedBall (by
                simpa [etaBump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
                  le_of_lt hz)
            unfold v wkbQuasimode uK; rw [hone, Complex.ofReal_one, one_mul]
          rw [divAnisoOpND_eq_of_eventuallyEq _ hev,
            divAnisoOpND_finset_sum_const_mul _ (fun i j => (hAc i j).of_le (by norm_num)) _ _
              (fun n _ => (contDiff_wkbMode ..).of_le (by simp))]
          set y : R2 := s⁻¹ • (proj2 x - x₀)
          set E : ℂ := Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)
          -- Multiply by s⁴ and subtract the zero total ODE sum
          have hode_zero : E * ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
              (((A p₀ 2 2 : ℝ) : ℂ) *
                  ((wkbSeq A p₀ ξ ρ₀ n).derivT.derivT.sub
                    ((wkbSeq A p₀ ξ ρ₀ n).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
                ∑ r ∈ Finset.Icc 1 (K - n), ((s ^ r : ℝ) : ℂ) *
                  (wkbOpTerm A p₀ ξ ρ₀ r (wkbSeq A p₀ ξ ρ₀ n)).eval y t) = 0 := by
            have hrew := wkb_double_sum_reindex K (s : ℂ)
              (fun n => ((A p₀ 2 2 : ℝ) : ℂ) *
                ((wkbSeq A p₀ ξ ρ₀ n).derivT.derivT.sub
                  ((wkbSeq A p₀ ξ ρ₀ n).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t)
              (fun n r => (wkbOpTerm A p₀ ξ ρ₀ r (wkbSeq A p₀ ξ ρ₀ n)).eval y t)
            simp only [Complex.ofReal_pow] at hrew ⊢
            rw [hrew]
            have hzsum : ∑ m ∈ Finset.range (K + 1), (s : ℂ) ^ m *
                (((A p₀ 2 2 : ℝ) : ℂ) *
                    ((wkbSeq A p₀ ξ ρ₀ m).derivT.derivT.sub
                      ((wkbSeq A p₀ ξ ρ₀ m).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
                  ∑ j ∈ Finset.range m,
                    (wkbOpTerm A p₀ ξ ρ₀ (m - j) (wkbSeq A p₀ ξ ρ₀ j)).eval y t) = 0 := by
              refine Finset.sum_eq_zero fun m _ => ?_
              cases m with
              | zero =>
                rw [Finset.range_zero, Finset.sum_empty, add_zero, wkbSeq_zero_ode, mul_zero,
                  mul_zero]
              | succ m' =>
                rw [wkbSeq_succ_ode hρ₀ hA22 m' y t, mul_zero]
            rw [hzsum, mul_zero]
          have hs4_pos : 0 < s ^ 4 := pow_pos hs 4
          let rhsT : ℕ → ℂ := fun n =>
            ((A p₀ 2 2 : ℝ) : ℂ) *
              ((wkbSeq A p₀ ξ ρ₀ n).derivT.derivT.sub
                ((wkbSeq A p₀ ξ ρ₀ n).derivT.smul ((2 * ρ₀ : ℝ) : ℂ))).eval y t +
            ∑ r ∈ Finset.Icc 1 (K - n), ((s ^ r : ℝ) : ℂ) *
              (wkbOpTerm A p₀ ξ ρ₀ r (wkbSeq A p₀ ξ ρ₀ n)).eval y t
          have hmul_le : s ^ 4 * ‖∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
                divAnisoOpND b3 (anisoRealToC A)
                  (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x‖ ≤
              CA * Real.exp (-ρ₀ * t) * s ^ (K + 1) * (1 + t) ^ DA := by
            rw [← abs_of_pos hs4_pos, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
              ← sub_zero (_ * _), ← hode_zero, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ n ∈ Finset.range (K + 1),
                    CA_n n * Real.exp (-ρ₀ * t) * s ^ (K + 1) * (1 + t) ^ DA := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
                  have hfac : ((s ^ 4 : ℝ) : ℂ) * (((s ^ n : ℝ) : ℂ) *
                        divAnisoOpND b3 (anisoRealToC A)
                          (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x) -
                      E * (((s ^ n : ℝ) : ℂ) * rhsT n) =
                      ((s ^ n : ℝ) : ℂ) * (((s ^ 4 : ℝ) : ℂ) *
                        divAnisoOpND b3 (anisoRealToC A)
                          (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x - E * rhsT n) := by ring
                  change ‖((s ^ 4 : ℝ) : ℂ) * (((s ^ n : ℝ) : ℂ) *
                        divAnisoOpND b3 (anisoRealToC A)
                          (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x) -
                      E * (((s ^ n : ℝ) : ℂ) * rhsT n)‖ ≤ _
                  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
                  have htay := hCA_n n s hs hs1 x hx_ball hy
                    (by rw [abs_of_pos hx2_pos]; exact hxr)
                  rw [abs_of_nonneg ht_nn] at htay
                  have hpow_s : s ^ n * s ^ (K - n + 1) = s ^ (K + 1) := by
                    rw [← pow_add]; congr 1; omega
                  have hpow_t : (1 + t) ^ DA_n n ≤ (1 + t) ^ DA :=
                    pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := DA_n) hn)
                  calc s ^ n * ‖((s ^ 4 : ℝ) : ℂ) *
                          divAnisoOpND b3 (anisoRealToC A)
                            (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x - E * rhsT n‖
                      ≤ s ^ n * (CA_n n * Real.exp (-ρ₀ * t) * s ^ (K - n + 1) *
                          (1 + t) ^ DA_n n) :=
                        mul_le_mul_of_nonneg_left htay (pow_nonneg hs.le n)
                    _ = CA_n n * Real.exp (-ρ₀ * t) * (s ^ n * s ^ (K - n + 1)) *
                          (1 + t) ^ DA_n n := by ring
                    _ = CA_n n * Real.exp (-ρ₀ * t) * s ^ (K + 1) * (1 + t) ^ DA_n n := by
                        rw [hpow_s]
                    _ ≤ CA_n n * Real.exp (-ρ₀ * t) * s ^ (K + 1) * (1 + t) ^ DA :=
                        mul_le_mul_of_nonneg_left hpow_t (by have := hCA_n_nn n; positivity)
              _ = CA * Real.exp (-ρ₀ * t) * s ^ (K + 1) * (1 + t) ^ DA := by
                  simp only [CA, Finset.sum_mul]
          have hdiv_le : ‖∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
                divAnisoOpND b3 (anisoRealToC A)
                  (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x‖ ≤
              C_A * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 2) * t) := by
            set S : ℂ := ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
              divAnisoOpND b3 (anisoRealToC A) (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x
            have h1 : s ^ 4 * ‖S‖ ≤ C_A * s ^ (K + 1) * Real.exp (-(ρ₀ / 2) * t) := by
              calc s ^ 4 * ‖S‖
                  ≤ CA * s ^ (K + 1) * ((1 + t) ^ DA * Real.exp (-ρ₀ * t)) := by linarith
                _ ≤ CA * s ^ (K + 1) * (CE_A * Real.exp (-(ρ₀ / 2) * t)) :=
                    mul_le_mul_of_nonneg_left (hCE_A t ht_nn) (by positivity)
                _ = C_A * s ^ (K + 1) * Real.exp (-(ρ₀ / 2) * t) := by dsimp [C_A]; ring
            rw [show C_A * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 2) * t) =
              (C_A * s ^ (K + 1) * Real.exp (-(ρ₀ / 2) * t)) / s ^ 4 by ring,
              le_div_iff₀ hs4_pos, mul_comm]
            exact h1
          have hexp_mono : Real.exp (-(ρ₀ / 2) * t) ≤ Real.exp (-(ρ₀ / 4) * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc _ ≤ C_A * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 2) * t) := hdiv_le
            _ ≤ C_all * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 4) * t) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C_A C_B) (by positivity))
                  hexp_mono (Real.exp_pos _).le (by positivity)
        · -- Zone B: r₀/2 ≤ x₂ + L/2 ≤ r₀, super-polynomial decay kills s⁻⁴!
          have ht_big : (r₀ / 2) / s ^ 2 ≤ t := by
            have hge : r₀ / 2 ≤ x 2 + L / 2 := le_of_not_gt hzone
            dsimp [t]; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hge (by positivity)
          rw [divAnisoOpND_bdryNormal_eq (fun i j => (hA i j).of_le (by simp)) hBNG hv_sm hx_ball]
          let ηC : R3 → ℂ := fun z => ((etaBump r₀ hr₀ (z 2 + L / 2) : ℝ) : ℂ)
          let uK : R3 → ℂ := fun z => ∑ n ∈ Finset.range (K + 1),
            ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) z
          have hη_sm : ContDiff ℝ 2 ηC :=
            (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞)).comp
              ((etaBump r₀ hr₀).contDiff.comp
                ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add
                  contDiff_const))).of_le (by simp)
          have huK_sm : ContDiff ℝ 2 uK := ContDiff.sum fun n _ =>
            contDiff_const.mul ((contDiff_wkbMode ..).of_le (by simp))
          have hv_eq : v = fun z => ηC z * uK z := rfl
          set W : ℝ := Bsum * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ DB
          have hW_nn : 0 ≤ W := by positivity
          have huK0 : ‖uK x‖ ≤ W := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ n ∈ Finset.range (K + 1),
                    Bn n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ DB := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
                  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
                  have hEB : (1 + t) ^ EBn n ≤ (1 + t) ^ DB :=
                    pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := EBn) hn)
                  have h1 := mul_le_mul hsn (hBn n s hs hs1 x hx2_pos.le).1
                    (norm_nonneg _) zero_le_one
                  rw [one_mul] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left hEB
                    (by have := hBn_nn n; positivity))
              _ = W := by simp only [W, Bsum, Finset.sum_mul]
          have hduK : ∀ j : Fin 3, ‖dirDeriv b3 j uK x‖ ≤ W := fun j => by
            rw [dirDeriv_sum_finset _ j _ fun n _ =>
              ((contDiff_wkbMode ..).differentiable (by norm_num) x).const_mul _]
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ n ∈ Finset.range (K + 1),
                    Bn n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ DB := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rw [dirDeriv_const_mul j _ ((contDiff_wkbMode ..).differentiable (by norm_num) x),
                    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
                  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
                  have hEB : (1 + t) ^ EBn n ≤ (1 + t) ^ DB :=
                    pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := EBn) hn)
                  have h1 := mul_le_mul hsn ((hBn n s hs hs1 x hx2_pos.le).2.1 j)
                    (norm_nonneg _) zero_le_one
                  rw [one_mul] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left hEB
                    (by have := hBn_nn n; positivity))
              _ = W := by simp only [W, Bsum, Finset.sum_mul]
          have hd22uK : ‖dirDeriv b3 2 (dirDeriv b3 2 uK) x‖ ≤ W := by
            have hf2 : dirDeriv b3 2 uK = fun z => ∑ n ∈ Finset.range (K + 1),
                ((s ^ n : ℝ) : ℂ) * dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) z :=
              funext fun z => by
                rw [dirDeriv_sum_finset _ 2 _ fun n _ =>
                  ((contDiff_wkbMode ..).differentiable (by norm_num) z).const_mul _]
                exact Finset.sum_congr rfl fun n _ =>
                  dirDeriv_const_mul 2 _ ((contDiff_wkbMode ..).differentiable (by norm_num) z)
            rw [hf2, dirDeriv_sum_finset _ 2 _ fun n _ =>
              ((contDiff_dirDeriv b3 2 ((contDiff_wkbMode ..).of_le (by simp))).differentiable
                one_ne_zero x).const_mul _]
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ n ∈ Finset.range (K + 1),
                    Bn n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ DB := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rw [dirDeriv_const_mul 2 _ ((contDiff_dirDeriv b3 2
                      ((contDiff_wkbMode ..).of_le (by simp))).differentiable one_ne_zero x),
                    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
                  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
                  have hEB : (1 + t) ^ EBn n ≤ (1 + t) ^ DB :=
                    pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := EBn) hn)
                  have h1 := mul_le_mul hsn (hBn n s hs hs1 x hx2_pos.le).2.2.1
                    (norm_nonneg _) zero_le_one
                  rw [one_mul] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left hEB
                    (by have := hBn_nn n; positivity))
              _ = W := by simp only [W, Bsum, Finset.sum_mul]
          have hdαβuK : ∀ α β : Fin 2,
              ‖dirDeriv b3 α.castSucc (dirDeriv b3 β.castSucc uK) x‖ ≤ W := fun α β => by
            have hfβ : dirDeriv b3 β.castSucc uK = fun z => ∑ n ∈ Finset.range (K + 1),
                ((s ^ n : ℝ) : ℂ) *
                  dirDeriv b3 β.castSucc (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) z :=
              funext fun z => by
                rw [dirDeriv_sum_finset _ β.castSucc _ fun n _ =>
                  ((contDiff_wkbMode ..).differentiable (by norm_num) z).const_mul _]
                exact Finset.sum_congr rfl fun n _ =>
                  dirDeriv_const_mul β.castSucc _ ((contDiff_wkbMode ..).differentiable
                    (by norm_num) z)
            rw [hfβ, dirDeriv_sum_finset _ α.castSucc _ fun n _ =>
              ((contDiff_dirDeriv b3 β.castSucc
                ((contDiff_wkbMode ..).of_le (by simp))).differentiable one_ne_zero x).const_mul _]
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ n ∈ Finset.range (K + 1),
                    Bn n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ DB := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rw [dirDeriv_const_mul α.castSucc _ ((contDiff_dirDeriv b3 β.castSucc
                      ((contDiff_wkbMode ..).of_le (by simp))).differentiable one_ne_zero x),
                    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
                  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
                  have hEB : (1 + t) ^ EBn n ≤ (1 + t) ^ DB :=
                    pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := EBn) hn)
                  have h1 := mul_le_mul hsn ((hBn n s hs hs1 x hx2_pos.le).2.2.2 α β)
                    (norm_nonneg _) zero_le_one
                  rw [one_mul] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left hEB
                    (by have := hBn_nn n; positivity))
              _ = W := by simp only [W, Bsum, Finset.sum_mul]
          -- Bounds on derivatives of v = ηC * uK
          have hη0 : ‖ηC x‖ ≤ Mη := by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).1
          obtain ⟨hη_tan, hη_d1, hη_d2⟩ := dirDeriv_etaC L r₀ hr₀ x
          have hη1 : ‖dirDeriv b3 2 ηC x‖ ≤ Mη := by
            rw [hη_d1, Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).2.1
          have hη2 : ‖dirDeriv b3 2 (dirDeriv b3 2 ηC) x‖ ≤ Mη := by
            rw [hη_d2, Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).2.2
          have hdv2 : ‖dirDeriv b3 2 v x‖ ≤ 2 * Mη * W := by
            rw [hv_eq, dirDeriv_mul b3 2 (hη_sm.differentiable (by norm_num) x)
              (huK_sm.differentiable (by norm_num) x)]
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
            have h1 := mul_le_mul hη1 huK0 (norm_nonneg _) hMη_nn
            have h2 := mul_le_mul hη0 (hduK 2) (norm_nonneg _) hMη_nn
            linarith
          have hdv22 : ‖dirDeriv b3 2 (dirDeriv b3 2 v) x‖ ≤ 4 * Mη * W := by
            have hfn2 : dirDeriv b3 2 v = fun z =>
                dirDeriv b3 2 ηC z * uK z + ηC z * dirDeriv b3 2 uK z := funext fun z =>
              dirDeriv_mul b3 2 (hη_sm.differentiable (by norm_num) z)
                (huK_sm.differentiable (by norm_num) z)
            rw [hfn2]
            have hd_a : DifferentiableAt ℝ (fun z => dirDeriv b3 2 ηC z * uK z) x :=
              ((contDiff_dirDeriv b3 2 hη_sm).differentiable one_ne_zero x).mul
                (huK_sm.differentiable (by norm_num) x)
            have hd_b : DifferentiableAt ℝ (fun z => ηC z * dirDeriv b3 2 uK z) x :=
              (hη_sm.differentiable (by norm_num) x).mul
                ((contDiff_dirDeriv b3 2 huK_sm).differentiable one_ne_zero x)
            have hadd : dirDeriv b3 2 (fun z =>
                dirDeriv b3 2 ηC z * uK z + ηC z * dirDeriv b3 2 uK z) x =
                dirDeriv b3 2 (fun z => dirDeriv b3 2 ηC z * uK z) x +
                dirDeriv b3 2 (fun z => ηC z * dirDeriv b3 2 uK z) x := by
              have hfd := (hd_a.hasFDerivAt.fun_add hd_b.hasFDerivAt).fderiv
              exact congrArg (fun L : R3 →L[ℝ] ℂ => L (b3 2)) hfd
            rw [hadd, dirDeriv_mul b3 2 ((contDiff_dirDeriv b3 2 hη_sm).differentiable
                one_ne_zero x) (huK_sm.differentiable (by norm_num) x),
              dirDeriv_mul b3 2 (hη_sm.differentiable (by norm_num) x)
                ((contDiff_dirDeriv b3 2 huK_sm).differentiable one_ne_zero x)]
            refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
              |>.trans ?_
            simp only [norm_mul]
            have t1 := mul_le_mul hη2 huK0 (norm_nonneg _) hMη_nn
            have t2 := mul_le_mul hη1 (hduK 2) (norm_nonneg _) hMη_nn
            have t3 := mul_le_mul hη0 hd22uK (norm_nonneg _) hMη_nn
            linarith
          have hdv_tan : ∀ β : Fin 2, ‖dirDeriv b3 β.castSucc v x‖ ≤ Mη * W := fun β => by
            rw [hv_eq, dirDeriv_mul b3 β.castSucc (hη_sm.differentiable (by norm_num) x)
              (huK_sm.differentiable (by norm_num) x), hη_tan β, zero_mul, zero_add, norm_mul]
            exact mul_le_mul hη0 (hduK β.castSucc) (norm_nonneg _) hMη_nn
          have hdv_tan2 : ∀ α β : Fin 2,
              ‖dirDeriv b3 α.castSucc (dirDeriv b3 β.castSucc v) x‖ ≤ Mη * W := fun α β => by
            have hfβ : dirDeriv b3 β.castSucc v = fun z => ηC z * dirDeriv b3 β.castSucc uK z :=
              funext fun z => by
                rw [hv_eq, dirDeriv_mul b3 β.castSucc (hη_sm.differentiable (by norm_num) z)
                  (huK_sm.differentiable (by norm_num) z), (dirDeriv_etaC L r₀ hr₀ z).1 β,
                  zero_mul, zero_add]
            rw [hfβ, dirDeriv_mul b3 α.castSucc (hη_sm.differentiable (by norm_num) x)
              ((contDiff_dirDeriv b3 β.castSucc huK_sm).differentiable one_ne_zero x),
              hη_tan α, zero_mul, zero_add, norm_mul]
            exact mul_le_mul hη0 (hdαβuK α β) (norm_nonneg _) hMη_nn
          have hterm1 : ‖((iterDirDerivR 2 1 (fun y => A y 2 2) x : ℝ) : ℂ) *
              dirDeriv b3 2 v x‖ ≤ MA * (2 * Mη * W) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hMA_le 2 2 x hx_cl).2 hdv2 (norm_nonneg _) hMA_nn
          have hterm2 : ‖((A x 2 2 : ℝ) : ℂ) *
              dirDeriv b3 2 (dirDeriv b3 2 v) x‖ ≤ MA * (4 * Mη * W) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hMA_le 2 2 x hx_cl).1 hdv22 (norm_nonneg _) hMA_nn
          have hterm3 : ∀ α β : Fin 2,
              ‖((iterDirDerivR α.castSucc 1 (fun y => A y α.castSucc β.castSucc) x : ℝ) : ℂ) *
                dirDeriv b3 β.castSucc v x +
              ((A x α.castSucc β.castSucc : ℝ) : ℂ) *
                dirDeriv b3 α.castSucc (dirDeriv b3 β.castSucc v) x‖ ≤
              MA * (Mη * W) + MA * (Mη * W) := fun α β => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hMA_le α.castSucc β.castSucc x hx_cl).2 (hdv_tan β)
                (norm_nonneg _) hMA_nn
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hMA_le α.castSucc β.castSucc x hx_cl).1 (hdv_tan2 α β)
                (norm_nonneg _) hMA_nn
          calc _ ≤ 14 * MA * Mη * W := by
                refine (norm_add_le _ _).trans
                  (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
                    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ =>
                        hterm3 α β)))) |>.trans ?_
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast; linarith
            _ = 14 * MA * Mη * (Bsum * (s ^ 4)⁻¹ * ((1 + t) ^ DB * Real.exp (-ρ₀ * t))) := by
                dsimp [W]; ring
            _ ≤ 14 * MA * Mη * (Bsum * (s ^ 4)⁻¹ * (CE_B * Real.exp (-(ρ₀ / 2) * t))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCE_B t ht_nn)
                  (by positivity)) (by positivity)
            _ ≤ 14 * MA * Mη * (Bsum * (s ^ 4)⁻¹ *
                  (CE_B * (CS_B * s ^ (K + 1) * Real.exp (-(ρ₀ / 2 / 2) * t)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hCS_B s hs hs1 t ht_big) hCE_B_nn)
                  (by positivity)) (by positivity)
            _ = C_B * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 4) * t) := by
                dsimp [C_B]
                have hr4 : -(ρ₀ / 2 / 2) * t = -(ρ₀ / 4) * t := by ring
                rw [hr4]; ring
            _ ≤ C_all * (s ^ (K + 1) / s ^ 4) * Real.exp (-(ρ₀ / 4) * t) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_A C_B)
                  (by positivity)) (Real.exp_pos _).le
      · -- x 2 + L / 2 > r₀: η ≡ 0 on a neighborhood!
        have hgt : r₀ < x 2 + L / 2 := lt_of_not_ge hxr
        have hev : v =ᶠ[𝓝 x] (fun _ => 0) := by
          have hopen : IsOpen {z : R3 | r₀ < z 2 + L / 2} :=
            isOpen_lt continuous_const
              ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)
          filter_upwards [hopen.mem_nhds hgt] with z hz
          have h0 : etaBump r₀ hr₀ (z 2 + L / 2) = 0 :=
            (etaBump r₀ hr₀).zero_of_le_dist (by
              simp only [etaBump, dist_zero_right, Real.norm_eq_abs]
              exact le_trans hz.le (le_abs_self _))
          unfold v wkbQuasimode; rw [h0, Complex.ofReal_zero, zero_mul]
        rw [divAnisoOpND_eq_of_eventuallyEq _ hev, divAnisoOpND_zero, norm_zero]
        positivity
    · have h0 := hf_supp x (le_of_not_ge hy)
      have hn0 : ‖divAnisoOpND b3 (anisoRealToC A) v x‖ = 0 := sq_eq_zero_iff.mp h0
      rw [hn0]; positivity
  -- Square hpt_res and integrate via boxSetND_parab_integral_bound!
  have hf_le : ∀ x ∈ boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 ≤
        (C_all ^ 2 * (s ^ (K + 1) / s ^ 4) ^ 2) *
          Real.exp (-(ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := fun x hx => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt_res x hx) 2
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  have hbd := boxSetND_parab_integral_bound hL hs (by positivity : 0 < ρ₀ / 2)
    (by positivity) hs_box0' hs_box1' hf_cont (fun _ => sq_nonneg _) hf_supp hf_le
  refine hbd.trans_eq ?_
  have hs0 : s ≠ 0 := hs.ne'
  have hexp : s ^ (2 * (K + 1)) = s ^ (2 * (K - 1)) * s ^ 4 := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, ← pow_mul, ← pow_mul, show (K + 1) * 2 = 2 * (K + 1) by ring, hexp]
  field_simp [hs0]

end WkbQuasimode

/-! ## Section 4: Full infinite normal-jet boundary determination -/

section BdryJetDetermination

/-- `O(s)` uniqueness of limit as `s → 0⁺`: if `‖a - b‖ ≤ C * s` for all `s ∈ (0, s_max]`,
then `a = b`. -/
private lemma eq_of_norm_sub_le_mul_s {a b : ℂ} {s_max C : ℝ} (hs : 0 < s_max) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 < s → s ≤ s_max → ‖a - b‖ ≤ C * s) : a = b := by
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hne
  set s : ℝ := min s_max (‖a - b‖ / (2 * (C + 1)))
  have hs_pos : 0 < s := lt_min hs (by positivity)
  have hle := h s hs_pos (min_le_left _ _)
  have hs_le : s ≤ ‖a - b‖ / (2 * (C + 1)) := min_le_right _ _
  have hCs : C * s ≤ C * (‖a - b‖ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs_le hC
  have hlt : C * (‖a - b‖ / (2 * (C + 1))) < ‖a - b‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    nlinarith
  linarith

/-- Exact finite Laplace integral formula:
`∫_0^B (t^m / m!) exp(-c t) dt = c^{-(m+1)} - exp(-c B) ∑_{j=0}^m B^j / (j! c^{m+1-j})`. -/
private lemma laplace_interval_integral_eq {c : ℝ} (hc : 0 < c) (m : ℕ) (B : ℝ) :
    ∫ t in (0 : ℝ)..B, (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t) =
      (c ^ (m + 1))⁻¹ - Real.exp (-c * B) *
        ∑ j ∈ Finset.range (m + 1),
          B ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j)) := by
  let S : ℝ → ℝ := fun t =>
    ∑ j ∈ Finset.range (m + 1), t ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))
  let F : ℝ → ℝ := fun t => -Real.exp (-c * t) * S t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) B,
      HasDerivAt F ((t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t)) t := fun t _ => by
    have hE : HasDerivAt (fun τ : ℝ => -Real.exp (-c * τ)) (c * Real.exp (-c * t)) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -c * τ) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact (hlin.exp.neg).congr_deriv (by ring)
    have hS : HasDerivAt S
        (∑ j ∈ Finset.range (m + 1),
          (j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))) t := by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          HasDerivAt (fun τ : ℝ => τ ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j)))
            ((j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))) t := fun j _ =>
        (hasDerivAt_pow j t).div_const _
      simpa [S] using HasDerivAt.fun_sum hterm
    have hmul := hE.mul hS
    refine hmul.congr_deriv ?_
    have hS_diff : c * S t - ∑ j ∈ Finset.range (m + 1),
        (j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j)) =
        t ^ m / (Nat.factorial m : ℝ) := by
      have h1 : c * S t = (∑ k ∈ Finset.range m,
            t ^ k / ((Nat.factorial k : ℝ) * c ^ (m - k))) +
          t ^ m / (Nat.factorial m : ℝ) := by
        dsimp only [S]
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          have hexp : m + 1 - k = (m - k) + 1 := by omega
          rw [hexp, pow_succ]
          have hc0 : c ≠ 0 := hc.ne'
          have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hcp : c ^ (m - k) ≠ 0 := (pow_pos hc _).ne'
          field_simp [hc0, hfk, hcp]
        · have hexp : m + 1 - m = 1 := by omega
          rw [hexp, pow_one]
          have hc0 : c ≠ 0 := hc.ne'
          have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hc0, hfm]
      have h2 : ∑ j ∈ Finset.range (m + 1),
            (j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j)) =
          ∑ k ∈ Finset.range m, t ^ k / ((Nat.factorial k : ℝ) * c ^ (m - k)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : k + 1 - 1 = k := by omega
        have hsub2 : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, hsub2, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hcp : c ^ (m - k) ≠ 0 := (pow_pos hc _).ne'
        field_simp [hk1, hfk, hcp]
      rw [h1, h2]; ring
    calc c * Real.exp (-c * t) * S t + -Real.exp (-c * t) *
            ∑ j ∈ Finset.range (m + 1),
              (j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))
        = Real.exp (-c * t) * (c * S t - ∑ j ∈ Finset.range (m + 1),
            (j : ℝ) * t ^ (j - 1) / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))) := by ring
      _ = Real.exp (-c * t) * (t ^ m / (Nat.factorial m : ℝ)) := by rw [hS_diff]
      _ = (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t) := by ring
  have hcont : Continuous (fun t : ℝ => (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hF0 : F 0 = -(c ^ (m + 1))⁻¹ := by
    dsimp only [F, S]
    rw [mul_zero, Real.exp_zero, Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range m,
        (0 : ℝ) ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) * c ^ (m + 1 - (k + 1))) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), zero_div]
    rw [hzero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
      one_div]
    ring
  rw [hF0]; dsimp only [F, S]; ring

/-- Tail bound for the finite Laplace integral over `[0, L / s²]`: `O(s)` as `s → 0⁺`. -/
private lemma laplace_tail_bound {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      |(∫ t in (0 : ℝ)..(L / s ^ 2), (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t)) -
        (c ^ (m + 1))⁻¹| ≤ C * s := by
  obtain ⟨Cexp, hCexp_nn, hCexp⟩ := exp_poly_bound hc m
  obtain ⟨Csp, hCsp_nn, hCsp⟩ := exp_superpoly_bound (by positivity : 0 < c / 2) hL 1
  set Ksum : ℝ := ∑ j ∈ Finset.range (m + 1), ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))⁻¹
  have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨Ksum * Cexp * Csp, by positivity, fun s hs hs1 => ?_⟩
  rw [laplace_interval_integral_eq hc m (L / s ^ 2)]
  set B : ℝ := L / s ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hrew : (c ^ (m + 1))⁻¹ - Real.exp (-c * B) *
      (∑ j ∈ Finset.range (m + 1), B ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))) -
      (c ^ (m + 1))⁻¹ = -(Real.exp (-c * B) *
      ∑ j ∈ Finset.range (m + 1), B ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j))) := by ring
  rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun j _ => by positivity))]
  have hsum_le : ∑ j ∈ Finset.range (m + 1), B ^ j / ((Nat.factorial j : ℝ) * c ^ (m + 1 - j)) ≤
      Ksum * (1 + B) ^ m := by
    dsimp only [Ksum]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hBj : B ^ j ≤ (1 + B) ^ m :=
      (pow_le_pow_left₀ hB_nn (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hjm)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hBj (by positivity)
  have he1 : Real.exp (-(c / 2 / 2) * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc Real.exp (-c * B) * _
      ≤ Real.exp (-c * B) * (Ksum * (1 + B) ^ m) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = Ksum * ((1 + B) ^ m * Real.exp (-c * B)) := by ring
    _ ≤ Ksum * (Cexp * Real.exp (-(c / 2) * B)) :=
        mul_le_mul_of_nonneg_left (hCexp B hB_nn) hKsum_nn
    _ ≤ Ksum * (Cexp * (Csp * s ^ 1 * Real.exp (-(c / 2 / 2) * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCsp s hs hs1 B le_rfl) hCexp_nn)
          hKsum_nn
    _ ≤ Ksum * (Cexp * (Csp * s ^ 1 * 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he1 (by positivity)) hCexp_nn) hKsum_nn
    _ = Ksum * Cexp * Csp * s := by ring

/-- Exact model box integral for the parabolic-scaled leading WKB density. -/
private lemma wkb_model_integral_eq {L : ℝ} (hL : 0 < L) {x₀ : R2} {c : ℝ}
    (m : ℕ) {s : ℝ} (hs : 0 < s)
    (hs0 : s / 2 < L / 2 - |x₀ 0|) (hs1 : s / 2 < L / 2 - |x₀ 1|) :
    ∫ x in boxSetND b3 L,
        ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
          (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
          Real.exp (-c * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) =
      chiIntegral2D *
        ∫ t in (0 : ℝ)..(L / s ^ 2), (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t) := by
  have hcont : Continuous (fun x : R3 =>
      (s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
        (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
        Real.exp (-c * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) := by
    have hchi : Continuous (fun x : R3 => chiBump (s⁻¹ • (proj2 x - x₀))) :=
      chiBump.continuous.comp ((contDiff_proj2.continuous.sub continuous_const).const_smul s⁻¹)
    have hx2 : Continuous (fun x : R3 => x 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    fun_prop
  rw [integral_boxSetND_3D_eq_real hL hcont]
  let gZ : ℝ → ℝ := fun t => (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-c * t)
  have hpt : ∀ u₀ u₁ z : ℝ,
      (s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (pt3 (u₀ • e2 0 + u₁ • e2 1) z 2 + L / 2)) ^ m /
          (Nat.factorial m : ℝ)) *
        (chiBump (s⁻¹ • (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀))) ^ 2 *
        Real.exp (-c * ((s ^ 2)⁻¹ * (pt3 (u₀ • e2 0 + u₁ • e2 1) z 2 + L / 2))) =
      ((s ^ 4)⁻¹ * (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + (s⁻¹ * (u₁ - x₀ 1)) • e2 1)) ^ 2) *
        gZ ((s ^ 2)⁻¹ * z + (s ^ 2)⁻¹ * (L / 2)) := fun u₀ u₁ z => by
    have hpz : pt3 (u₀ • e2 0 + u₁ • e2 1) z 2 = z := by simp [pt3_apply_2]
    have hpy : s⁻¹ • (proj2 (pt3 (u₀ • e2 0 + u₁ • e2 1) z) - x₀) =
        (s⁻¹ * (u₀ - x₀ 0)) • e2 0 + (s⁻¹ * (u₁ - x₀ 1)) • e2 1 := by
      ext j
      fin_cases j <;> simp [proj2_apply_0, proj2_apply_1, pt3_apply_0, pt3_apply_1, e2,
        PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    rw [hpz, hpy]
    have hzrew : (s ^ 2)⁻¹ * (z + L / 2) = (s ^ 2)⁻¹ * z + (s ^ 2)⁻¹ * (L / 2) := by ring
    rw [hzrew]; dsimp only [gZ]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul]
  have hz_int : ∫ z in (-L / 2)..(L / 2), gZ ((s ^ 2)⁻¹ * z + (s ^ 2)⁻¹ * (L / 2)) =
      s ^ 2 * ∫ t in (0 : ℝ)..(L / s ^ 2), gZ t := by
    have hne : (s ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hs 2).ne'
    rw [intervalIntegral.integral_comp_mul_add gZ hne ((s ^ 2)⁻¹ * (L / 2))]
    rw [inv_inv, smul_eq_mul]
    have ha : (s ^ 2)⁻¹ * (-L / 2) + (s ^ 2)⁻¹ * (L / 2) = 0 := by ring
    have hb : (s ^ 2)⁻¹ * (L / 2) + (s ^ 2)⁻¹ * (L / 2) = L / s ^ 2 := by ring
    rw [ha, hb]
  rw [hz_int]
  -- Change variables u₁ ↦ y₁ = s⁻¹ * (u₁ - x₀ 1) and u₀ ↦ y₀ = s⁻¹ * (u₀ - x₀ 0)
  have hcut_eq : ∀ {a b : ℝ} {f : ℝ → ℝ}, Continuous f → a ≤ -1 / 2 → (1 / 2 : ℝ) ≤ b →
      (∀ t : ℝ, (1 / 2 : ℝ) ≤ |t| → f t = 0) →
      ∫ t in a..b, f t = ∫ t in (-1 / 2 : ℝ)..(1 / 2), f t := fun {a b f} hf ha hb h0 => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) a (-1 / 2))
      (hf.intervalIntegrable (μ := volume) (-1 / 2) b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
      (hf.intervalIntegrable (μ := volume) (1 / 2) b)
    have hleft : ∫ t in a..(-1 / 2 : ℝ), f t = 0 := by
      have hcongr : Set.EqOn f (fun _ => 0) (Set.uIcc a (-1 / 2)) := fun t ht => by
        rw [Set.uIcc_of_le ha] at ht
        exact h0 t (by linarith [neg_abs_le t, ht.2])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hright : ∫ t in (1 / 2 : ℝ)..b, f t = 0 := by
      have hcongr : Set.EqOn f (fun _ => 0) (Set.uIcc (1 / 2) b) := fun t ht => by
        rw [Set.uIcc_of_le hb] at ht
        exact h0 t (le_trans ht.1 (le_abs_self t))
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  have hchi_zero0 : ∀ y₀ y₁ : ℝ, (1 / 2 : ℝ) ≤ |y₀| →
      (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 = 0 := fun y₀ y₁ hy => by
    have hge : (1 / 2 : ℝ) ≤ ‖y₀ • e2 0 + y₁ • e2 1‖ := by
      have hle := PiLp.norm_apply_le (y₀ • e2 0 + y₁ • e2 1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, e2_apply_00, e2_apply_10,
        smul_eq_mul, Real.norm_eq_abs, mul_one, mul_zero, add_zero] at hle
      linarith
    rw [chiBump.zero_of_le_dist (by simpa [chiBump, dist_zero_right] using hge),
      zero_pow (by norm_num)]
  have hchi_zero1 : ∀ y₀ y₁ : ℝ, (1 / 2 : ℝ) ≤ |y₁| →
      (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2 = 0 := fun y₀ y₁ hy => by
    have hge : (1 / 2 : ℝ) ≤ ‖y₀ • e2 0 + y₁ • e2 1‖ := by
      have hle := PiLp.norm_apply_le (y₀ • e2 0 + y₁ • e2 1) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, e2_apply_01, e2_apply_11,
        smul_eq_mul, Real.norm_eq_abs, mul_one, mul_zero, zero_add] at hle
      linarith
    rw [chiBump.zero_of_le_dist (by simpa [chiBump, dist_zero_right] using hge),
      zero_pow (by norm_num)]
  have hu1_eq : ∀ u₀ : ℝ,
      (∫ u₁ in (-L / 2)..(L / 2),
          (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + (s⁻¹ * (u₁ - x₀ 1)) • e2 1)) ^ 2) =
        s * ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2),
          (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + y₁ • e2 1)) ^ 2 := fun u₀ => by
    have hsub : ∀ u₁ : ℝ, s⁻¹ * (u₁ - x₀ 1) = s⁻¹ * u₁ + (-(s⁻¹ * x₀ 1)) := fun _ => by ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_add
      (fun y₁ => (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + y₁ • e2 1)) ^ 2)
      (inv_ne_zero hs.ne') (-(s⁻¹ * x₀ 1)), inv_inv, smul_eq_mul]
    congr 1
    have hcont1 : Continuous (fun y₁ : ℝ =>
        (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + y₁ • e2 1)) ^ 2) :=
      (chiBump.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).pow 2
    have ha1 : s⁻¹ * (-L / 2) + -(s⁻¹ * x₀ 1) ≤ -1 / 2 := by
      have h1 : s⁻¹ * (-L / 2) + -(s⁻¹ * x₀ 1) = (-L / 2 - x₀ 1) / s := by ring
      rw [h1, div_le_iff₀ hs]; linarith [neg_abs_le (x₀ 1)]
    have hb1 : (1 / 2 : ℝ) ≤ s⁻¹ * (L / 2) + -(s⁻¹ * x₀ 1) := by
      have h1 : s⁻¹ * (L / 2) + -(s⁻¹ * x₀ 1) = (L / 2 - x₀ 1) / s := by ring
      rw [h1, le_div_iff₀ hs]; linarith [le_abs_self (x₀ 1)]
    exact hcut_eq hcont1 ha1 hb1 (fun y₁ hy₁ => hchi_zero1 _ y₁ hy₁)
  simp_rw [hu1_eq, intervalIntegral.integral_const_mul]
  have hu0_eq :
      (∫ u₀ in (-L / 2)..(L / 2),
          ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2),
            (chiBump ((s⁻¹ * (u₀ - x₀ 0)) • e2 0 + y₁ • e2 1)) ^ 2) =
        s * chiIntegral2D := by
    have hsub : ∀ u₀ : ℝ, s⁻¹ * (u₀ - x₀ 0) = s⁻¹ * u₀ + (-(s⁻¹ * x₀ 0)) := fun _ => by ring
    simp_rw [hsub]
    let H : ℝ → ℝ := fun y₀ =>
      ∫ y₁ in (-1 / 2 : ℝ)..(1 / 2), (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2
    change (∫ u₀ in (-L / 2)..(L / 2), H (s⁻¹ * u₀ + -(s⁻¹ * x₀ 0))) = s * chiIntegral2D
    rw [intervalIntegral.integral_comp_mul_add H (inv_ne_zero hs.ne') (-(s⁻¹ * x₀ 0)),
      inv_inv, smul_eq_mul]
    congr 1
    have hcont2 : Continuous (fun p : ℝ × ℝ => (chiBump (p.1 • e2 0 + p.2 • e2 1)) ^ 2) :=
      (chiBump.continuous.comp (by fun_prop)).pow 2
    have hH_cont : Continuous H :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 _ _
    have ha0 : s⁻¹ * (-L / 2) + -(s⁻¹ * x₀ 0) ≤ -1 / 2 := by
      have h1 : s⁻¹ * (-L / 2) + -(s⁻¹ * x₀ 0) = (-L / 2 - x₀ 0) / s := by ring
      rw [h1, div_le_iff₀ hs]; linarith [neg_abs_le (x₀ 0)]
    have hb0 : (1 / 2 : ℝ) ≤ s⁻¹ * (L / 2) + -(s⁻¹ * x₀ 0) := by
      have h1 : s⁻¹ * (L / 2) + -(s⁻¹ * x₀ 0) = (L / 2 - x₀ 0) / s := by ring
      rw [h1, le_div_iff₀ hs]; linarith [le_abs_self (x₀ 0)]
    exact hcut_eq hH_cont ha0 hb0 (fun y₀ hy₀ => by
      dsimp only [H]
      have hcongr : Set.EqOn (fun y₁ : ℝ => (chiBump (y₀ • e2 0 + y₁ • e2 1)) ^ 2)
          (fun _ : ℝ => (0 : ℝ)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) :=
        fun y₁ _ => hchi_zero0 y₀ y₁ hy₀
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero])
  rw [hu0_eq]
  have hs0' : s ≠ 0 := hs.ne'
  field_simp [hs0']
  dsimp only [gZ]
  congr 1; exact intervalIntegral.integral_congr fun t _ => by rw [neg_mul]; ring

/-- 1D normal Taylor + tangential MVT bound for a smooth function `F` whose normal derivatives of
orders `k < m` vanish on the boundary disk `B(x₀, δ) × {z₀}`. -/
private lemma b_taylor_mvt_bound {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {x₀ : R2} {z₀ δ r₀ : ℝ} (hδ : 0 < δ) (_hr₀ : 0 < r₀) (m : ℕ)
    (hvan : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, iterDirDerivR 2 k F (pt3 x' z₀) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 → s / 2 < δ →
      ∀ x : R3, ‖s⁻¹ • (proj2 x - x₀)‖ ≤ 1 / 2 → 0 ≤ x 2 - z₀ → x 2 - z₀ ≤ r₀ →
        |F x - s ^ (2 * m) * (((s ^ 2)⁻¹ * (x 2 - z₀)) ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m F (pt3 x₀ z₀)| ≤
          C * s ^ (2 * m + 1) * (1 + (s ^ 2)⁻¹ * (x 2 - z₀)) ^ (m + 1) := by
  set p₀ : R3 := pt3 x₀ z₀
  set R : ℝ := δ + r₀
  have hFm1 : ContDiff ℝ (⊤ : ℕ∞) (iterDirDerivR 2 (m + 1) F) := contDiff_iterDirDerivR 2 (m + 1) hF
  have hFm : ContDiff ℝ (⊤ : ℕ∞) (iterDirDerivR 2 m F) := contDiff_iterDirDerivR 2 m hF
  obtain ⟨MT, hMT⟩ := (isCompact_closedBall p₀ R).exists_bound_of_continuousOn
    hFm1.continuous.continuousOn
  obtain ⟨ML, hML⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn
    (hFm.continuous_fderiv (by simp)).continuousOn
  set MT' : ℝ := max MT 0
  set ML' : ℝ := max ML 0
  have hMT_nn : 0 ≤ MT' := le_max_right _ _
  have hML_nn : 0 ≤ ML' := le_max_right _ _
  set C : ℝ := MT' + ML'
  refine ⟨C, by positivity, fun s hs hs1 hsδ x hy hx0 hxr => ?_⟩
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 - z₀)
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx0
  have hst : s ^ 2 * t = x 2 - z₀ := by
    dsimp only [t]; field_simp [(pow_pos hs 2).ne']
  set q : R3 := pt3 (proj2 x) z₀
  have hxq : q + (x 2 - z₀) • b3 2 = x := by
    ext j
    fin_cases j <;> simp [q, pt3_apply_0, pt3_apply_1, pt3_apply_2, proj2_apply_0,
      proj2_apply_1, b3, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  have hpx_dist : ‖proj2 x - x₀‖ ≤ s / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, div_le_iff₀ hs] at hy
    linarith
  have hpx_ball : proj2 x ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hqp_norm : ‖q - p₀‖ ≤ s / 2 := by
    have h1 := norm_pt3_sub_le (proj2 x) x₀ z₀ z₀
    rw [sub_self, abs_zero, add_zero] at h1
    exact h1.trans hpx_dist
  -- Step 1: 1D Taylor of order m along b3 2 from q to x = q + (x 2 - z₀) • b3 2
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have ht1d := taylor1D_abs_bound (f := fun τ : ℝ => F (q + τ • b3 2)) (hF.comp hline) m
    (h := x 2 - z₀) (M := MT') fun τ hτ => by
      rw [iteratedDeriv_comp_line 2 (m + 1) hF q τ]
      have hmem : q + τ • b3 2 ∈ Metric.closedBall p₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖q + τ • b3 2 - p₀‖ ≤ ‖q - p₀‖ + ‖τ • b3 2‖ := by
          simpa [add_sub_right_comm] using norm_add_le (q - p₀) (τ • b3 2)
        have hτb : ‖τ • b3 2‖ = |τ| := by
          rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
        rw [hτb] at htri
        have hτr : |τ| ≤ r₀ := hτ.trans (by rw [abs_of_nonneg hx0]; exact hxr)
        dsimp only [R]; linarith
      exact (by simpa [Real.norm_eq_abs] using hMT _ hmem : |_| ≤ MT).trans (le_max_left _ _)
  rw [hxq] at ht1d
  have hsum_eq : ∑ k ∈ Finset.range (m + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (x 2 - z₀) ^ k) *
        iteratedDeriv k (fun τ : ℝ => F (q + τ • b3 2)) 0 =
      ((Nat.factorial m : ℝ)⁻¹ * (x 2 - z₀) ^ m) * iterDirDerivR 2 m F q := by
    rw [Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range m,
        ((Nat.factorial k : ℝ)⁻¹ * (x 2 - z₀) ^ k) *
          iteratedDeriv k (fun τ : ℝ => F (q + τ • b3 2)) 0 = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [iteratedDeriv_comp_line 2 k hF q 0, zero_smul, add_zero,
          hvan (proj2 x) hpx_ball k (Finset.mem_range.mp hk), mul_zero]
    rw [hzero, zero_add, iteratedDeriv_comp_line 2 m hF q 0, zero_smul, add_zero]
  rw [hsum_eq] at ht1d
  -- Step 2: MVT on closedBall p₀ δ from p₀ to q
  have hmvt : |iterDirDerivR 2 m F q - iterDirDerivR 2 m F p₀| ≤ ML' * (s / 2) := by
    have hq_cl : q ∈ Metric.closedBall p₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hp_cl : p₀ ∈ Metric.closedBall p₀ δ := Metric.mem_closedBall_self hδ.le
    have h := (convex_closedBall p₀ δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hFm.differentiable (by simp) z)
      (fun z hz => (hML z hz).trans (le_max_left ML 0)) hp_cl hq_cl
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left hqp_norm hML_nn)
  -- Step 3: combine
  have hpow_eq : ((Nat.factorial m : ℝ)⁻¹ * (x 2 - z₀) ^ m) =
      s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) := by
    rw [← hst, mul_pow, ← pow_mul]; ring
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos m)
  have hpart1 : |F x - ((Nat.factorial m : ℝ)⁻¹ * (x 2 - z₀) ^ m) * iterDirDerivR 2 m F q| ≤
      MT' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
    have h1 : MT' * |x 2 - z₀| ^ (m + 1) / (Nat.factorial m : ℝ) ≤
        MT' * (s ^ (2 * (m + 1)) * t ^ (m + 1)) := by
      have hdiv := div_le_self
        (mul_nonneg hMT_nn (pow_nonneg (abs_nonneg (x 2 - z₀)) (m + 1))) hfac_ge1
      refine hdiv.trans_eq ?_
      rw [abs_of_nonneg hx0, ← hst, mul_pow, ← pow_mul]
    have hsp : s ^ (2 * (m + 1)) ≤ s ^ (2 * m + 1) :=
      pow_le_pow_of_le_one hs.le hs1 (by omega)
    have htp : t ^ (m + 1) ≤ (1 + t) ^ (m + 1) := pow_le_pow_left₀ ht_nn (by linarith) _
    calc _ ≤ MT' * |x 2 - z₀| ^ (m + 1) / (Nat.factorial m : ℝ) := ht1d
      _ ≤ MT' * (s ^ (2 * (m + 1)) * t ^ (m + 1)) := h1
      _ ≤ MT' * (s ^ (2 * m + 1) * (1 + t) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsp htp (pow_nonneg ht_nn _) (pow_nonneg hs.le _)) hMT_nn
      _ = MT' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by ring
  have hpart2 : |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
      (iterDirDerivR 2 m F q - iterDirDerivR 2 m F p₀)| ≤
      ML' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have htm : t ^ m / (Nat.factorial m : ℝ) ≤ (1 + t) ^ (m + 1) := by
      have h1 : t ^ m / (Nat.factorial m : ℝ) ≤ t ^ m :=
        div_le_self (pow_nonneg ht_nn _) hfac_ge1
      exact h1.trans ((pow_le_pow_left₀ ht_nn (by linarith) m).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ m)))
    calc s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            |iterDirDerivR 2 m F q - iterDirDerivR 2 m F p₀|
        ≤ s ^ (2 * m) * (1 + t) ^ (m + 1) * (ML' * s) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left htm (pow_nonneg hs.le _))
            (hmvt.trans (by nlinarith)) (abs_nonneg _) (by positivity)
      _ = ML' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by rw [pow_succ]; ring
  have htri : F x - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) * iterDirDerivR 2 m F p₀ =
      (F x - ((Nat.factorial m : ℝ)⁻¹ * (x 2 - z₀) ^ m) * iterDirDerivR 2 m F q) +
      s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
        (iterDirDerivR 2 m F q - iterDirDerivR 2 m F p₀) := by rw [hpow_eq]; ring
  rw [htri]
  calc _ ≤ |F x - ((Nat.factorial m : ℝ)⁻¹ * (x 2 - z₀) ^ m) * iterDirDerivR 2 m F q| +
          |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            (iterDirDerivR 2 m F q - iterDirDerivR 2 m F p₀)| := abs_add_le _ _
    _ ≤ MT' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) + ML' * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) :=
        add_le_add hpart1 hpart2
    _ = C * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by dsimp only [C]; ring

/-- Exact leading `O(s⁻²)` gradient vector of a WKB quasimode. -/
private def wkbLeadGrad (L : ℝ) (x₀ ξ : R2) (ρ₀ s : ℝ) (j : Fin 3) (x : R3) : ℂ :=
  let y := s⁻¹ • (proj2 x - x₀)
  let E := Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)
  match j with
  | 0 => Complex.I * (((s ^ 2)⁻¹ * ξ 0 : ℝ) : ℂ) * E * chiFun y
  | 1 => Complex.I * (((s ^ 2)⁻¹ * ξ 1 : ℝ) : ℂ) * E * chiFun y
  | 2 => -(((s ^ 2)⁻¹ * ρ₀ : ℝ) : ℂ) * E * chiFun y

/-- Pointwise gradient bound (`O(s⁻²)`) and leading-asymptotic error (`O(s⁻¹)` on
`0 < x₂ + L/2 < r₀/2`) for `wkbQuasimode`. -/
private lemma wkbQuasimode_deriv_lead_bound (A : AnisoMatR 3) {L : ℝ}
    {x₀ ξ : R2} {ρ₀ r₀ : ℝ} (hr₀ : 0 < r₀) (K : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ x : R3, 0 ≤ x 2 + L / 2 → ∀ j : Fin 3,
        ‖dirDeriv b3 j (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ≤
          C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D ∧
        (0 < x 2 + L / 2 → x 2 + L / 2 < r₀ / 2 →
          ‖dirDeriv b3 j (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) x -
              wkbLeadGrad L x₀ ξ ρ₀ s j x‖ ≤
            C * s⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
              (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  obtain ⟨Mη, hMη_nn, hMη⟩ := etaBump_deriv_bounds r₀ hr₀
  -- Mode-by-mode bounds
  have hmode : ∀ n : ℕ, ∃ (Cn : ℝ) (Dn : ℕ), 0 ≤ Cn ∧
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
        ‖wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) x‖ ≤
          Cn * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ Dn ∧
        ∀ j : Fin 3, ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x‖ ≤
          Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ Dn := fun n => by
    let wn := wkbSeq A p₀ ξ ρ₀ n
    obtain ⟨C0, hC0_nn, hC0⟩ := wn.exists_norm_eval_le
    obtain ⟨Ct, hCt_nn, hCt⟩ := wn.derivT.exists_norm_eval_le
    obtain ⟨Cy0, hCy0_nn, hCy0⟩ := (wn.derivY 0).exists_norm_eval_le
    obtain ⟨Cy1, hCy1_nn, hCy1⟩ := (wn.derivY 1).exists_norm_eval_le
    set Cn : ℝ := C0 + Ct + |ρ₀| * C0 + |ξ 0| * C0 + |ξ 1| * C0 + Cy0 + Cy1
    refine ⟨Cn, wn.deg, by positivity, fun s hs hs1 x hx2 => ?_⟩
    set y : R2 := s⁻¹ • (proj2 x - x₀)
    set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
    have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2
    have hE : ‖Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)‖ = Real.exp (-ρ₀ * t) := by
      rw [Complex.norm_exp]; congr 1
      simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
      dsimp [t]; ring
    have hsi : s⁻¹ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs) (by nlinarith)
    have h0_le : ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤ C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
      unfold wkbMode; rw [norm_mul, hE]
      have h := hC0 y t; rw [abs_of_nonneg ht_nn] at h
      calc _ ≤ Real.exp (-ρ₀ * t) * (C0 * (1 + t) ^ wn.deg) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = _ := by ring
    refine ⟨h0_le.trans (by
      have : C0 ≤ Cn := by
        dsimp [Cn]
        linarith [mul_nonneg (abs_nonneg ρ₀) hC0_nn, mul_nonneg (abs_nonneg (ξ 0)) hC0_nn,
          mul_nonneg (abs_nonneg (ξ 1)) hC0_nn]
      gcongr), fun j => ?_⟩
    match j with
    | 0 =>
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos hs), abs_inv, abs_of_pos hs]
      have hd0 : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 0) x‖ ≤
          Cy0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCy0 y t; rw [abs_of_nonneg ht_nn] at h; dsimp only [WkbPoly.derivY] at h
        exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
      have t1 : (s ^ 2)⁻¹ * |ξ 0| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (|ξ 0| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
        (mul_le_mul_of_nonneg_left h0_le (by positivity)).trans_eq (by ring)
      have t2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 0) x‖ ≤
          Cy0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
        (mul_le_mul hsi hd0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hle : |ξ 0| * C0 + Cy0 ≤ Cn := by
        dsimp [Cn]
        linarith [mul_nonneg (abs_nonneg ρ₀) hC0_nn, mul_nonneg (abs_nonneg (ξ 1)) hC0_nn]
      calc _ ≤ (|ξ 0| * C0 + Cy0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by linarith
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
    | 1 =>
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos hs), abs_inv, abs_of_pos hs]
      have hd1 : ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 1) x‖ ≤
          Cy1 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCy1 y t; rw [abs_of_nonneg ht_nn] at h; dsimp only [WkbPoly.derivY] at h
        exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
      have t1 : (s ^ 2)⁻¹ * |ξ 1| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (|ξ 1| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
        (mul_le_mul_of_nonneg_left h0_le (by positivity)).trans_eq (by ring)
      have t2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (wn.derivY 1) x‖ ≤
          Cy1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
        (mul_le_mul hsi hd1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hle : |ξ 1| * C0 + Cy1 ≤ Cn := by
        dsimp [Cn]
        linarith [mul_nonneg (abs_nonneg ρ₀) hC0_nn, mul_nonneg (abs_nonneg (ξ 0)) hC0_nn]
      calc _ ≤ (|ξ 1| * C0 + Cy1) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by linarith
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
    | 2 =>
      rw [dirDeriv_wkbMode_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (sq_pos_of_pos hs)]
      have hdt : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x‖ ≤
          Ct * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        unfold wkbMode; rw [norm_mul, hE]
        have h := hCt y t; rw [abs_of_nonneg ht_nn] at h; dsimp only [WkbPoly.derivT] at h
        exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
      have hsub : ‖wkbMode L x₀ ξ ρ₀ s wn.derivT x -
            ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
          (Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : |ρ₀| * ‖wkbMode L x₀ ξ ρ₀ s wn x‖ ≤
            |ρ₀| * C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg :=
          (mul_le_mul_of_nonneg_left h0_le (abs_nonneg ρ₀)).trans_eq (by ring)
        linarith
      have hle : Ct + |ρ₀| * C0 ≤ Cn := by
        dsimp [Cn]
        linarith [mul_nonneg (abs_nonneg (ξ 0)) hC0_nn, mul_nonneg (abs_nonneg (ξ 1)) hC0_nn]
      calc _ ≤ (s ^ 2)⁻¹ * ((Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (Ct + |ρ₀| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by ring
        _ ≤ Cn * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ wn.deg := by gcongr
  choose Cn Dn hCn_nn hCn using hmode
  -- Bound on ‖(w_0.derivY α).eval y t‖ (independent of t)
  obtain ⟨Cdy0, hCdy0_nn, hCdy0⟩ := ((wkbSeq A p₀ ξ ρ₀ 0).derivY 0).exists_norm_eval_le
  obtain ⟨Cdy1, hCdy1_nn, hCdy1⟩ := ((wkbSeq A p₀ ξ ρ₀ 0).derivY 1).exists_norm_eval_le
  set Dmax : ℕ := (Finset.range (K + 1)).sup Dn
  set Csum : ℝ := ∑ n ∈ Finset.range (K + 1), Cn n
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun n _ => hCn_nn n
  set C : ℝ := 2 * Mη * Csum + Csum + Cdy0 + Cdy1
  refine ⟨C, Dmax, by positivity, fun s hs hs1 x hx2 j => ?_⟩
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith
  have h1_s2 : 1 ≤ (s ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hs)).mpr (by nlinarith)
  have hE : ‖Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)‖ = Real.exp (-ρ₀ * t) := by
    rw [Complex.norm_exp]; congr 1
    simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
    dsimp [t]; ring
  let ηC : R3 → ℂ := fun z => ((etaBump r₀ hr₀ (z 2 + L / 2) : ℝ) : ℂ)
  let uK : R3 → ℂ := fun z => ∑ n ∈ Finset.range (K + 1),
    ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n) z
  have hη_sm : ContDiff ℝ 2 ηC :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞)).comp
      ((etaBump r₀ hr₀).contDiff.comp
        ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.add
          contDiff_const))).of_le (by simp)
  have huK_sm : ContDiff ℝ 2 uK := ContDiff.sum fun n _ =>
    contDiff_const.mul ((contDiff_wkbMode ..).of_le (by simp))
  have hduK_eq : dirDeriv b3 j uK x = ∑ n ∈ Finset.range (K + 1),
      ((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ n)) x := by
    rw [dirDeriv_sum_finset _ j _ fun n _ =>
      ((contDiff_wkbMode ..).differentiable (by norm_num) x).const_mul _]
    exact Finset.sum_congr rfl fun n _ =>
      dirDeriv_const_mul j _ ((contDiff_wkbMode ..).differentiable (by norm_num) x)
  constructor
  · -- Part 1: global O(s⁻²) bound
    have hv_eq : wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s = fun z => ηC z * uK z := rfl
    rw [hv_eq, dirDeriv_mul b3 j (hη_sm.differentiable (by norm_num) x)
      (huK_sm.differentiable (by norm_num) x)]
    have huK0 : ‖uK x‖ ≤ Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range (K + 1),
              Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
            have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
            have hDn : (1 + t) ^ Dn n ≤ (1 + t) ^ Dmax :=
              pow_le_pow_right₀ h1t (Finset.le_sup (f := Dn) hn)
            have h0 := (hCn n s hs hs1 x hx2).1
            have h1 := mul_le_mul hsn h0 (norm_nonneg _) zero_le_one
            rw [one_mul] at h1
            have hCnn := hCn_nn n
            calc _ ≤ Cn n * 1 * Real.exp (-ρ₀ * t) * (1 + t) ^ Dn n := by simpa [mul_one] using h1
              _ ≤ Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by gcongr
        _ = Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            simp only [Csum, Finset.sum_mul]
    have hduK0 : ‖dirDeriv b3 j uK x‖ ≤
        Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
      rw [hduK_eq]; refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range (K + 1),
              Cn n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
            have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
            have hDn : (1 + t) ^ Dn n ≤ (1 + t) ^ Dmax :=
              pow_le_pow_right₀ h1t (Finset.le_sup (f := Dn) hn)
            have h1 := mul_le_mul hsn ((hCn n s hs hs1 x hx2).2 j) (norm_nonneg _) zero_le_one
            rw [one_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hDn (by have := hCn_nn n; positivity))
        _ = Csum * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            simp only [Csum, Finset.sum_mul]
    have hη0 : ‖ηC x‖ ≤ Mη := by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).1
    have hdη : ‖dirDeriv b3 j ηC x‖ ≤ Mη := by
      obtain ⟨htan, hnorm, _⟩ := dirDeriv_etaC L r₀ hr₀ x
      match j with
      | 0 =>
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, htan 0, norm_zero]; exact hMη_nn
      | 1 =>
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, htan 1, norm_zero]; exact hMη_nn
      | 2 => rw [hnorm, Complex.norm_real, Real.norm_eq_abs]; exact (hMη _).2.1
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 := mul_le_mul hdη huK0 (norm_nonneg _) hMη_nn
    have t2 := mul_le_mul hη0 hduK0 (norm_nonneg _) hMη_nn
    have hle : 2 * Mη * Csum ≤ C := by dsimp [C]; linarith
    calc _ ≤ (2 * Mη * Csum) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by linarith
      _ ≤ C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by gcongr
  · -- Part 2: interior 0 < x 2 + L/2 < r₀/2, η ≡ 1 on a neighborhood of x
    intro hx2_pos hx2_lt
    have hev : wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s =ᶠ[𝓝 x] uK := by
      have hopen : IsOpen {z : R3 | 0 < z 2 + L / 2 ∧ z 2 + L / 2 < r₀ / 2} :=
        (isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add
          continuous_const)).inter (isOpen_lt ((EuclideanSpace.proj (2 : Fin 3) :
          R3 →L[ℝ] ℝ).continuous.add continuous_const) continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hx2_pos, hx2_lt⟩] with z hz
      have h1 : etaBump r₀ hr₀ (z 2 + L / 2) = 1 :=
        (etaBump r₀ hr₀).one_of_mem_closedBall (by
          simp only [etaBump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
            abs_of_pos hz.1]
          exact hz.2.le)
      unfold wkbQuasimode; dsimp only [uK]; rw [h1, Complex.ofReal_one, one_mul]
    rw [dirDeriv_eq_of_eventuallyEq j hev, hduK_eq, Finset.sum_range_succ']
    simp only [pow_zero, Complex.ofReal_one, one_mul]
    have hrew : (∑ k ∈ Finset.range K, ((s ^ (k + 1) : ℝ) : ℂ) *
          dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ (k + 1))) x) +
        dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0)) x -
        wkbLeadGrad L x₀ ξ ρ₀ s j x =
        (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0)) x -
          wkbLeadGrad L x₀ ξ ρ₀ s j x) +
        ∑ k ∈ Finset.range K, ((s ^ (k + 1) : ℝ) : ℂ) *
          dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ (k + 1))) x := by ring
    rw [hrew]
    -- Bound the n = 0 subleading term
    have h0_err : ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0)) x -
          wkbLeadGrad L x₀ ξ ρ₀ s j x‖ ≤
        (Cdy0 + Cdy1) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
      have h1pow : (1 : ℝ) ≤ (1 + t) ^ Dmax := one_le_pow₀ h1t
      match j with
      | 0 =>
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
        have heq0 : wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x =
            Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) * chiFun y := by
          unfold wkbMode; rw [eval_wkbSeq_zero]
        have hsub0 : Complex.I * (((s ^ 2)⁻¹ * ξ 0 : ℝ) : ℂ) *
              wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x +
            ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((wkbSeq A p₀ ξ ρ₀ 0).derivY 0) x -
            wkbLeadGrad L x₀ ξ ρ₀ s (0 : Fin 2).castSucc x =
            ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((wkbSeq A p₀ ξ ρ₀ 0).derivY 0) x := by
          change _ - wkbLeadGrad L x₀ ξ ρ₀ s 0 x = _
          unfold wkbLeadGrad; rw [heq0]; ring
        rw [hsub0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        unfold wkbMode; rw [norm_mul, hE]
        have hdeg0 : ((wkbSeq A p₀ ξ ρ₀ 0).derivY 0).deg = 0 := by
          rw [wkbSeq]; rfl
        have hb := hCdy0 y t; rw [hdeg0, pow_zero, mul_one] at hb
        calc s⁻¹ * (Real.exp (-ρ₀ * t) * _)
            ≤ s⁻¹ * (Real.exp (-ρ₀ * t) * Cdy0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
                (by positivity)
          _ = Cdy0 * s⁻¹ * Real.exp (-ρ₀ * t) * 1 := by ring
          _ ≤ (Cdy0 + Cdy1) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
              have : Cdy0 ≤ Cdy0 + Cdy1 := by linarith
              gcongr
      | 1 =>
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, dirDeriv_wkbMode_tan]
        have heq0 : wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x =
            Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) * chiFun y := by
          unfold wkbMode; rw [eval_wkbSeq_zero]
        have hsub1 : Complex.I * (((s ^ 2)⁻¹ * ξ 1 : ℝ) : ℂ) *
              wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x +
            ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((wkbSeq A p₀ ξ ρ₀ 0).derivY 1) x -
            wkbLeadGrad L x₀ ξ ρ₀ s (1 : Fin 2).castSucc x =
            ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s ((wkbSeq A p₀ ξ ρ₀ 0).derivY 1) x := by
          change _ - wkbLeadGrad L x₀ ξ ρ₀ s 1 x = _
          unfold wkbLeadGrad; rw [heq0]; ring
        rw [hsub1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        unfold wkbMode; rw [norm_mul, hE]
        have hdeg0 : ((wkbSeq A p₀ ξ ρ₀ 0).derivY 1).deg = 0 := by
          rw [wkbSeq]; rfl
        have hb := hCdy1 y t; rw [hdeg0, pow_zero, mul_one] at hb
        calc s⁻¹ * (Real.exp (-ρ₀ * t) * _)
            ≤ s⁻¹ * (Real.exp (-ρ₀ * t) * Cdy1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
                (by positivity)
          _ = Cdy1 * s⁻¹ * Real.exp (-ρ₀ * t) * 1 := by ring
          _ ≤ (Cdy0 + Cdy1) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
              have : Cdy1 ≤ Cdy0 + Cdy1 := by linarith
              gcongr
      | 2 =>
        rw [dirDeriv_wkbMode_norm]
        have hdt0 : wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0).derivT x = 0 := by
          unfold wkbMode; rw [wkbSeq]; simp [WkbPoly.constT, WkbPoly.derivT, WkbPoly.eval]
        have heq0 : wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x =
            Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) * chiFun y := by
          unfold wkbMode; rw [eval_wkbSeq_zero]
        have hsub2 : (((s ^ 2)⁻¹ : ℝ) : ℂ) *
            (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0).derivT x -
              ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ 0) x) -
            wkbLeadGrad L x₀ ξ ρ₀ s 2 x = 0 := by
          rw [hdt0, heq0]; unfold wkbLeadGrad; push_cast; ring
        rw [hsub2, norm_zero]; positivity
    -- Bound the higher-order n = 1..K sum
    have hhi_err : ‖∑ k ∈ Finset.range K, ((s ^ (k + 1) : ℝ) : ℂ) *
          dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wkbSeq A p₀ ξ ρ₀ (k + 1))) x‖ ≤
        Csum * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
      refine (norm_sum_le _ _).trans ?_
      have hsum_le : ∑ k ∈ Finset.range K, Cn (k + 1) ≤ Csum := by
        dsimp only [Csum]; rw [Finset.sum_range_succ']; linarith [hCn_nn 0]
      calc _ ≤ ∑ k ∈ Finset.range K,
              Cn (k + 1) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hs]
            have hk_mem : k + 1 ∈ Finset.range (K + 1) :=
              Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))
            have hDn : (1 + t) ^ Dn (k + 1) ≤ (1 + t) ^ Dmax :=
              pow_le_pow_right₀ h1t (Finset.le_sup (f := Dn) hk_mem)
            have hsk : s ^ (k + 1) ≤ s := by
              have := pow_le_pow_of_le_one hs.le hs1 (Nat.succ_le_succ (Nat.zero_le k))
              simpa using this
            have h1 := mul_le_mul hsk ((hCn (k + 1) s hs hs1 x hx2).2 j) (norm_nonneg _) hs.le
            have hmul_s : s * (Cn (k + 1) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) *
                (1 + t) ^ Dn (k + 1)) =
                Cn (k + 1) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dn (k + 1) := by
              have hs0 : s ≠ 0 := hs.ne'
              field_simp [hs0]
            rw [hmul_s] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hDn (by have := hCn_nn (k + 1); positivity))
        _ = (∑ k ∈ Finset.range K, Cn (k + 1)) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by
            simp only [Finset.sum_mul]
        _ ≤ Csum * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by gcongr
    refine (norm_add_le _ _).trans ?_
    have hle : (Cdy0 + Cdy1) + Csum ≤ C := by dsimp [C]; linarith [mul_nonneg hMη_nn hCsum_nn]
    calc _ ≤ ((Cdy0 + Cdy1) + Csum) * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by linarith
      _ ≤ C * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dmax := by gcongr

/-- Exact pairing identities and uniform norm bound for `wkbLeadGrad`. -/
private lemma wkb_lead_grad_identities {L : ℝ} {x₀ ξ : R2} {ρ₀ s : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : 0 < s) (x : R3) :
    let y : R2 := s⁻¹ • (proj2 x - x₀)
    let t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
    let L0 : ℝ := 1 + |ξ 0| + |ξ 1| + ρ₀
    (∀ α β : Fin 2,
      wkbLeadGrad L x₀ (-ξ) ρ₀ s α.castSucc x * wkbLeadGrad L x₀ ξ ρ₀ s β.castSucc x =
        (((s ^ 4)⁻¹ * (ξ α * ξ β) * (chiBump y) ^ 2 *
          Real.exp (-(2 * ρ₀) * t) : ℝ) : ℂ)) ∧
    (wkbLeadGrad L x₀ (-ξ) ρ₀ s 2 x * wkbLeadGrad L x₀ ξ ρ₀ s 2 x =
        (((s ^ 4)⁻¹ * ρ₀ ^ 2 * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) : ℝ) : ℂ)) ∧
    (∀ (ξ' : R2) (j : Fin 3), |ξ' 0| = |ξ 0| → |ξ' 1| = |ξ 1| →
      ‖wkbLeadGrad L x₀ ξ' ρ₀ s j x‖ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t)) := by
  intro y t L0
  have hchi_le1 : |chiBump y| ≤ 1 := by
    rw [abs_of_nonneg (chiBump.nonneg' y)]; exact chiBump.le_one
  have hE_prod : Complex.exp (wkbPhase L x₀ (-ξ) ρ₀ s x) *
      Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) = ((Real.exp (-(2 * ρ₀) * t) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1; unfold wkbPhase
    simp only [PiLp.neg_apply]
    dsimp only [t]; push_cast; ring
  have hs4c : ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹ = ((s : ℂ) ^ 4)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  have hmul_I : ∀ a b : ℝ,
      (Complex.I * (((s ^ 2)⁻¹ * (-a) : ℝ) : ℂ) *
          Complex.exp (wkbPhase L x₀ (-ξ) ρ₀ s x) * chiFun y) *
      (Complex.I * (((s ^ 2)⁻¹ * b : ℝ) : ℂ) *
          Complex.exp (wkbPhase L x₀ ξ ρ₀ s x) * chiFun y) =
      (((s ^ 4)⁻¹ * (a * b) * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) : ℝ) : ℂ) :=
    fun a b => by
      unfold chiFun
      calc _ = -(Complex.I * Complex.I) * (((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹) *
              (a : ℂ) * (b : ℂ) * ((chiBump y : ℝ) : ℂ) ^ 2 *
              (Complex.exp (wkbPhase L x₀ (-ξ) ρ₀ s x) *
                Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)) := by push_cast; ring
        _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul, hs4c, hE_prod]; push_cast; ring
  refine ⟨fun α β => ?_, ?_, fun ξ' j h0 h1 => ?_⟩
  · fin_cases α <;> fin_cases β <;>
    · unfold wkbLeadGrad; simp only [PiLp.neg_apply]; exact hmul_I _ _
  · unfold wkbLeadGrad chiFun
    calc _ = (((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹) * (ρ₀ : ℂ) ^ 2 * ((chiBump y : ℝ) : ℂ) ^ 2 *
            (Complex.exp (wkbPhase L x₀ (-ξ) ρ₀ s x) *
              Complex.exp (wkbPhase L x₀ ξ ρ₀ s x)) := by push_cast; ring
      _ = _ := by rw [hs4c, hE_prod]; push_cast; ring
  · have hE' : ‖Complex.exp (wkbPhase L x₀ ξ' ρ₀ s x)‖ = Real.exp (-ρ₀ * t) := by
      rw [Complex.norm_exp]; congr 1
      simp only [wkbPhase, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
      dsimp [t]; ring
    have hchi_n : ‖chiFun y‖ ≤ 1 := by
      unfold chiFun; rw [Complex.norm_real, Real.norm_eq_abs]; exact hchi_le1
    match j with
    | 0 =>
      unfold wkbLeadGrad
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hs), h0, hE']
      have hle : |ξ 0| ≤ L0 := by dsimp [L0]; linarith [abs_nonneg (ξ 1)]
      calc _ ≤ ((s ^ 2)⁻¹ * |ξ 0|) * Real.exp (-ρ₀ * t) * 1 := by gcongr
        _ = |ξ 0| * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by ring
        _ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by gcongr
    | 1 =>
      unfold wkbLeadGrad
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hs), h1, hE']
      have hle : |ξ 1| ≤ L0 := by dsimp [L0]; linarith [abs_nonneg (ξ 0)]
      calc _ ≤ ((s ^ 2)⁻¹ * |ξ 1|) * Real.exp (-ρ₀ * t) * 1 := by gcongr
        _ = |ξ 1| * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by ring
        _ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by gcongr
    | 2 =>
      unfold wkbLeadGrad
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_pos (sq_pos_of_pos hs), abs_of_pos hρ₀, hE']
      have hle : ρ₀ ≤ L0 := by dsimp [L0]; linarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
      calc _ ≤ ((s ^ 2)⁻¹ * ρ₀) * Real.exp (-ρ₀ * t) * 1 := by gcongr
        _ = ρ₀ * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by ring
        _ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by gcongr

/-- Zone B (`x₂ + L/2 ≥ r₀/2`) pointwise bound for the WKB bilinear integrand difference. -/
private lemma wkb_bilinear_zoneB_bound (A₁ A₂ B : AnisoMatR 3)
    {L : ℝ} {x₀ ξ : R2} {ρ₀ r₀ : ℝ} (hr₀ : 0 < r₀) (m K : ℕ)
    {CBM C1 C2 CE Csp C_out C_err QB : ℝ} {D1 D2 : ℕ}
    (hCBM_nn : 0 ≤ CBM) (hC1_nn : 0 ≤ C1) (hC2_nn : 0 ≤ C2)
    (hCE_nn : 0 ≤ CE) (_hCsp_nn : 0 ≤ Csp)
    {s : ℝ} (hs : 0 < s) {x : R3} (hx2_pos : 0 < x 2 + L / 2)
    (hB_le : x 2 + L / 2 ≤ r₀ → ∀ i j : Fin 3,
      |B x i j| ≤ 2 * CBM * s ^ (2 * m) * (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ (m + 1))
    (hd1 : ∀ j : Fin 3,
      ‖dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ≤
        C1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D1)
    (hd2 : ∀ i : Fin 3,
      ‖dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x‖ ≤
        C2 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D2)
    (hCE : (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ (D1 + D2 + (m + 1)) *
        Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) ≤
      CE * Real.exp (-(2 * ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))))
    (hCsp : Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) ≤
      Csp * s ^ 1 * Real.exp (-(ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))))
    (hC_out : C_out = 9 * (2 * CBM) * C2 * C1 + |QB|)
    (hC_err : C_out * CE * Csp ≤ C_err) :
    ‖(∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j *
        dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
        dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x) -
      (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
        (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
        Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) * QB : ℝ)) : ℂ)‖ ≤
      (C_err * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) *
        Real.exp (-(ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := by
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  set Dtot : ℕ := D1 + D2 + (m + 1)
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2_pos.le
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith
  have hchi2_le1 : (chiBump y) ^ 2 ≤ 1 := by
    have hnn := chiBump.nonneg' y; have hle : chiBump y ≤ 1 := chiBump.le_one
    nlinarith
  have htm_le : t ^ m / (Nat.factorial m : ℝ) ≤ (1 + t) ^ Dtot := by
    have h1 : t ^ m / (Nat.factorial m : ℝ) ≤ t ^ m :=
      div_le_self (pow_nonneg ht_nn _) (Nat.one_le_cast.mpr (Nat.factorial_pos m))
    exact h1.trans ((pow_le_pow_left₀ ht_nn (by linarith) m).trans
      (pow_le_pow_right₀ h1t (by dsimp [Dtot]; omega)))
  let v1 := wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s
  let v2 := wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s
  let fAct := ∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j * dirDeriv b3 i v2 x *
    dirDeriv b3 j v1 x
  let fMod : ℂ := (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (t ^ m / (Nat.factorial m : ℝ)) *
    (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t)) * QB : ℝ)) : ℂ)
  change ‖fAct - fMod‖ ≤ _
  have hC_out_nn : 0 ≤ C_out := by rw [hC_out]; positivity
  have hfMod_bd : ‖fMod‖ ≤
      |QB| * s ^ (2 * m) * (s ^ 4)⁻¹ * ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
    dsimp only [fMod]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : t ^ m / (Nat.factorial m : ℝ) * (chiBump y) ^ 2 ≤ (1 + t) ^ Dtot * 1 :=
      mul_le_mul htm_le hchi2_le1 (sq_nonneg _) (by positivity)
    calc s ^ (2 * m) * ((s ^ 4)⁻¹ * (t ^ m / (Nat.factorial m : ℝ)) * (chiBump y) ^ 2 *
            Real.exp (-(2 * ρ₀) * t)) * |QB|
        = s ^ (2 * m) * (s ^ 4)⁻¹ * (t ^ m / (Nat.factorial m : ℝ) * (chiBump y) ^ 2) *
            Real.exp (-(2 * ρ₀) * t) * |QB| := by ring
      _ ≤ s ^ (2 * m) * (s ^ 4)⁻¹ * ((1 + t) ^ Dtot * 1) *
            Real.exp (-(2 * ρ₀) * t) * |QB| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le) (abs_nonneg _)
      _ = _ := by ring
  have hfAct_bd : ‖fAct‖ ≤
      (9 * (2 * CBM) * C2 * C1) * s ^ (2 * m) * (s ^ 4)⁻¹ *
        ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
    by_cases hxr : x 2 + L / 2 ≤ r₀
    · have hB_abs := hB_le hxr
      dsimp only [fAct]
      have hterm : ∀ i j : Fin 3,
          ‖anisoRealToC B x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖ ≤
            (2 * CBM) * C2 * C1 * s ^ (2 * m) * (s ^ 4)⁻¹ *
              ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := fun i j => by
        rw [norm_mul, norm_mul, anisoRealToC, Complex.norm_real, Real.norm_eq_abs]
        have hexp2 : Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t) = Real.exp (-(2 * ρ₀) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ (2 * CBM * s ^ (2 * m) * (1 + t) ^ (m + 1)) *
                (C2 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D2) *
                (C1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D1) :=
              mul_le_mul (mul_le_mul (hB_abs i j) (hd2 i) (norm_nonneg _) (by positivity))
                (hd1 j) (norm_nonneg _) (by positivity)
          _ = (2 * CBM) * C2 * C1 * s ^ (2 * m) * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) *
                (((1 + t) ^ D1 * (1 + t) ^ D2) * (1 + t) ^ (m + 1)) *
                (Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t)) := by ring
          _ = (2 * CBM) * C2 * C1 * s ^ (2 * m) * (s ^ 4)⁻¹ *
                ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
              rw [← pow_add, ← pow_add, hexp2,
                show (s ^ 2)⁻¹ * (s ^ 2)⁻¹ = (s ^ 4)⁻¹ by rw [← mul_inv, ← pow_add]]; ring
      calc ‖∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖
          ≤ ∑ i : Fin 3, ‖∑ j : Fin 3,
              anisoRealToC B x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
              (2 * CBM) * C2 * C1 * s ^ (2 * m) * (s ^ 4)⁻¹ *
                ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) :=
            Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ => hterm i j)
        _ = (9 * (2 * CBM) * C2 * C1) * s ^ (2 * m) * (s ^ 4)⁻¹ *
              ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    · have hgt : r₀ < x 2 + L / 2 := lt_of_not_ge hxr
      have hev1 : v1 =ᶠ[𝓝 x] (fun _ => 0) := by
        have hopen : IsOpen {z : R3 | r₀ < z 2 + L / 2} :=
          isOpen_lt continuous_const
            ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.add continuous_const)
        filter_upwards [hopen.mem_nhds hgt] with z hz
        have h0 : etaBump r₀ hr₀ (z 2 + L / 2) = 0 :=
          (etaBump r₀ hr₀).zero_of_le_dist (by
            simp only [etaBump, dist_zero_right, Real.norm_eq_abs]
            exact le_trans hz.le (le_abs_self _))
        unfold v1 wkbQuasimode; rw [h0, Complex.ofReal_zero, zero_mul]
      have hf0 : fAct = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [dirDeriv_eq_of_eventuallyEq j hev1]; unfold dirDeriv; simp
      rw [hf0, norm_zero]; positivity
  have htot_B : ‖fAct - fMod‖ ≤
      C_out * s ^ (2 * m) * (s ^ 4)⁻¹ * ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
    refine (norm_sub_le _ _).trans ((add_le_add hfAct_bd hfMod_bd).trans_eq ?_)
    rw [hC_out]; ring
  have hs_rew : (s ^ 4)⁻¹ * s ^ 1 = s⁻¹ * (s ^ 2)⁻¹ := by
    have hs0 : s ≠ 0 := hs.ne'
    have h1 : s ^ 4 = s * s ^ 2 * s := by ring
    calc (s ^ 4)⁻¹ * s ^ 1
        = (s * s ^ 2 * s)⁻¹ * s := by rw [pow_one, h1]
      _ = s⁻¹ * (s ^ 2)⁻¹ * (s⁻¹ * s) := by simp only [mul_inv]; ring
      _ = s⁻¹ * (s ^ 2)⁻¹ := by rw [inv_mul_cancel₀ hs0, mul_one]
  calc ‖fAct - fMod‖
      ≤ C_out * s ^ (2 * m) * (s ^ 4)⁻¹ * (CE * Real.exp (-(2 * ρ₀ / 2) * t)) :=
        htot_B.trans (mul_le_mul_of_nonneg_left hCE (by positivity))
    _ = C_out * CE * s ^ (2 * m) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) := by
        have : -(2 * ρ₀ / 2) * t = -ρ₀ * t := by ring
        rw [this]; ring
    _ ≤ C_out * CE * s ^ (2 * m) * (s ^ 4)⁻¹ * (Csp * s ^ 1 * Real.exp (-(ρ₀ / 2) * t)) :=
        mul_le_mul_of_nonneg_left hCsp (by positivity)
    _ = (C_out * CE * Csp) * (s ^ (2 * m) * ((s ^ 4)⁻¹ * s ^ 1) *
          Real.exp (-(ρ₀ / 2) * t)) := by ring
    _ ≤ C_err * (s ^ (2 * m) * (s⁻¹ * (s ^ 2)⁻¹) * Real.exp (-(ρ₀ / 2) * t)) := by
        rw [hs_rew]
        exact mul_le_mul_of_nonneg_right hC_err (by positivity)
    _ = _ := by ring

/-- Zone A (`0 < x₂ + L/2 < r₀/2`) pointwise bound for the WKB bilinear integrand difference. -/
private lemma wkb_bilinear_zoneA_bound (A₁ A₂ B : AnisoMatR 3)
    {L : ℝ} {x₀ ξ : R2} {ρ₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (m K : ℕ)
    {CBM C1 C2 CE C_in C_err L0 : ℝ} {D1 D2 : ℕ}
    (hCBM_nn : 0 ≤ CBM) (hC1_nn : 0 ≤ C1) (hC2_nn : 0 ≤ C2) (hCE_nn : 0 ≤ CE)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {x : R3} (hx2_pos : 0 < x 2 + L / 2)
    (hB_bng : B x 0 2 = 0 ∧ B x 1 2 = 0 ∧ B x 2 0 = 0 ∧ B x 2 1 = 0)
    (hB_tay : ∀ i j : Fin 3,
      |B x i j - s ^ (2 * m) * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
          iterDirDerivR 2 m (fun z => B z i j) (pt3 x₀ (-L / 2))| ≤
        CBM * s ^ (2 * m + 1) * (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ (m + 1))
    (hB_abs : ∀ i j : Fin 3,
      |B x i j| ≤ 2 * CBM * s ^ (2 * m) * (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ (m + 1))
    (hr1 : ∀ j : Fin 3,
      ‖dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x -
          wkbLeadGrad L x₀ ξ ρ₀ s j x‖ ≤
        C1 * s⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D1)
    (hr2 : ∀ i : Fin 3,
      ‖dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x -
          wkbLeadGrad L x₀ (-ξ) ρ₀ s i x‖ ≤
        C2 * s⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D2)
    (hCE : (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ (D1 + D2 + (m + 1)) *
        Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) ≤
      CE * Real.exp (-(2 * ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))))
    (hL0 : L0 = 1 + |ξ 0| + |ξ 1| + ρ₀)
    (hC_in : C_in = 9 * (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) + (4 * L0 ^ 2 + ρ₀ ^ 2) * CBM)
    (hC_err : C_in * CE ≤ C_err) :
    ‖(∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j *
        dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
        dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x) -
      (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
        (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
        Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) *
        ((∑ α : Fin 2, ∑ β : Fin 2,
            iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) (pt3 x₀ (-L / 2)) *
              ξ α * ξ β) +
          iterDirDerivR 2 m (fun z => B z 2 2) (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) : ℝ)) : ℂ)‖ ≤
      (C_err * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) *
        Real.exp (-(ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  set Dtot : ℕ := D1 + D2 + (m + 1)
  set QB : ℝ := (∑ α : Fin 2, ∑ β : Fin 2,
      iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
    iterDirDerivR 2 m (fun z => B z 2 2) p₀ * ρ₀ ^ 2
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2_pos.le
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith only [ht_nn]
  have hL0_nn : 0 ≤ L0 := by rw [hL0]; positivity
  have hC_in_nn : 0 ≤ C_in := by rw [hC_in]; positivity
  have hchi2_le1 : (chiBump y) ^ 2 ≤ 1 := by
    have hnn := chiBump.nonneg' y; have hle : chiBump y ≤ 1 := chiBump.le_one
    nlinarith only [hnn, hle]
  let v1 := wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s
  let v2 := wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s
  let fAct : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j *
    dirDeriv b3 i v2 x * dirDeriv b3 j v1 x
  let fMod : ℂ := (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (t ^ m / (Nat.factorial m : ℝ)) *
    (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t)) * QB : ℝ)) : ℂ)
  change ‖fAct - fMod‖ ≤ _
  obtain ⟨hLead_prod_tan, hLead_prod_22, hLead_norm⟩ :=
    wkb_lead_grad_identities (L := L) (x₀ := x₀) (ξ := ξ) hρ₀ hs x
  let fLead : ℂ := ∑ i : Fin 3, ∑ j : Fin 3,
    anisoRealToC B x i j * wkbLeadGrad L x₀ (-ξ) ρ₀ s i x * wkbLeadGrad L x₀ ξ ρ₀ s j x
  have hPartA : ‖fAct - fLead‖ ≤
      (9 * (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2)) *
        s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := by
    have hsub : fAct - fLead = ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j *
          (dirDeriv b3 i v2 x * dirDeriv b3 j v1 x -
            wkbLeadGrad L x₀ (-ξ) ρ₀ s i x * wkbLeadGrad L x₀ ξ ρ₀ s j x) := by
      dsimp only [fAct, fLead]
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    have hterm : ∀ i j : Fin 3,
        ‖anisoRealToC B x i j *
          (dirDeriv b3 i v2 x * dirDeriv b3 j v1 x -
            wkbLeadGrad L x₀ (-ξ) ρ₀ s i x * wkbLeadGrad L x₀ ξ ρ₀ s j x)‖ ≤
          (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ *
            (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := fun i j => by
      set a1 := dirDeriv b3 j v1 x
      set l1 := wkbLeadGrad L x₀ ξ ρ₀ s j x
      set a2 := dirDeriv b3 i v2 x
      set l2 := wkbLeadGrad L x₀ (-ξ) ρ₀ s i x
      have hdecomp : a2 * a1 - l2 * l1 =
          l2 * (a1 - l1) + (a2 - l2) * l1 + (a2 - l2) * (a1 - l1) := by ring
      have hl1 : ‖l1‖ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by
        rw [hL0]; exact hLead_norm ξ j rfl rfl
      have hl2 : ‖l2‖ ≤ L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) := by
        rw [hL0]; exact hLead_norm (-ξ) i (by simp) (by simp)
      have hexp2 : Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t) = Real.exp (-(2 * ρ₀) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hd1_le : (1 + t) ^ D1 ≤ (1 + t) ^ (D1 + D2) :=
        pow_le_pow_right₀ h1t (Nat.le_add_right _ _)
      have hd2_le : (1 + t) ^ D2 ≤ (1 + t) ^ (D1 + D2) :=
        pow_le_pow_right₀ h1t (Nat.le_add_left _ _)
      have hprod_le : ‖a2 * a1 - l2 * l1‖ ≤
          (L0 * C1 + L0 * C2 + C1 * C2) * s⁻¹ * (s ^ 2)⁻¹ *
            Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2) := by
        rw [hdecomp]
        have t1 : ‖l2 * (a1 - l1)‖ ≤ L0 * C1 * s⁻¹ * (s ^ 2)⁻¹ *
            Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2) := by
          rw [norm_mul]
          calc _ ≤ (L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t)) *
                  (C1 * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D1) :=
                mul_le_mul hl2 (hr1 j) (norm_nonneg _) (by positivity)
            _ = L0 * C1 * s⁻¹ * (s ^ 2)⁻¹ *
                  (Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t)) * (1 + t) ^ D1 := by ring
            _ = L0 * C1 * s⁻¹ * (s ^ 2)⁻¹ * Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ D1 := by
                rw [hexp2]
            _ ≤ L0 * C1 * s⁻¹ * (s ^ 2)⁻¹ * Real.exp (-(2 * ρ₀) * t) *
                  (1 + t) ^ (D1 + D2) :=
                mul_le_mul_of_nonneg_left hd1_le (by positivity)
        have t2 : ‖(a2 - l2) * l1‖ ≤ L0 * C2 * s⁻¹ * (s ^ 2)⁻¹ *
            Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2) := by
          rw [norm_mul]
          calc _ ≤ (C2 * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D2) *
                  (L0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t)) :=
                mul_le_mul (hr2 i) hl1 (norm_nonneg _) (by positivity)
            _ = L0 * C2 * s⁻¹ * (s ^ 2)⁻¹ *
                  (Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t)) * (1 + t) ^ D2 := by ring
            _ = L0 * C2 * s⁻¹ * (s ^ 2)⁻¹ * Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ D2 := by
                rw [hexp2]
            _ ≤ L0 * C2 * s⁻¹ * (s ^ 2)⁻¹ * Real.exp (-(2 * ρ₀) * t) *
                  (1 + t) ^ (D1 + D2) :=
                mul_le_mul_of_nonneg_left hd2_le (by positivity)
        have t3 : ‖(a2 - l2) * (a1 - l1)‖ ≤ C1 * C2 * s⁻¹ * (s ^ 2)⁻¹ *
            Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2) := by
          rw [norm_mul]
          have hsi : s⁻¹ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs) (by nlinarith only [hs, hs1])
          calc _ ≤ (C2 * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D2) *
                  (C1 * s⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D1) :=
                mul_le_mul (hr2 i) (hr1 j) (norm_nonneg _) (by positivity)
            _ = C1 * C2 * s⁻¹ * s⁻¹ * (Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t)) *
                  ((1 + t) ^ D1 * (1 + t) ^ D2) := by ring
            _ = C1 * C2 * s⁻¹ * s⁻¹ * Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2) := by
                rw [hexp2, ← pow_add]
            _ ≤ C1 * C2 * s⁻¹ * (s ^ 2)⁻¹ * Real.exp (-(2 * ρ₀) * t) *
                  (1 + t) ^ (D1 + D2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsi (by positivity)) (Real.exp_pos _).le)
                  (by positivity)
        refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add t1 t2)) t3)).trans_eq (by ring)
      rw [norm_mul, anisoRealToC, Complex.norm_real, Real.norm_eq_abs]
      calc |B x i j| * ‖a2 * a1 - l2 * l1‖
          ≤ (2 * CBM * s ^ (2 * m) * (1 + t) ^ (m + 1)) *
              ((L0 * C1 + L0 * C2 + C1 * C2) * s⁻¹ * (s ^ 2)⁻¹ *
                Real.exp (-(2 * ρ₀) * t) * (1 + t) ^ (D1 + D2)) :=
            mul_le_mul (hB_abs i j) hprod_le (norm_nonneg _) (by positivity)
        _ = (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ *
              ((1 + t) ^ (D1 + D2) * (1 + t) ^ (m + 1)) * Real.exp (-(2 * ρ₀) * t) := by ring
        _ = (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ *
              (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := by rw [← pow_add]
    calc ‖∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC B x i j *
            (dirDeriv b3 i v2 x * dirDeriv b3 j v1 x -
              wkbLeadGrad L x₀ (-ξ) ρ₀ s i x * wkbLeadGrad L x₀ ξ ρ₀ s j x)‖
        ≤ ∑ i : Fin 3, ‖∑ j : Fin 3,
            anisoRealToC B x i j *
              (dirDeriv b3 i v2 x * dirDeriv b3 j v1 x -
                wkbLeadGrad L x₀ (-ξ) ρ₀ s i x * wkbLeadGrad L x₀ ξ ρ₀ s j x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ *
              (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hterm i j)
      _ = (9 * (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2)) *
            s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hPartB : ‖fLead - fMod‖ ≤
      ((4 * L0 ^ 2 + ρ₀ ^ 2) * CBM) *
        s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := by
    obtain ⟨h02, h12, h20, h21⟩ := hB_bng
    have hfLead_eq : fLead =
        (((s ^ 4)⁻¹ * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) *
          ((∑ α : Fin 2, ∑ β : Fin 2, B x α.castSucc β.castSucc * ξ α * ξ β) +
            B x 2 2 * ρ₀ ^ 2) : ℝ) : ℂ) := by
      dsimp only [fLead]
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, anisoRealToC, h02, h12, h20, h21, Complex.ofReal_zero,
        zero_mul, add_zero, zero_add]
      have h00 := hLead_prod_tan 0 0; have h01 := hLead_prod_tan 0 1
      have h10 := hLead_prod_tan 1 0; have h11 := hLead_prod_tan 1 1
      change (((B x 0 0 : ℝ) : ℂ) * wkbLeadGrad L x₀ (-ξ) ρ₀ s (0 : Fin 2).castSucc x *
          wkbLeadGrad L x₀ ξ ρ₀ s (0 : Fin 2).castSucc x +
        ((B x 0 1 : ℝ) : ℂ) * wkbLeadGrad L x₀ (-ξ) ρ₀ s (0 : Fin 2).castSucc x *
          wkbLeadGrad L x₀ ξ ρ₀ s (1 : Fin 2).castSucc x) +
        (((B x 1 0 : ℝ) : ℂ) * wkbLeadGrad L x₀ (-ξ) ρ₀ s (1 : Fin 2).castSucc x *
          wkbLeadGrad L x₀ ξ ρ₀ s (0 : Fin 2).castSucc x +
        ((B x 1 1 : ℝ) : ℂ) * wkbLeadGrad L x₀ (-ξ) ρ₀ s (1 : Fin 2).castSucc x *
          wkbLeadGrad L x₀ ξ ρ₀ s (1 : Fin 2).castSucc x) +
        ((B x 2 2 : ℝ) : ℂ) * wkbLeadGrad L x₀ (-ξ) ρ₀ s 2 x *
          wkbLeadGrad L x₀ ξ ρ₀ s 2 x = _
      have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
      simp only [mul_assoc, h00, h01, h10, h11, hLead_prod_22, Fin.sum_univ_two]
      simp only [hc0, hc1]
      dsimp only [y, t]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; ring
    have hsub_real : fLead - fMod =
        ((((s ^ 4)⁻¹ * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
            (B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β) +
            (B x 2 2 - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z 2 2) p₀) * ρ₀ ^ 2)) : ℝ) : ℂ) := by
      rw [hfLead_eq]; dsimp only [fMod, QB, y, t]
      rw [← Complex.ofReal_sub]; congr 1
      simp only [Fin.sum_univ_two]; ring
    rw [hsub_real, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
    have hsum_abs : |(∑ α : Fin 2, ∑ β : Fin 2,
          (B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β) +
          (B x 2 2 - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z 2 2) p₀) * ρ₀ ^ 2| ≤
        (4 * L0 ^ 2 + ρ₀ ^ 2) * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
      have hξL : ∀ α : Fin 2, |ξ α| ≤ L0 := fun α => by
        fin_cases α
        · change |ξ 0| ≤ L0; rw [hL0]; linarith only [abs_nonneg (ξ 0), abs_nonneg (ξ 1), hρ₀]
        · change |ξ 1| ≤ L0; rw [hL0]; linarith only [abs_nonneg (ξ 0), abs_nonneg (ξ 1), hρ₀]
      have ht1 : |∑ α : Fin 2, ∑ β : Fin 2,
          (B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β| ≤
          (4 * L0 ^ 2) * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
        have hterm_b : ∀ α β : Fin 2,
            |(B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β| ≤
            L0 ^ 2 * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := fun α β => by
          rw [abs_mul, abs_mul]
          calc _ ≤ (CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1)) * L0 * L0 :=
                mul_le_mul (mul_le_mul (hB_tay α.castSucc β.castSucc) (hξL α)
                  (abs_nonneg _) (by positivity)) (hξL β) (abs_nonneg _) (by positivity)
            _ = L0 ^ 2 * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by ring
        calc |∑ α : Fin 2, ∑ β : Fin 2,
              (B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
                iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β|
            ≤ ∑ α : Fin 2, |∑ β : Fin 2,
                (B x α.castSucc β.castSucc - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
                  iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) p₀) * ξ α * ξ β| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin 2, ∑ _β : Fin 2,
                L0 ^ 2 * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) :=
              Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun β _ => hterm_b α β)
          _ = (4 * L0 ^ 2) * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have ht2 : |(B x 2 2 - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z 2 2) p₀) * ρ₀ ^ 2| ≤
          ρ₀ ^ 2 * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ρ₀)]
        exact (mul_le_mul_of_nonneg_right (hB_tay 2 2) (sq_nonneg ρ₀)).trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hs_cancel : (s ^ 4)⁻¹ * s ^ (2 * m + 1) = s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ := by
      have hs0 : s ≠ 0 := hs.ne'
      have h1 : s ^ 4 = s * s ^ 2 * s := by ring
      calc (s ^ 4)⁻¹ * s ^ (2 * m + 1)
          = (s * s ^ 2 * s)⁻¹ * (s ^ (2 * m) * s) := by rw [pow_succ s (2 * m), h1]
        _ = s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * (s * s⁻¹) := by simp only [mul_inv]; ring
        _ = s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hs0, mul_one]
    have hpow_le : (1 + t) ^ (m + 1) ≤ (1 + t) ^ Dtot :=
      pow_le_pow_right₀ h1t (by dsimp [Dtot]; omega)
    have hfac1 : (s ^ 4)⁻¹ * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) ≤
        (s ^ 4)⁻¹ * 1 * Real.exp (-(2 * ρ₀) * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi2_le1 (by positivity))
        (Real.exp_pos _).le
    calc (s ^ 4)⁻¹ * (chiBump y) ^ 2 * Real.exp (-(2 * ρ₀) * t) * _
        ≤ (s ^ 4)⁻¹ * 1 * Real.exp (-(2 * ρ₀) * t) *
            ((4 * L0 ^ 2 + ρ₀ ^ 2) * CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1)) :=
          mul_le_mul hfac1 hsum_abs (abs_nonneg _) (by positivity)
      _ = (4 * L0 ^ 2 + ρ₀ ^ 2) * CBM * ((s ^ 4)⁻¹ * s ^ (2 * m + 1)) *
            (1 + t) ^ (m + 1) * Real.exp (-(2 * ρ₀) * t) := by ring
      _ ≤ (4 * L0 ^ 2 + ρ₀ ^ 2) * CBM * (s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) *
            (1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t) := by
          rw [hs_cancel]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have htot_A : ‖fAct - fMod‖ ≤
      C_in * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * ((1 + t) ^ Dtot * Real.exp (-(2 * ρ₀) * t)) := by
    have htri : ‖fAct - fMod‖ ≤ ‖fAct - fLead‖ + ‖fLead - fMod‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (fAct - fLead) (fLead - fMod)
    refine htri.trans ((add_le_add hPartA hPartB).trans_eq ?_)
    rw [hC_in]; ring
  have hexp_mono : Real.exp (-(2 * ρ₀ / 2) * t) ≤ Real.exp (-(ρ₀ / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith only [hρ₀, ht_nn])
  have hC_err_nn : 0 ≤ C_err := le_trans (mul_nonneg hC_in_nn hCE_nn) hC_err
  calc ‖fAct - fMod‖
      ≤ C_in * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * (CE * Real.exp (-(2 * ρ₀ / 2) * t)) :=
        htot_A.trans (mul_le_mul_of_nonneg_left hCE (by positivity))
    _ = (C_in * CE) * (s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) * Real.exp (-(2 * ρ₀ / 2) * t) := by ring
    _ ≤ C_err * (s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) * Real.exp (-(ρ₀ / 2) * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC_err (by positivity))
          hexp_mono (Real.exp_pos _).le (by positivity)
    _ = (C_err * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) * Real.exp (-(ρ₀ / 2) * t) := by ring

/-- Pointwise difference bound between the actual WKB bilinear integrand and its exact leading
model on `Q_L`, splitting into Zone A (`x₂ + L/2 < r₀/2`) and Zone B (`x₂ + L/2 ≥ r₀/2`). -/
private lemma wkb_bilinear_pointwise_diff_bound {A₁ A₂ B : AnisoMatR 3}
    (hB : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    {L : ℝ} {x₀ ξ : R2} {ρ₀ r_g r₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hB_bng : ∀ x ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g,
      B x 0 2 = 0 ∧ B x 1 2 = 0 ∧ B x 2 0 = 0 ∧ B x 2 1 = 0)
    (m K : ℕ)
    (hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => B x i j) (pt3 x' (-L / 2)) = 0)
    {s_max : ℝ} (hs_le1 : s_max ≤ 1) (hs_δ : s_max / 2 < δ) (hs_rg : s_max / 2 + r₀ < r_g) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max → ∀ x ∈ boxSetND b3 L,
      ‖(∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j *
          dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
          dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x) -
        (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
          (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
          Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              iterDirDerivR 2 m (fun z => B z α.castSucc β.castSucc) (pt3 x₀ (-L / 2)) *
                ξ α * ξ β) +
            iterDirDerivR 2 m (fun z => B z 2 2) (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) : ℝ)) : ℂ)‖ ≤
        (C_err * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹) *
          Real.exp (-(ρ₀ / 2) * ((s ^ 2)⁻¹ * (x 2 + L / 2))) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set QB : ℝ := (∑ α : Fin 2, ∑ β : Fin 2,
      iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
    iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2
  obtain ⟨C1, D1, hC1_nn, hC1⟩ := wkbQuasimode_deriv_lead_bound A₁ (L := L) (x₀ := x₀) (ξ := ξ)
    (ρ₀ := ρ₀) hr₀ K
  obtain ⟨C2, D2, hC2_nn, hC2⟩ := wkbQuasimode_deriv_lead_bound A₂ (L := L) (x₀ := x₀) (ξ := -ξ)
    (ρ₀ := ρ₀) hr₀ K
  choose CB hCB_nn hCB using fun i j : Fin 3 =>
    b_taylor_mvt_bound (hB i j) hδ hr₀ m (fun x' hx' k hk => hB_van x' hx' k hk i j)
  set CBM : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    (CB i j + |iterDirDerivR 2 m (fun x => B x i j) p₀|)
  have hCBM_nn : 0 ≤ CBM := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (hCB_nn i j) (abs_nonneg _)
  have hCB_le : ∀ i j : Fin 3, CB i j ≤ CBM := fun i j =>
    (le_add_of_nonneg_right (abs_nonneg (iterDirDerivR 2 m (fun x => B x i j) p₀))).trans
      ((Finset.single_le_sum
        (f := fun j' => CB i j' + |iterDirDerivR 2 m (fun x => B x i j') p₀|)
        (fun j' _ => add_nonneg (hCB_nn i j') (abs_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun i' => ∑ j' : Fin 3, (CB i' j' + |iterDirDerivR 2 m (fun x => B x i' j') p₀|))
        (fun i' _ => Finset.sum_nonneg fun j' _ => add_nonneg (hCB_nn i' j') (abs_nonneg _))
        (Finset.mem_univ i)))
  have hB0_le : ∀ i j : Fin 3, |iterDirDerivR 2 m (fun x => B x i j) p₀| ≤ CBM := fun i j =>
    (le_add_of_nonneg_left (hCB_nn i j)).trans
      ((Finset.single_le_sum
        (f := fun j' => CB i j' + |iterDirDerivR 2 m (fun x => B x i j') p₀|)
        (fun j' _ => add_nonneg (hCB_nn i j') (abs_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun i' => ∑ j' : Fin 3, (CB i' j' + |iterDirDerivR 2 m (fun x => B x i' j') p₀|))
        (fun i' _ => Finset.sum_nonneg fun j' _ => add_nonneg (hCB_nn i' j') (abs_nonneg _))
        (Finset.mem_univ i)))
  set L0 : ℝ := 1 + |ξ 0| + |ξ 1| + ρ₀
  have hL0_nn : 0 ≤ L0 := by positivity
  set Dtot : ℕ := D1 + D2 + (m + 1)
  obtain ⟨CE, hCE_nn, hCE⟩ := exp_poly_bound (by positivity : 0 < 2 * ρ₀) Dtot
  obtain ⟨Csp, hCsp_nn, hCsp⟩ := exp_superpoly_bound hρ₀ (by positivity : 0 < r₀ / 2) 1
  set C_in : ℝ := 9 * (2 * CBM) * (L0 * C1 + L0 * C2 + C1 * C2) +
    (4 * (L0 ^ 2) + ρ₀ ^ 2) * CBM
  set C_out : ℝ := 9 * (2 * CBM) * C2 * C1 + |QB|
  set C_err : ℝ := max (C_in * CE) (C_out * CE * Csp)
  have hC_err_nn : 0 ≤ C_err := le_trans (by positivity : 0 ≤ C_in * CE) (le_max_left _ _)
  refine ⟨C_err, hC_err_nn, fun s hs hss x hx => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  have hs_δ' : s / 2 < δ := by linarith
  have hs_rg' : s / 2 + r₀ < r_g := by linarith
  let v1 := wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s
  let v2 := wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s
  let fAct : R3 → ℂ := fun z => ∑ i : Fin 3, ∑ j : Fin 3,
    anisoRealToC B z i j * dirDeriv b3 i v2 z * dirDeriv b3 j v1 z
  let fMod : R3 → ℂ := fun z =>
    (((s ^ (2 * m) * ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (z 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
      (chiBump (s⁻¹ • (proj2 z - x₀))) ^ 2 *
      Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (z 2 + L / 2)))) * QB : ℝ)) : ℂ)
  change ‖fAct x - fMod x‖ ≤ _
  have hv1_sm : ContDiff ℝ 2 v1 := (contDiff_wkbQuasimode ..).of_le (by simp)
  have hv2_sm : ContDiff ℝ 2 v2 := (contDiff_wkbQuasimode ..).of_le (by simp)
  have hfAct_cont : Continuous fAct := by
    have hBc : ∀ i j : Fin 3, Continuous (fun z : R3 => anisoRealToC B z i j) := fun i j =>
      Complex.continuous_ofReal.comp (hB i j).continuous
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hBc i j).mul (continuous_dirDeriv b3 i hv2_sm)).mul (continuous_dirDeriv b3 j hv1_sm)
  have hfMod_cont : Continuous fMod := by
    have hchi : Continuous (fun z : R3 => chiBump (s⁻¹ • (proj2 z - x₀))) :=
      chiBump.continuous.comp ((contDiff_proj2.continuous.sub continuous_const).const_smul s⁻¹)
    have hx2 : Continuous (fun z : R3 => z 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    exact Complex.continuous_ofReal.comp (by fun_prop)
  have hdiff_supp : ∀ z : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 z - x₀)‖ →
      ‖fAct z - fMod z‖ = 0 := fun z hz =>
    wkbQuasimode_norm_supp_closure hs (hfAct_cont.sub hfMod_cont).norm (fun z' hz' => by
      have hv1_0 : v1 =ᶠ[𝓝 z'] (fun _ => 0) := by
        have hopen : IsOpen {w : R3 | (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 w - x₀)‖} :=
          isOpen_lt continuous_const (((contDiff_proj2.continuous.sub continuous_const).const_smul
            s⁻¹).norm)
        filter_upwards [hopen.mem_nhds hz'] with w hw
        unfold v1 wkbQuasimode wkbMode
        have h0 : ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
            (Complex.exp (wkbPhase L x₀ ξ ρ₀ s w) *
              (wkbSeq A₁ p₀ ξ ρ₀ n).eval (s⁻¹ • (proj2 w - x₀)) ((s ^ 2)⁻¹ * (w 2 + L / 2))) = 0 :=
          Finset.sum_eq_zero fun n _ => by
            rw [(wkbSeq A₁ p₀ ξ ρ₀ n).eval_zero_of_norm_ge hw.le, mul_zero, mul_zero]
        rw [h0, mul_zero]
      have hf1 : fAct z' = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [dirDeriv_eq_of_eventuallyEq j hv1_0]; unfold dirDeriv; simp
      have hf2 : fMod z' = 0 := by
        have hchi0 : chiBump (s⁻¹ • (proj2 z' - x₀)) = 0 :=
          chiBump.zero_of_le_dist (by simpa [chiBump, dist_zero_right] using hz'.le)
        dsimp only [fMod]; rw [hchi0]; simp
      change ‖fAct z' - fMod z'‖ = 0
      rw [hf1, hf2, sub_zero, norm_zero]) z hz
  have hx2_pos : 0 < x 2 + L / 2 := by
    have h2 := hx 2
    have hi : ⟪b3 2, x⟫ = x 2 := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hi] at h2; linarith [h2.1]
  set y : R2 := s⁻¹ • (proj2 x - x₀)
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) hx2_pos.le
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith
  by_cases hy : ‖y‖ ≤ 1 / 2
  · by_cases hzone : x 2 + L / 2 < r₀ / 2
    · -- Zone A: 0 < x₂ + L/2 < r₀/2 (interior, η ≡ 1, exact B Taylor + WKB lead match)
      have hxr : x 2 - (-L / 2) ≤ r₀ := by linarith
      have hx0 : 0 ≤ x 2 - (-L / 2) := by linarith
      have hx_ball : x ∈ Metric.ball p₀ r_g := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 := norm_pt3_sub_le (proj2 x) x₀ (x 2) (-L / 2)
        rw [pt3_proj2] at h1
        have hpx : ‖proj2 x - x₀‖ ≤ s / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div,
            div_le_iff₀ hs] at hy
          linarith
        have hz_abs : |x 2 - (-L / 2)| ≤ r₀ := by rw [abs_of_nonneg hx0]; exact hxr
        linarith
      have hB_tay : ∀ i j : Fin 3,
          |B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀| ≤
            CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) := fun i j => by
        have h := hCB i j s hs hs1 hs_δ' x hy hx0 hxr
        have hrew : x 2 - (-L / 2) = x 2 + L / 2 := by ring
        rw [hrew] at h
        exact h.trans (by gcongr; exact hCB_le i j)
      have hB_abs : ∀ i j : Fin 3,
          |B x i j| ≤ 2 * CBM * s ^ (2 * m) * (1 + t) ^ (m + 1) := fun i j => by
        have htay := hB_tay i j
        have h2 : |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z i j) p₀| ≤
            CBM * s ^ (2 * m) * (1 + t) ^ (m + 1) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have htm1 : t ^ m / (Nat.factorial m : ℝ) ≤ (1 + t) ^ (m + 1) :=
            (div_le_self (pow_nonneg ht_nn _) (Nat.one_le_cast.mpr (Nat.factorial_pos m))).trans
              ((pow_le_pow_left₀ ht_nn (by linarith) m).trans
                (pow_le_pow_right₀ h1t (Nat.le_succ m)))
          calc _ ≤ s ^ (2 * m) * (1 + t) ^ (m + 1) * CBM :=
                mul_le_mul (mul_le_mul_of_nonneg_left htm1 (pow_nonneg hs.le _))
                  (hB0_le i j) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have htri : |B x i j| ≤ |B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
            iterDirDerivR 2 m (fun z => B z i j) p₀| +
            |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀| := by
          simpa [sub_add_cancel] using abs_add_le
            (B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀)
            (s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀)
        have hsp : s ^ (2 * m + 1) ≤ s ^ (2 * m) :=
          pow_le_pow_of_le_one hs.le hs1 (Nat.le_succ _)
        have htay' : CBM * s ^ (2 * m + 1) * (1 + t) ^ (m + 1) ≤
            CBM * s ^ (2 * m) * (1 + t) ^ (m + 1) := by gcongr
        linarith
      exact wkb_bilinear_zoneA_bound A₁ A₂ B hρ₀ hr₀ m K hCBM_nn hC1_nn hC2_nn hCE_nn
        hs hs1 hx2_pos (hB_bng x hx_ball) hB_tay hB_abs
        (fun j => (hC1 s hs hs1 x hx2_pos.le j).2 hx2_pos hzone)
        (fun i => (hC2 s hs hs1 x hx2_pos.le i).2 hx2_pos hzone)
        (hCE t ht_nn) rfl rfl (le_max_left _ _)
    · -- Zone B: x 2 + L/2 ≥ r₀/2, super-polynomial decay kills s⁻⁴!
      have ht_big : (r₀ / 2) / s ^ 2 ≤ t := by
        have hge : r₀ / 2 ≤ x 2 + L / 2 := le_of_not_gt hzone
        dsimp [t]; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hge (by positivity)
      exact wkb_bilinear_zoneB_bound A₁ A₂ B hr₀ m K hCBM_nn hC1_nn hC2_nn hCE_nn hCsp_nn
        hs hx2_pos
        (fun hxr i j => by
          have h := hCB i j s hs hs1 hs_δ' x hy (by linarith only [hx2_pos])
            (by linarith only [hxr])
          have hrew : x 2 - (-L / 2) = x 2 + L / 2 := by ring
          rw [hrew] at h
          have htay : |B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀| ≤
              CBM * s ^ (2 * m) * (1 + t) ^ (m + 1) := by
            have hsp : s ^ (2 * m + 1) ≤ s ^ (2 * m) :=
              pow_le_pow_of_le_one hs.le hs1 (Nat.le_succ _)
            exact h.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul (hCB_le i j) hsp (pow_nonneg hs.le _) hCBM_nn) (by positivity))
          have h2 : |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀| ≤
              CBM * s ^ (2 * m) * (1 + t) ^ (m + 1) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            have htm1 : t ^ m / (Nat.factorial m : ℝ) ≤ (1 + t) ^ (m + 1) :=
              (div_le_self (pow_nonneg ht_nn _)
                (Nat.one_le_cast.mpr (Nat.factorial_pos m))).trans
                ((pow_le_pow_left₀ ht_nn (by linarith only) m).trans
                  (pow_le_pow_right₀ h1t (Nat.le_succ m)))
            exact (mul_le_mul (mul_le_mul_of_nonneg_left htm1 (pow_nonneg hs.le _))
              (hB0_le i j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htri : |B x i j| ≤ |B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
              iterDirDerivR 2 m (fun z => B z i j) p₀| +
              |s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
                iterDirDerivR 2 m (fun z => B z i j) p₀| := by
            simpa [sub_add_cancel] using abs_add_le
              (B x i j - s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
                iterDirDerivR 2 m (fun z => B z i j) p₀)
              (s ^ (2 * m) * (t ^ m / (Nat.factorial m : ℝ)) *
                iterDirDerivR 2 m (fun z => B z i j) p₀)
          linarith only [htri, htay, h2])
        (fun j => (hC1 s hs hs1 x hx2_pos.le j).1)
        (fun i => (hC2 s hs hs1 x hx2_pos.le i).1)
        (hCE t ht_nn) (hCsp s hs hs1 t ht_big) rfl (le_max_right _ _)
  · rw [hdiff_supp x (le_of_not_ge hy)]; positivity

/-- **Unified `O(s)` Bilinear WKB Asymptotic Expansion (All Orders `m ≥ 0`):**
for any smooth real tensor `B` block-diagonal on `B(p₀, r_g)` whose normal derivatives of orders
`k < m` vanish on `B(x₀, δ) × {-L/2}`, pairing `v₂ = wkbQuasimode A₂ (-ξ)` with
`v₁ = wkbQuasimode A₁ (+ξ)` satisfies
`s^{-2m} ∫_{Q_L} ∑ B_{ij} (∂_i v₂)(∂_j v₁) = (chiIntegral2D / (2 ρ₀)^{m+1}) Q_B + O(s)`. -/
theorem wkb_bilinear_asymptotic_bound {A₁ A₂ B : AnisoMatR 3}
    (hB : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    {L : ℝ} (hL : 0 < L) {x₀ ξ : R2} {ρ₀ r_g r₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hδ : 0 < δ) (_hr₀L : r₀ < L)
    (hB_bng : ∀ x ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g,
      B x 0 2 = 0 ∧ B x 1 2 = 0 ∧ B x 2 0 = 0 ∧ B x 2 1 = 0)
    (m K : ℕ)
    (hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => B x i j) (pt3 x' (-L / 2)) = 0)
    {s_max : ℝ} (hs_le1 : s_max ≤ 1) (hs_δ : s_max / 2 < δ) (hs_rg : s_max / 2 + r₀ < r_g)
    (hs_box0 : s_max / 2 < L / 2 - |x₀ 0|) (hs_box1 : s_max / 2 < L / 2 - |x₀ 1|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max →
      ‖(((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j *
              dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
              dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x) -
        (((chiIntegral2D / (2 * ρ₀) ^ (m + 1) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) (pt3 x₀ (-L / 2)) *
                ξ α * ξ β) +
            iterDirDerivR 2 m (fun x => B x 2 2) (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) : ℝ) : ℂ))‖ ≤
        C * s := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set QB : ℝ := (∑ α : Fin 2, ∑ β : Fin 2,
      iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
    iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2
  obtain ⟨C_err, hC_err_nn, hpt_err⟩ := wkb_bilinear_pointwise_diff_bound (A₁ := A₁) (A₂ := A₂)
    hB hρ₀ hr₀ hδ hB_bng m K hB_van hs_le1 hs_δ hs_rg
  obtain ⟨Ctail, hCtail_nn, hCtail⟩ := laplace_tail_bound (by positivity : 0 < 2 * ρ₀) hL m
  set C_final : ℝ := C_err / (ρ₀ / 2) + chiIntegral2D * |QB| * Ctail
  refine ⟨C_final, by have := chiIntegral2D_pos; positivity, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  have hs_box0' : s / 2 < L / 2 - |x₀ 0| := by linarith
  have hs_box1' : s / 2 < L / 2 - |x₀ 1| := by linarith
  let v1 := wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s
  let v2 := wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s
  let fAct : R3 → ℂ := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
    anisoRealToC B x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x
  let fModR : R3 → ℝ := fun x =>
    s ^ (2 * m) * ((s ^ 4)⁻¹ * (((s ^ 2)⁻¹ * (x 2 + L / 2)) ^ m / (Nat.factorial m : ℝ)) *
      (chiBump (s⁻¹ • (proj2 x - x₀))) ^ 2 *
      Real.exp (-(2 * ρ₀) * ((s ^ 2)⁻¹ * (x 2 + L / 2)))) * QB
  let fMod : R3 → ℂ := fun x => ((fModR x : ℝ) : ℂ)
  have hv1_sm : ContDiff ℝ 2 v1 := (contDiff_wkbQuasimode ..).of_le (by simp)
  have hv2_sm : ContDiff ℝ 2 v2 := (contDiff_wkbQuasimode ..).of_le (by simp)
  have hfAct_cont : Continuous fAct := by
    have hBc : ∀ i j : Fin 3, Continuous (fun x : R3 => anisoRealToC B x i j) := fun i j =>
      Complex.continuous_ofReal.comp (hB i j).continuous
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hBc i j).mul (continuous_dirDeriv b3 i hv2_sm)).mul (continuous_dirDeriv b3 j hv1_sm)
  have hfModR_cont : Continuous fModR := by
    have hchi : Continuous (fun x : R3 => chiBump (s⁻¹ • (proj2 x - x₀))) :=
      chiBump.continuous.comp ((contDiff_proj2.continuous.sub continuous_const).const_smul s⁻¹)
    have hx2 : Continuous (fun x : R3 => x 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    fun_prop
  have hfMod_cont : Continuous fMod := Complex.continuous_ofReal.comp hfModR_cont
  -- Exact value of ∫ fMod
  have hint_Mod : ∫ x in boxSetND b3 L, fMod x =
      (((s ^ (2 * m) * (chiIntegral2D *
        ∫ t in (0 : ℝ)..(L / s ^ 2),
          (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * ρ₀) * t)) * QB : ℝ)) : ℂ) := by
    have hof : ∫ x in boxSetND b3 L, fMod x = ((∫ x in boxSetND b3 L, fModR x : ℝ) : ℂ) :=
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (integrableOn_boxSetND_real hfModR_cont)
    rw [hof]; congr 1
    dsimp only [fModR]
    rw [integral_mul_const, integral_const_mul,
      wkb_model_integral_eq hL m hs hs_box0' hs_box1']
  -- Support and continuity of ‖fAct - fMod‖
  have hdiff_cont : Continuous (fun x : R3 => ‖fAct x - fMod x‖) :=
    (hfAct_cont.sub hfMod_cont).norm
  have hdiff_supp : ∀ x : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
      ‖fAct x - fMod x‖ = 0 := fun x hx =>
    wkbQuasimode_norm_supp_closure hs hdiff_cont (fun z hz => by
      have hv1_0 : v1 =ᶠ[𝓝 z] (fun _ => 0) := by
        have hopen : IsOpen {w : R3 | (1 / 2 : ℝ) < ‖s⁻¹ • (proj2 w - x₀)‖} :=
          isOpen_lt continuous_const (((contDiff_proj2.continuous.sub continuous_const).const_smul
            s⁻¹).norm)
        filter_upwards [hopen.mem_nhds hz] with w hw
        unfold v1 wkbQuasimode wkbMode
        have h0 : ∑ n ∈ Finset.range (K + 1), ((s ^ n : ℝ) : ℂ) *
            (Complex.exp (wkbPhase L x₀ ξ ρ₀ s w) *
              (wkbSeq A₁ p₀ ξ ρ₀ n).eval (s⁻¹ • (proj2 w - x₀)) ((s ^ 2)⁻¹ * (w 2 + L / 2))) = 0 :=
          Finset.sum_eq_zero fun n _ => by
            rw [(wkbSeq A₁ p₀ ξ ρ₀ n).eval_zero_of_norm_ge hw.le, mul_zero, mul_zero]
        rw [h0, mul_zero]
      have hf1 : fAct z = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [dirDeriv_eq_of_eventuallyEq j hv1_0]; unfold dirDeriv; simp
      have hf2 : fMod z = 0 := by
        have hchi0 : chiBump (s⁻¹ • (proj2 z - x₀)) = 0 :=
          chiBump.zero_of_le_dist (by simpa [chiBump, dist_zero_right] using hz.le)
        dsimp only [fMod, fModR]; rw [hchi0]; simp
      rw [hf1, hf2, sub_zero, norm_zero]) x hx
  -- Integrate ‖fAct - fMod‖ over Q_L via boxSetND_parab_integral_bound
  have hint_diff : ‖(∫ x in boxSetND b3 L, fAct x) - (∫ x in boxSetND b3 L, fMod x)‖ ≤
      (C_err / (ρ₀ / 2)) * s ^ (2 * m + 1) := by
    rw [← integral_sub (integrableOn_boxSetND_of_continuous b3 L hfAct_cont)
      (integrableOn_boxSetND_of_continuous b3 L hfMod_cont)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd := boxSetND_parab_integral_bound hL hs (by positivity : 0 < ρ₀ / 2)
      (by positivity) hs_box0' hs_box1' hdiff_cont (fun _ => norm_nonneg _) hdiff_supp
      (fun x hx => hpt_err s hs hss x hx)
    refine hbd.trans_eq ?_
    have hs0 : s ≠ 0 := hs.ne'
    have hs20 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
    have hs4 : s ^ 4 = s * s ^ 2 * s := by ring
    calc C_err * s ^ (2 * m) * s⁻¹ * (s ^ 2)⁻¹ * s ^ 4 / (ρ₀ / 2)
        = (C_err / (ρ₀ / 2)) * (s ^ (2 * m) * s) * (s * s⁻¹) * (s ^ 2 * (s ^ 2)⁻¹) := by
          rw [hs4]; ring
      _ = (C_err / (ρ₀ / 2)) * s ^ (2 * m + 1) := by
          rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs20, pow_succ s (2 * m)]; ring
  -- Combine integral error with Laplace tail error
  set L_val : ℝ := chiIntegral2D / (2 * ρ₀) ^ (m + 1) * QB
  have hMod_div : (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ * (∫ x in boxSetND b3 L, fMod x) -
      ((L_val : ℝ) : ℂ) =
      (((chiIntegral2D * QB *
        ((∫ t in (0 : ℝ)..(L / s ^ 2),
            (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * ρ₀) * t)) -
          ((2 * ρ₀) ^ (m + 1))⁻¹) : ℝ)) : ℂ) := by
    rw [hint_Mod, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    have hLval : L_val = chiIntegral2D * ((2 * ρ₀) ^ (m + 1))⁻¹ * QB := by
      dsimp only [L_val]; rw [div_eq_mul_inv]
    have hsm0 : (s ^ (2 * m))⁻¹ * s ^ (2 * m) = 1 := inv_mul_cancel₀ (pow_pos hs (2 * m)).ne'
    rw [hLval]
    calc (s ^ (2 * m))⁻¹ * (s ^ (2 * m) * (chiIntegral2D *
            ∫ t in (0 : ℝ)..(L / s ^ 2),
              (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * ρ₀) * t)) * QB) -
          chiIntegral2D * ((2 * ρ₀) ^ (m + 1))⁻¹ * QB
        = ((s ^ (2 * m))⁻¹ * s ^ (2 * m)) * (chiIntegral2D *
            (∫ t in (0 : ℝ)..(L / s ^ 2),
              (t ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * ρ₀) * t)) * QB) -
          chiIntegral2D * ((2 * ρ₀) ^ (m + 1))⁻¹ * QB := by ring
      _ = _ := by rw [hsm0, one_mul]; ring
  have htri : (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ * (∫ x in boxSetND b3 L, fAct x) - ((L_val : ℝ) : ℂ) =
      (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ * ((∫ x in boxSetND b3 L, fAct x) -
        (∫ x in boxSetND b3 L, fMod x)) +
      ((((s ^ (2 * m) : ℝ) : ℂ))⁻¹ * (∫ x in boxSetND b3 L, fMod x) - ((L_val : ℝ) : ℂ)) := by
    ring
  rw [htri]
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
        ((∫ x in boxSetND b3 L, fAct x) - (∫ x in boxSetND b3 L, fMod x))‖ ≤
      (C_err / (ρ₀ / 2)) * s := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)]
    calc _ ≤ (s ^ (2 * m))⁻¹ * ((C_err / (ρ₀ / 2)) * s ^ (2 * m + 1)) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity)
      _ = (C_err / (ρ₀ / 2)) * s * ((s ^ (2 * m))⁻¹ * s ^ (2 * m)) := by rw [pow_succ]; ring
      _ = (C_err / (ρ₀ / 2)) * s := by rw [inv_mul_cancel₀ (pow_pos hs _).ne', mul_one]
  have ht2 : ‖(((s ^ (2 * m) : ℝ) : ℂ))⁻¹ * (∫ x in boxSetND b3 L, fMod x) -
        ((L_val : ℝ) : ℂ)‖ ≤ (chiIntegral2D * |QB| * Ctail) * s := by
    rw [hMod_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos chiIntegral2D_pos]
    calc _ ≤ chiIntegral2D * |QB| * (Ctail * s) :=
          mul_le_mul_of_nonneg_left (hCtail s hs hs1) (by have := chiIntegral2D_pos; positivity)
      _ = _ := by ring
  dsimp only [C_final]; linarith

/-- Boundary trace agreement on all 6 faces of `∂Q_L`. -/
def HasSameBdryTrace (L : ℝ) (u g : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = g (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = g (boxPoint b3 j (-L / 2) y)

/-- Equal anisotropic Dirichlet-to-Neumann maps on `Q_L` (`Λ_{A₁} = Λ_{A₂}`):
every smooth boundary datum `g` admits `C²` solutions `u₁, u₂` of `div(A_r ∇u_r) = 0` on `Q_L`
with `u_r|_{∂Q_L} = g`, and their outward conormal fluxes agree against every `C²` test `w`. -/
def HasEqualAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g : R3 → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
    (∃ u₁ : R3 → ℂ, ContDiff ℝ 2 u₁ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) ∧
      HasSameBdryTrace L u₁ g) ∧
    (∃ u₂ : R3 → ℂ, ContDiff ℝ 2 u₂ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) ∧
      HasSameBdryTrace L u₂ g) ∧
    (∀ (u₁ u₂ w : R3 → ℂ), ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ → ContDiff ℝ 2 w →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) →
      HasSameBdryTrace L u₁ g → HasSameBdryTrace L u₂ g →
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₁) w u₁ =
        boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) w u₂)

private lemma boxAnisoOutwardFluxND_congr_left {L : ℝ} {A : AnisoMat 3} {w₁ w₂ u : R3 → ℂ}
    (h : HasSameBdryTrace L w₁ w₂) :
    boxAnisoOutwardFluxND b3 L A w₁ u = boxAnisoOutwardFluxND b3 L A w₂ u := by
  unfold boxAnisoOutwardFluxND
  refine Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
  obtain ⟨hp, hn⟩ := h i y hy
  rw [hp, hn]

/-- Equal DtN implies equal bilinear Dirichlet energies for solution pairs with shared traces. -/
theorem hasEqualAnisoDtN_energy_eq {L : ℝ} (hL : 0 < L) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x i j))
    (hdtn : HasEqualAnisoDtN L A₁ A₂) {g₁ g₂ : R3 → ℂ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    {u₁p u₁m u₂p u₂m : R3 → ℂ}
    (hu₁p : ContDiff ℝ 2 u₁p) (hu₁m : ContDiff ℝ 2 u₁m)
    (hu₂p : ContDiff ℝ 2 u₂p) (hu₂m : ContDiff ℝ 2 u₂m)
    (hp₁p : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁p x = 0)
    (hp₂p : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂p x = 0)
    (ht₁p : HasSameBdryTrace L u₁p g₁) (ht₂p : HasSameBdryTrace L u₂p g₁)
    (ht₁m : HasSameBdryTrace L u₁m g₂) (ht₂m : HasSameBdryTrace L u₂m g₂) :
    ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC A₁ x i j * dirDeriv b3 i u₁m x * dirDeriv b3 j u₁p x =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC A₂ x i j * dirDeriv b3 i u₂m x * dirDeriv b3 j u₂p x := by
  have hAc₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A₁ x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA₁ i j)
  have hAc₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A₂ x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA₂ i j)
  have hg1 := box_aniso_greens_first_identity_ND b3 hL hAc₁ hu₁m hu₁p
  have hg2 := box_aniso_greens_first_identity_ND b3 hL hAc₂ hu₂m hu₂p
  have he1 : ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC A₁ x i j * dirDeriv b3 i u₁m x * dirDeriv b3 j u₁p x =
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₁) u₁m u₁p := by
    rw [← hg1]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
      rw [hp₁p x hx, mul_zero, zero_add]
  have he2 : ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC A₂ x i j * dirDeriv b3 i u₂m x * dirDeriv b3 j u₂p x =
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) u₂m u₂p := by
    rw [← hg2]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
      rw [hp₂p x hx, mul_zero, zero_add]
  have htr : HasSameBdryTrace L u₁m u₂m := fun j y hy =>
    ⟨(ht₁m j y hy).1.trans (ht₂m j y hy).1.symm, (ht₁m j y hy).2.trans (ht₂m j y hy).2.symm⟩
  rw [he1, he2, (hdtn g₁ hg₁).2.2 u₁p u₂p u₁m hu₁p hu₂p hu₁m hp₁p hp₂p ht₁p ht₂p,
    boxAnisoOutwardFluxND_congr_left htr]

/-- Equal DtN implies Alessandrini orthogonality `∫_{Q_L} (A₁ - A₂) ∇u₂ · ∇u₁ = 0`. -/
theorem hasEqualAnisoDtN_alessandrini_zero {L : ℝ} (hL : 0 < L) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x i j))
    (hS₂ : ∀ x, (A₂ x).IsSymm)
    (hdtn : HasEqualAnisoDtN L A₁ A₂) {g₁ : R3 → ℂ} (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hp₁ : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0)
    (hp₂ : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0)
    (ht₁ : HasSameBdryTrace L u₁ g₁) :
    ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC (fun y => A₁ y - A₂ y) x i j *
          dirDeriv b3 i u₂ x * dirDeriv b3 j u₁ x = 0 := by
  have hAc₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A₁ x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA₁ i j)
  have hAc₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A₂ x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA₂ i j)
  have hS₂c : IsAnisoSymm (anisoRealToC A₂) := fun x i j => by
    unfold anisoRealToC; congr 1
    have h := congrFun (congrFun (hS₂ x) j) i; simpa [Matrix.transpose_apply] using h
  have hal := box_aniso_alessandrini_identity_ND b3 hL hAc₁ hAc₂ hS₂c hu₁ hu₂ hp₁ hp₂
  have hsub_eq : (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC (fun y => A₁ y - A₂ y) x i j * dirDeriv b3 i u₂ x * dirDeriv b3 j u₁ x) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        (anisoRealToC A₁ x i j - anisoRealToC A₂ x i j) *
          dirDeriv b3 i u₂ x * dirDeriv b3 j u₁ x :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp [anisoRealToC]
  rw [hsub_eq, hal]
  obtain ⟨u2t, hu2t, hp2t, ht2t⟩ := (hdtn g₁ hg₁).2.1
  have h1 := (hdtn g₁ hg₁).2.2 u₁ u2t u₂ hu₁ hu2t hu₂ hp₁ hp2t ht₁ ht2t
  have hsym_flux : boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) u₂ u2t =
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) u2t u₂ := by
    have hg1 := box_aniso_greens_first_identity_ND b3 hL hAc₂ hu₂ hu2t
    have hg2 := box_aniso_greens_first_identity_ND b3 hL hAc₂ hu2t hu₂
    rw [← hg1, ← hg2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
    rw [hp2t x hx, hp₂ x hx, mul_zero, mul_zero, zero_add, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS₂c x j i]; ring
  have htr : HasSameBdryTrace L u2t u₁ := fun j y hy =>
    ⟨(ht2t j y hy).1.trans (ht₁ j y hy).1.symm, (ht2t j y hy).2.trans (ht₁ j y hy).2.symm⟩
  rw [h1, hsym_flux, boxAnisoOutwardFluxND_congr_left htr, sub_self]

private lemma divAnisoOpND_sub {A : AnisoMat 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A x i j))
    {u v : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 A (fun z => u z - v z) x = divAnisoOpND b3 A u x - divAnisoOpND b3 A v x := by
  let c : Fin 2 → ℂ := ![1, -1]
  let f : Fin 2 → R3 → ℂ := ![u, v]
  have hfun : (fun z => u z - v z) = fun z => ∑ k : Fin 2, c k * f k z :=
    funext fun z => by simp [Fin.sum_univ_two, c, f]; ring
  rw [hfun, divAnisoOpND_finset_sum_const_mul Finset.univ hA c f
    (fun k _ => by fin_cases k <;> assumption) x]
  simp [Fin.sum_univ_two, c, f]; ring

/-- Bilinear perturbation estimate replacing exact solutions `(u₁, u₂)` by quasimodes `(v₁, v₂)`
with the same boundary trace, controlled by `aniso_box_H1_apriori_est`. -/
theorem aniso_bilinear_perturbation_bound {L c_min C_max M_B : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hMB_nn : 0 ≤ M_B)
    {A₁ A₂ B : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x i j))
    (hB : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => B x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B)
    {u₁ v₁ u₂ v₂ : R3 → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hv₁ : ContDiff ℝ 2 v₁)
    (hu₂ : ContDiff ℝ 2 u₂) (hv₂ : ContDiff ℝ 2 v₂)
    (hp₁ : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0)
    (hp₂ : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0)
    (ht₁ : HasSameBdryTrace L u₁ v₁) (ht₂ : HasSameBdryTrace L u₂ v₂)
    {G₁ G₂ R₁ R₂ : ℝ} (hG₁_nn : 0 ≤ G₁) (hG₂_nn : 0 ≤ G₂) (hR₁_nn : 0 ≤ R₁) (hR₂_nn : 0 ≤ R₂)
    (hGv1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v₁ x‖ ^ 2 ≤ G₁)
    (hGv2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v₂ x‖ ^ 2 ≤ G₂)
    (hRes1 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₁) v₁ x‖ ^ 2 ≤ R₁)
    (hRes2 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₂) v₂ x‖ ^ 2 ≤ R₂) :
    ‖(∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i u₂ x * dirDeriv b3 j u₁ x) -
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j v₁ x)‖ ≤
      3 * M_B * (Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) * Real.sqrt G₁ +
        Real.sqrt G₂ * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁) +
        Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) *
          Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁)) := by
  let w₁ : R3 → ℂ := fun x => u₁ x - v₁ x
  let w₂ : R3 → ℂ := fun x => u₂ x - v₂ x
  have hw₁ : ContDiff ℝ 2 w₁ := hu₁.sub hv₁
  have hw₂ : ContDiff ℝ 2 w₂ := hu₂.sub hv₂
  have hAc₁ : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => anisoRealToC A₁ x i j) := fun i j =>
    (Complex.ofRealCLM.contDiff.comp (hA₁ i j)).of_le (by norm_num)
  have hAc₂ : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => anisoRealToC A₂ x i j) := fun i j =>
    (Complex.ofRealCLM.contDiff.comp (hA₂ i j)).of_le (by norm_num)
  have hGw1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j w₁ x‖ ^ 2 ≤
      L ^ 2 / (12 * c_min ^ 2) * R₁ := by
    have hbdry1 : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        w₁ (boxPoint b3 j (L / 2) y) = 0 ∧ w₁ (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
      obtain ⟨hp, hn⟩ := ht₁ j y hy; exact ⟨sub_eq_zero.mpr hp, sub_eq_zero.mpr hn⟩
    have hap := aniso_box_H1_apriori_est hL hc_min hA₁ hE₁ hw₁ hbdry1
    have hres_eq : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₁) w₁ x‖ ^ 2 =
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₁) v₁ x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [divAnisoOpND_sub hAc₁ hu₁ hv₁ x, hp₁ x hx, zero_sub, norm_neg]
    rw [hres_eq] at hap
    exact hap.trans (mul_le_mul_of_nonneg_left hRes1 (by positivity))
  have hGw2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j w₂ x‖ ^ 2 ≤
      L ^ 2 / (12 * c_min ^ 2) * R₂ := by
    have hbdry2 : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        w₂ (boxPoint b3 j (L / 2) y) = 0 ∧ w₂ (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
      obtain ⟨hp, hn⟩ := ht₂ j y hy; exact ⟨sub_eq_zero.mpr hp, sub_eq_zero.mpr hn⟩
    have hap := aniso_box_H1_apriori_est hL hc_min hA₂ hE₂ hw₂ hbdry2
    have hres_eq : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₂) w₂ x‖ ^ 2 =
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₂) v₂ x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [divAnisoOpND_sub hAc₂ hu₂ hv₂ x, hp₂ x hx, zero_sub, norm_neg]
    rw [hres_eq] at hap
    exact hap.trans (mul_le_mul_of_nonneg_left hRes2 (by positivity))
  -- Cauchy-Schwarz for any pair (f, g) of C² functions
  have hpair_bd : ∀ {f g : R3 → ℂ} {Gf Gg : ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      0 ≤ Gf → 0 ≤ Gg →
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j f x‖ ^ 2 ≤ Gf) →
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j g x‖ ^ 2 ≤ Gg) →
      ‖∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖ ≤
        3 * M_B * (Real.sqrt Gf * Real.sqrt Gg) := fun {f g Gf Gg} hf hg hGf hGg hif hig => by
    let nf : R3 → ℝ := fun x => Real.sqrt (∑ i : Fin 3, ‖dirDeriv b3 i f x‖ ^ 2)
    let ng : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b3 j g x‖ ^ 2)
    have hnf_c : Continuous nf := by
      have := fun i => continuous_dirDeriv b3 i hf; fun_prop
    have hng_c : Continuous ng := by
      have := fun j => continuous_dirDeriv b3 j hg; fun_prop
    have hpt_le : ∀ x ∈ boxSetND b3 L,
        ‖∑ i : Fin 3, ∑ j : Fin 3, anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖ ≤
          3 * M_B * (nf x * ng x) := fun x hx => by
      have hcs3 : ∀ a : Fin 3 → ℝ, (∀ k, 0 ≤ a k) →
          ∑ k : Fin 3, a k ≤ Real.sqrt 3 * Real.sqrt (∑ k : Fin 3, a k ^ 2) := fun a ha => by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        refine Real.le_sqrt_of_sq_le ?_
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 2 - a 0)]
      have h1 : ‖∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖ ≤
          M_B * (∑ i : Fin 3, ‖dirDeriv b3 i f x‖) * (∑ j : Fin 3, ‖dirDeriv b3 j g x‖) := by
        calc ‖∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖
            ≤ ∑ i : Fin 3, ‖∑ j : Fin 3,
                anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
                M_B * ‖dirDeriv b3 i f x‖ * ‖dirDeriv b3 j g x‖ := by
              refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, norm_mul, anisoRealToC, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB_bd x hx i j) (norm_nonneg _)) (norm_nonneg _)
          _ = M_B * (∑ i : Fin 3, ‖dirDeriv b3 i f x‖) * (∑ j : Fin 3, ‖dirDeriv b3 j g x‖) := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      have hsf := hcs3 (fun i => ‖dirDeriv b3 i f x‖) (fun _ => norm_nonneg _)
      have hsg := hcs3 (fun j => ‖dirDeriv b3 j g x‖) (fun _ => norm_nonneg _)
      calc ‖∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖
          ≤ M_B * (∑ i : Fin 3, ‖dirDeriv b3 i f x‖) * (∑ j : Fin 3, ‖dirDeriv b3 j g x‖) := h1
        _ ≤ M_B * (Real.sqrt 3 * nf x) * (Real.sqrt 3 * ng x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsf hMB_nn) hsg
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = (Real.sqrt 3 * Real.sqrt 3) * M_B * (nf x * ng x) := by ring
        _ = 3 * M_B * (nf x * ng x) := by rw [Real.mul_self_sqrt (by norm_num)]
    have hnorm_c : Continuous (fun x : R3 => ‖∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖) := by
      have hBc : ∀ i j : Fin 3, Continuous (fun x : R3 => anisoRealToC B x i j) := fun i j =>
        Complex.continuous_ofReal.comp (hB i j).continuous
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hBc i j).mul (continuous_dirDeriv b3 i hf)).mul (continuous_dirDeriv b3 j hg)).norm
    have hint1 : ∫ x in boxSetND b3 L, ‖∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x‖ ≤
        3 * M_B * ∫ x in boxSetND b3 L, nf x * ng x := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_boxSetND_real hnorm_c)
        (integrableOn_boxSetND_real (continuous_const.mul (hnf_c.mul hng_c)))
        (measurableSet_boxSetND b3 L) hpt_le
    have hcs := sq_integral_mul_le_boxSetND b3 L hnf_c hng_c
    have hnf2 : ∫ x in boxSetND b3 L, nf x ^ 2 =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ‖dirDeriv b3 i f x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hng2 : ∫ x in boxSetND b3 L, ng x ^ 2 =
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j g x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hnf2, hng2] at hcs
    have hnn_int : 0 ≤ ∫ x in boxSetND b3 L, nf x * ng x :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_le : (∫ x in boxSetND b3 L, nf x * ng x) ^ 2 ≤ (Real.sqrt Gf * Real.sqrt Gg) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hGf, Real.sq_sqrt hGg]
      exact hcs.trans (mul_le_mul hif hig
        (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) hGf)
    have hlin : ∫ x in boxSetND b3 L, nf x * ng x ≤ Real.sqrt Gf * Real.sqrt Gg := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg Gf) (Real.sqrt_nonneg Gg)]
    exact (norm_integral_le_integral_norm _).trans
      (hint1.trans (mul_le_mul_of_nonneg_left hlin (by positivity)))
  -- Split Bilin(u₂, u₁) - Bilin(v₂, v₁) into 3 bilinear terms
  have hcont_bilin : ∀ {f g : R3 → ℂ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      Continuous (fun x : R3 => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i f x * dirDeriv b3 j g x) := fun hf hg => by
    have hBc : ∀ i j : Fin 3, Continuous (fun x : R3 => anisoRealToC B x i j) := fun i j =>
      Complex.continuous_ofReal.comp (hB i j).continuous
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hBc i j).mul (continuous_dirDeriv b3 i hf)).mul (continuous_dirDeriv b3 j hg)
  have hdu1 : ∀ j x, dirDeriv b3 j u₁ x = dirDeriv b3 j v₁ x + dirDeriv b3 j w₁ x := fun j x => by
    have h1 : dirDeriv b3 j w₁ x = dirDeriv b3 j u₁ x - dirDeriv b3 j v₁ x :=
      dirDeriv_sub b3 j (hu₁.differentiable (by norm_num) x) (hv₁.differentiable (by norm_num) x)
    linear_combination -h1
  have hdu2 : ∀ i x, dirDeriv b3 i u₂ x = dirDeriv b3 i v₂ x + dirDeriv b3 i w₂ x := fun i x => by
    have h2 : dirDeriv b3 i w₂ x = dirDeriv b3 i u₂ x - dirDeriv b3 i v₂ x :=
      dirDeriv_sub b3 i (hu₂.differentiable (by norm_num) x) (hv₂.differentiable (by norm_num) x)
    linear_combination -h2
  have hsplit : (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i u₂ x * dirDeriv b3 j u₁ x) -
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j v₁ x) =
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i w₂ x * dirDeriv b3 j v₁ x) +
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j w₁ x) +
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i w₂ x * dirDeriv b3 j w₁ x) := by
    have hi12 : IntegrableOn (fun x =>
        (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC B x i j * dirDeriv b3 i w₂ x * dirDeriv b3 j v₁ x) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j w₁ x))
        (boxSetND b3 L) :=
      integrableOn_boxSetND_of_continuous b3 L ((hcont_bilin hw₂ hv₁).add (hcont_bilin hv₂ hw₁))
    rw [← integral_sub (integrableOn_boxSetND_of_continuous b3 L (hcont_bilin hu₂ hu₁))
        (integrableOn_boxSetND_of_continuous b3 L (hcont_bilin hv₂ hv₁)),
      ← integral_add (integrableOn_boxSetND_of_continuous b3 L (hcont_bilin hw₂ hv₁))
        (integrableOn_boxSetND_of_continuous b3 L (hcont_bilin hv₂ hw₁)),
      ← integral_add hi12 (integrableOn_boxSetND_of_continuous b3 L (hcont_bilin hw₂ hw₁))]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    simp only [hdu1, hdu2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hb1 := hpair_bd hw₂ hv₁ (by positivity) hG₁_nn hGw2 hGv1
  have hb2 := hpair_bd hv₂ hw₁ hG₂_nn (by positivity) hGv2 hGw1
  have hb3 := hpair_bd hw₂ hw₁ (by positivity) (by positivity) hGw2 hGw1
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)).trans_eq (by ring)

/-- **Base Case (`m = 0`): Boundary Value Determination in 3D Boundary Normal Gauge:**
if smooth uniformly elliptic `A₁, A₂` are in boundary normal gauge on `B(p₀, r_g)` and share
their DtN map on `Q_L`, then `A₁ p₀ = A₂ p₀` at every interior point `p₀ = (x₀, -L/2)` of the
bottom face. -/
theorem aniso_bdry_value_determination_3D {L c_min C_max r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hA22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := by
    intro A hE
    have h := (hE p₀).2 (fun i : Fin 3 => if i = 2 then 1 else 0)
    have hsum : (∑ i : Fin 3, (if i = (2 : Fin 3) then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp
    have hdot : dotProduct (fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0)
        ((A p₀).mulVec (fun i : Fin 3 => if i = 2 then 1 else 0)) = A p₀ 2 2 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hsum, hdot] at h; linarith [h.1]
  have hA1_22 : 0 < A₁ p₀ 2 2 := hA22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := hA22_pos hE₂
  -- Key quadratic form equality for any nonzero ξ ∈ R2
  have hquad_eq : ∀ ξ : R2, ξ ≠ 0 →
      A₁ p₀ 2 2 * (∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β) =
      A₂ p₀ 2 2 * (∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * ξ α * ξ β) := by
    intro ξ hξ
    have hq_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < ∑ α : Fin 2, ∑ β : Fin 2, A p₀ α.castSucc β.castSucc * ξ α * ξ β := by
      intro A hE
      let v : Fin 3 → ℝ := ![ξ 0, ξ 1, 0]
      have h := (hE p₀).2 v
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, sq]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith only [hle, mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith only [hle, mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1)]
        exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
      have hdot : dotProduct v ((A p₀).mulVec v) =
          ∑ α : Fin 2, ∑ β : Fin 2, A p₀ α.castSucc β.castSucc * ξ α * ξ β := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, v]; ring
      rw [hdot] at h; nlinarith only [h.1, hv_pos, hc_min]
    set Q1 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β
    set Q2 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * ξ α * ξ β
    have hQ1 : 0 < Q1 := hq_pos hE₁
    have hQ2 : 0 < Q2 := hq_pos hE₂
    set ρ₁ : ℝ := Real.sqrt (Q1 / A₁ p₀ 2 2)
    set ρ₂ : ℝ := Real.sqrt (Q2 / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ1 hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ2 hA2_22)
    have heik1 : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q1 := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA1_22.le)]; field_simp [hA1_22.ne']
    have heik2 : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q2 := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ2.le hA2_22.le)]; field_simp [hA2_22.ne']
    have heik1_neg : A₁ p₀ 2 2 * ρ₁ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [heik1]; dsimp only [Q1]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    have heik2_neg : A₂ p₀ 2 2 * ρ₂ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [heik2]; dsimp only [Q2]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    -- Choose valid r₀ and s_max
    set r₀ : ℝ := min (r_g / 2) (L / 2)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set s_max : ℝ := min 1 (min (r_g / 2) (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)))
    have hs_max : 0 < s_max :=
      lt_min zero_lt_one (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
    have hs_le1 : s_max ≤ 1 := min_le_left _ _
    have hs_rg : s_max / 2 + r₀ < r_g := by
      have h1 : s_max ≤ r_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : r₀ ≤ r_g / 2 := min_le_left _ _
      linarith
    have hs_box0 : s_max / 2 < L / 2 - |x₀ 0| := by
      have h1 : s_max ≤ L / 2 - |x₀ 0| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hs_box1 : s_max / 2 < L / 2 - |x₀ 1| := by
      have h1 : s_max ≤ L / 2 - |x₀ 1| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    -- Asymptotic bounds at m = 0, K = 2 for A₁ and A₂
    obtain ⟨CA1, hCA1_nn, hCA1⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₁) (A₂ := A₁) (B := A₁)
      hA₁ hL hρ₁ hr₀ zero_lt_one hr₀L (fun x hx => by
        obtain ⟨a, b, c, d, _⟩ := hBNG₁ x hx; exact ⟨a, b, c, d⟩)
      0 2 (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)) hs_le1 (by linarith) hs_rg hs_box0 hs_box1
    obtain ⟨CA2, hCA2_nn, hCA2⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₂) (A₂ := A₂) (B := A₂)
      hA₂ hL hρ₂ hr₀ zero_lt_one hr₀L (fun x hx => by
        obtain ⟨a, b, c, d, _⟩ := hBNG₂ x hx; exact ⟨a, b, c, d⟩)
      0 2 (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)) hs_le1 (by linarith) hs_rg hs_box0 hs_box1
    -- H¹ and L² residual bounds at K = 2
    obtain ⟨G1p, hG1p_nn, hG1p⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₁ hr₀ 2 hs_le1 hs_box0 hs_box1
    obtain ⟨G1m, hG1m_nn, hG1m⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₁ hr₀ 2 hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨G2p, hG2p_nn, hG2p⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₂ hr₀ 2 hs_le1 hs_box0 hs_box1
    obtain ⟨G2m, hG2m_nn, hG2m⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₂ hr₀ 2 hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨R1p, hR1p_nn, hR1p⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₁ hr₀ hA1_22.ne' hBNG₁ heik1
      (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R1m, hR1m_nn, hR1m⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₁ hr₀ hA1_22.ne' hBNG₁
      heik1_neg (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2p, hR2p_nn, hR2p⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₂ hr₀ hA2_22.ne' hBNG₂ heik2
      (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2m, hR2m_nn, hR2m⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₂ hr₀ hA2_22.ne' hBNG₂
      heik2_neg (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    -- Uniform entrywise bound on A₁, A₂ over Q_L (from IsAnisoElliptic)
    have hM_ell : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        ∀ x : R3, ∀ i j : Fin 3, |A x i j| ≤ max C_max 0 := by
      intro A hE x i j
      have hC_nn : 0 ≤ C_max := by
        have h := (hE x).2 (fun k => if k = 0 then 1 else 0)
        have h1 : (∑ k : Fin 3, (if k = (0 : Fin 3) then (1 : ℝ) else 0) ^ 2) = 1 := by simp
        rw [h1] at h; linarith [h.1, h.2]
      have hsym := (hE x).1
      have hsym' : ∀ a b : Fin 3, A x b a = A x a b := fun a b => by
        have := congrFun (congrFun hsym a) b; simpa [Matrix.transpose_apply] using this
      have hup : ∀ v : Fin 3 → ℝ, dotProduct v ((A x).mulVec v) ≤ C_max * ∑ k, v k ^ 2 :=
        fun v => ((hE x).2 v).2
      have hlo : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((A x).mulVec v) := fun v =>
        le_trans (mul_nonneg hc_min.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ((hE x).2 v).1
      let ei : Fin 3 → ℝ := fun k => if k = i then 1 else 0
      let ej : Fin 3 → ℝ := fun k => if k = j then 1 else 0
      have h1 := hup (fun k => ei k + ej k)
      have h2 := hup (fun k => ei k - ej k)
      have h3 := hlo (fun k => ei k + ej k)
      have h4 := hlo (fun k => ei k - ej k)
      have hsum_pm : (∑ k : Fin 3, (ei k + ej k) ^ 2) + (∑ k : Fin 3, (ei k - ej k) ^ 2) = 4 := by
        have hpair : ∀ k, (ei k + ej k) ^ 2 + (ei k - ej k) ^ 2 = 2 * ei k ^ 2 + 2 * ej k ^ 2 :=
          fun _ => by ring
        rw [← Finset.sum_add_distrib]
        simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hei : ∑ k : Fin 3, ei k ^ 2 = 1 := by fin_cases i <;> simp [ei]
        have hej : ∑ k : Fin 3, ej k ^ 2 = 1 := by fin_cases j <;> simp [ej]
        rw [hei, hej]; ring
      have hdot_diff : dotProduct (fun k => ei k + ej k) ((A x).mulVec (fun k => ei k + ej k)) -
          dotProduct (fun k => ei k - ej k) ((A x).mulVec (fun k => ei k - ej k)) =
          4 * A x i j := by
        fin_cases i <;> fin_cases j <;>
          simp [dotProduct, Matrix.mulVec, ei, ej, Fin.sum_univ_three,
            hsym' 0 1, hsym' 0 2, hsym' 1 2] <;> ring
      have habs : |A x i j| ≤ C_max := by
        rw [abs_le]; constructor <;> nlinarith only [h1, h2, h3, h4, hsum_pm, hdot_diff]
      exact habs.trans (le_max_left _ _)
    set M_A : ℝ := max C_max 0
    set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
    set CP1 : ℝ := 3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt G1p +
      Real.sqrt G1m * Real.sqrt (κ * R1p) + Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p))
    set CP2 : ℝ := 3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt G2p +
      Real.sqrt G2m * Real.sqrt (κ * R2p) + Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p))
    set L1 : ℂ := ((chiIntegral2D / (2 * ρ₁) ^ 1 * (Q1 + A₁ p₀ 2 2 * ρ₁ ^ 2) : ℝ) : ℂ)
    set L2 : ℂ := ((chiIntegral2D / (2 * ρ₂) ^ 1 * (Q2 + A₂ p₀ 2 2 * ρ₂ ^ 2) : ℝ) : ℂ)
    have hL_eq : L1 = L2 := eq_of_norm_sub_le_mul_s hs_max
      (by positivity : 0 ≤ CA1 + CA2 + CP1 + CP2) fun s hs hss => by
        have hs1 : s ≤ 1 := hss.trans hs_le1
        have hgp_sm := contDiff_wkbBdryTrace L x₀ ξ r₀ hr₀ s
        have hgm_sm := contDiff_wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s
        obtain ⟨u1p, hu1p, hp1p, ht1p⟩ := (hdtn _ hgp_sm).1
        obtain ⟨u2p, hu2p, hp2p, ht2p⟩ := (hdtn _ hgp_sm).2.1
        obtain ⟨u1m, hu1m, hp1m, ht1m⟩ := (hdtn _ hgm_sm).1
        obtain ⟨u2m, hu2m, hp2m, ht2m⟩ := (hdtn _ hgm_sm).2.1
        have hs0' : s / 2 < L / 2 - |x₀ 0| := by linarith
        have hs1' : s / 2 < L / 2 - |x₀ 1| := by linarith
        have htr1p : HasSameBdryTrace L u1p (wkbQuasimode A₁ L x₀ ξ ρ₁ r₀ hr₀ 2 s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := ξ) ρ₁ hr₀ hr₀L 2
              hs hs0' hs1' j y hy
            exact ⟨(ht1p j y hy).1.trans hb.1.symm, (ht1p j y hy).2.trans hb.2.symm⟩
        have htr1m : HasSameBdryTrace L u1m (wkbQuasimode A₁ L x₀ (-ξ) ρ₁ r₀ hr₀ 2 s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := -ξ) ρ₁ hr₀ hr₀L 2
              hs hs0' hs1' j y hy
            exact ⟨(ht1m j y hy).1.trans hb.1.symm, (ht1m j y hy).2.trans hb.2.symm⟩
        have htr2p : HasSameBdryTrace L u2p (wkbQuasimode A₂ L x₀ ξ ρ₂ r₀ hr₀ 2 s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := ξ) ρ₂ hr₀ hr₀L 2
              hs hs0' hs1' j y hy
            exact ⟨(ht2p j y hy).1.trans hb.1.symm, (ht2p j y hy).2.trans hb.2.symm⟩
        have htr2m : HasSameBdryTrace L u2m (wkbQuasimode A₂ L x₀ (-ξ) ρ₂ r₀ hr₀ 2 s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := -ξ) ρ₂ hr₀ hr₀L 2
              hs hs0' hs1' j y hy
            exact ⟨(ht2m j y hy).1.trans hb.1.symm, (ht2m j y hy).2.trans hb.2.symm⟩
        have hen_eq := hasEqualAnisoDtN_energy_eq hL (fun i j => (hA₁ i j).of_le (by simp))
          (fun i j => (hA₂ i j).of_le (by simp)) hdtn hgp_sm hu1p hu1m hu2p hu2m hp1p hp2p
          ht1p ht2p ht1m ht2m
        set Eu : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₁ x i j * dirDeriv b3 i u1m x * dirDeriv b3 j u1p x
        set Eu2 : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₂ x i j * dirDeriv b3 i u2m x * dirDeriv b3 j u2p x
        set Ev1 : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₁ x i j * dirDeriv b3 i (wkbQuasimode A₁ L x₀ (-ξ) ρ₁ r₀ hr₀ 2 s) x *
            dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₁ r₀ hr₀ 2 s) x
        set Ev2 : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₂ x i j * dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₂ r₀ hr₀ 2 s) x *
            dirDeriv b3 j (wkbQuasimode A₂ L x₀ ξ ρ₂ r₀ hr₀ 2 s) x
        have hpert1 := aniso_bilinear_perturbation_bound hL hc_min (le_max_right C_max 0)
          (fun i j => (hA₁ i j).of_le (by simp)) (fun i j => (hA₁ i j).of_le (by simp))
          (fun i j => (hA₁ i j).of_le (by simp)) hE₁ hE₁ (fun x _ i j => hM_ell hE₁ x i j)
          hu1p ((contDiff_wkbQuasimode ..).of_le (by simp))
          hu1m ((contDiff_wkbQuasimode ..).of_le (by simp))
          hp1p hp1m htr1p htr1m hG1p_nn hG1m_nn (by positivity) (by positivity)
          (hG1p s hs hss) (hG1m s hs hss) (hR1p s hs hss) (hR1m s hs hss)
        have hpert2 := aniso_bilinear_perturbation_bound hL hc_min (le_max_right C_max 0)
          (fun i j => (hA₂ i j).of_le (by simp)) (fun i j => (hA₂ i j).of_le (by simp))
          (fun i j => (hA₂ i j).of_le (by simp)) hE₂ hE₂ (fun x _ i j => hM_ell hE₂ x i j)
          hu2p ((contDiff_wkbQuasimode ..).of_le (by simp))
          hu2m ((contDiff_wkbQuasimode ..).of_le (by simp))
          hp2p hp2m htr2p htr2m hG2p_nn hG2m_nn (by positivity) (by positivity)
          (hG2p s hs hss) (hG2m s hs hss) (hR2p s hs hss) (hR2m s hs hss)
        have hsq_pull : ∀ R : ℝ, 0 ≤ R →
            Real.sqrt (κ * (R * s ^ (2 * (2 - 1)))) = Real.sqrt (κ * R) * s := fun R hR => by
          rw [show κ * (R * s ^ (2 * (2 - 1))) = (κ * R) * s ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
        have hs2 : s * s ≤ s := by nlinarith only [hs, hs1]
        have hp1_s : ‖Eu - Ev1‖ ≤ CP1 * s := by
          refine hpert1.trans ?_
          rw [hsq_pull R1m hR1m_nn, hsq_pull R1p hR1p_nn]
          have hcoef : 0 ≤ 3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p)) := by positivity
          have hlast : 3 * M_A * (Real.sqrt (κ * R1m) * s * (Real.sqrt (κ * R1p) * s)) ≤
              3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p)) * s := by
            have hrew : 3 * M_A * (Real.sqrt (κ * R1m) * s * (Real.sqrt (κ * R1p) * s)) =
                (3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p))) * (s * s) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_left hs2 hcoef
          dsimp only [CP1]; linarith
        have hp2_s : ‖Eu2 - Ev2‖ ≤ CP2 * s := by
          refine hpert2.trans ?_
          rw [hsq_pull R2m hR2m_nn, hsq_pull R2p hR2p_nn]
          have hcoef : 0 ≤ 3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p)) := by positivity
          have hlast : 3 * M_A * (Real.sqrt (κ * R2m) * s * (Real.sqrt (κ * R2p) * s)) ≤
              3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p)) * s := by
            have hrew : 3 * M_A * (Real.sqrt (κ * R2m) * s * (Real.sqrt (κ * R2p) * s)) =
                (3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p))) * (s * s) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_left hs2 hcoef
          dsimp only [CP2]; linarith
        have has1 : ‖Ev1 - L1‖ ≤ CA1 * s := by
          have h := hCA1 s hs hss
          simpa [iterDirDerivR, L1, Q1, Ev1] using h
        have has2 : ‖Ev2 - L2‖ ≤ CA2 * s := by
          have h := hCA2 s hs hss
          simpa [iterDirDerivR, L2, Q2, Ev2] using h
        have hdecomp : L1 - L2 = -(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2) + (Ev2 - L2) := by
          rw [← hen_eq]; ring
        rw [hdecomp]
        have h12 : ‖-(Ev1 - L1) - (Eu - Ev1)‖ ≤ CA1 * s + CP1 * s :=
          (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add has1 hp1_s)
        have h123 : ‖-(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2)‖ ≤
            CA1 * s + CP1 * s + CP2 * s :=
          (norm_add_le _ _).trans (add_le_add h12 hp2_s)
        have htri : ‖-(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2) + (Ev2 - L2)‖ ≤
            CA1 * s + CP1 * s + CP2 * s + CA2 * s :=
          (norm_add_le _ _).trans (add_le_add h123 has2)
        linarith
    -- Extract A₁₂₂ * Q1 = A₂₂₂ * Q2 from L1 = L2
    have hL_re := congrArg Complex.re hL_eq
    simp only [L1, L2, Complex.ofReal_re, pow_one] at hL_re
    have h1_simp : chiIntegral2D / (2 * ρ₁) * (Q1 + A₁ p₀ 2 2 * ρ₁ ^ 2) =
        chiIntegral2D * (A₁ p₀ 2 2 * ρ₁) := by
      rw [← heik1]; field_simp [hρ₁.ne']; ring
    have h2_simp : chiIntegral2D / (2 * ρ₂) * (Q2 + A₂ p₀ 2 2 * ρ₂ ^ 2) =
        chiIntegral2D * (A₂ p₀ 2 2 * ρ₂) := by
      rw [← heik2]; field_simp [hρ₂.ne']; ring
    rw [h1_simp, h2_simp] at hL_re
    have hprod_eq : A₁ p₀ 2 2 * ρ₁ = A₂ p₀ 2 2 * ρ₂ :=
      mul_left_cancel₀ chiIntegral2D_pos.ne' hL_re
    have hsq := congrArg (fun x : ℝ => x ^ 2) hprod_eq
    have h1s : (A₁ p₀ 2 2 * ρ₁) ^ 2 = A₁ p₀ 2 2 * Q1 := by
      rw [mul_pow, ← heik1]; ring
    have h2s : (A₂ p₀ 2 2 * ρ₂) ^ 2 = A₂ p₀ 2 2 * Q2 := by
      rw [mul_pow, ← heik2]; ring
    rw [h1s, h2s] at hsq
    exact hsq
  -- Test ξ = e2 0, e2 1, e2 0 + e2 1 + unit 2×2 determinant
  have he0_ne : e2 0 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 0) h; simp at this
  have he1_ne : e2 1 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 1) h; simp at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 0) h; simp at this
  have hq0 := hquad_eq (e2 0) he0_ne
  have hq1 := hquad_eq (e2 1) he1_ne
  have hq01 := hquad_eq (e2 0 + e2 1) he01_ne
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, hc0, hc1, PiLp.add_apply, e2_apply_00, e2_apply_01, e2_apply_10,
    e2_apply_11, mul_one, mul_zero, add_zero, zero_add] at hq0 hq1 hq01
  have hs1 : A₁ p₀ 1 0 = A₁ p₀ 0 1 := by
    have := congrFun (congrFun (hE₁ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have hs2 : A₂ p₀ 1 0 = A₂ p₀ 0 1 := by
    have := congrFun (congrFun (hE₂ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have h01_eq : A₁ p₀ 2 2 * A₁ p₀ 0 1 = A₂ p₀ 2 2 * A₂ p₀ 0 1 := by
    rw [hs1, hs2] at hq01; linarith
  obtain ⟨h1_02, h1_12, h1_20, h1_21, hdet1⟩ := hBNG₁ p₀ (Metric.mem_ball_self hr_g)
  obtain ⟨h2_02, h2_12, h2_20, h2_21, hdet2⟩ := hBNG₂ p₀ (Metric.mem_ball_self hr_g)
  have h22_sq : (A₁ p₀ 2 2) ^ 2 = (A₂ p₀ 2 2) ^ 2 := by
    calc (A₁ p₀ 2 2) ^ 2 = (A₁ p₀ 2 2 * A₁ p₀ 0 0) * (A₁ p₀ 2 2 * A₁ p₀ 1 1) -
            (A₁ p₀ 2 2 * A₁ p₀ 0 1) ^ 2 := by linear_combination (A₁ p₀ 2 2) ^ 2 * (-hdet1)
      _ = (A₂ p₀ 2 2 * A₂ p₀ 0 0) * (A₂ p₀ 2 2 * A₂ p₀ 1 1) -
            (A₂ p₀ 2 2 * A₂ p₀ 0 1) ^ 2 := by rw [hq0, hq1, h01_eq]
      _ = (A₂ p₀ 2 2) ^ 2 := by linear_combination (A₂ p₀ 2 2) ^ 2 * hdet2
  have h22_eq : A₁ p₀ 2 2 = A₂ p₀ 2 2 := by nlinarith only [h22_sq, hA1_22, hA2_22]
  have h00_eq : A₁ p₀ 0 0 = A₂ p₀ 0 0 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq0)
  have h11_eq : A₁ p₀ 1 1 = A₂ p₀ 1 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq1)
  have h01_eq' : A₁ p₀ 0 1 = A₂ p₀ 0 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at h01_eq)
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

/-- Leibniz rule difference when all lower derivatives `k < m` (`1 ≤ m`) match. -/
private lemma iteratedDeriv_mul_sub_of_lt_eq {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    {m : ℕ} (hm : 1 ≤ m)
    (hflt : ∀ k < m, iteratedDeriv k f₁ 0 = iteratedDeriv k f₂ 0)
    (hglt : ∀ k < m, iteratedDeriv k g₁ 0 = iteratedDeriv k g₂ 0) :
    iteratedDeriv m (fun τ => f₁ τ * g₁ τ) 0 - iteratedDeriv m (fun τ => f₂ τ * g₂ τ) 0 =
      f₁ 0 * (iteratedDeriv m g₁ 0 - iteratedDeriv m g₂ 0) +
      (iteratedDeriv m f₁ 0 - iteratedDeriv m f₂ 0) * g₁ 0 := by
  rw [iteratedDeriv_fun_mul (hf₁.contDiffAt.of_le (by simp)) (hg₁.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_mul (hf₂.contDiffAt.of_le (by simp)) (hg₂.contDiffAt.of_le (by simp)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range (m - 1),
      ((m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₁ 0 * iteratedDeriv (m - (k + 1)) g₁ 0 -
       (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₂ 0 *
         iteratedDeriv (m - (k + 1)) g₂ 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkm : k + 1 < m := by have := Finset.mem_range.mp hk; omega
      have hmk : m - (k + 1) < m := by omega
      rw [hflt (k + 1) hkm, hglt (m - (k + 1)) hmk, sub_self]
  have hm_eq : m - 1 + 1 = m := by omega
  have hsum_split : ∑ i ∈ Finset.range m,
      ((m.choose i : ℝ) * iteratedDeriv i f₁ 0 * iteratedDeriv (m - i) g₁ 0 -
       (m.choose i : ℝ) * iteratedDeriv i f₂ 0 * iteratedDeriv (m - i) g₂ 0) =
      ((m.choose 0 : ℝ) * iteratedDeriv 0 f₁ 0 * iteratedDeriv m g₁ 0 -
       (m.choose 0 : ℝ) * iteratedDeriv 0 f₂ 0 * iteratedDeriv m g₂ 0) := by
    have hrange : Finset.range m = Finset.range (m - 1 + 1) := by rw [hm_eq]
    rw [hrange, Finset.sum_range_succ', hmid, zero_add, Nat.sub_zero]
  rw [hsum_split]
  have hf0 : f₁ 0 = f₂ 0 := by simpa [iteratedDeriv_zero] using hflt 0 (by omega)
  have hg0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hglt 0 (by omega)
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    iteratedDeriv_zero, hf0, hg0]
  ring

/-- **Inductive Step (`m ≥ 1`): `m`-th Normal Derivative Determination in Boundary Normal Gauge:**
if all normal derivatives of orders `k < m` agree on the boundary disk `B(x₀, δ) × {-L/2}` and
`HasEqualAnisoDtN L A₁ A₂`, then the `m`-th normal derivatives agree at `p₀ = (x₀, -L/2)`. -/
theorem aniso_bdry_normal_deriv_step_3D {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualAnisoDtN L A₁ A₂)
    {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 k (fun x => A₂ x i j) (pt3 x' (-L / 2))) :
    ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x₀ (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  let B : AnisoMatR 3 := fun x => A₁ x - A₂ x
  have hB : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j) := fun i j =>
    (hA₁ i j).sub (hA₂ i j)
  have hB_iter : ∀ (k : ℕ) (i j : Fin 3) (q : R3),
      iterDirDerivR 2 k (fun x => B x i j) q =
        iterDirDerivR 2 k (fun x => A₁ x i j) q - iterDirDerivR 2 k (fun x => A₂ x i j) q := by
    intro k i j q
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_line 2 k (hB i j) q 0
    have h2 := iteratedDeriv_comp_line 2 k (hA₁ i j) q 0
    have h3 := iteratedDeriv_comp_line 2 k (hA₂ i j) q 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
    exact iteratedDeriv_fun_sub (((hA₁ i j).comp hline).contDiffAt.of_le (by simp))
      (((hA₂ i j).comp hline).contDiffAt.of_le (by simp))
  have hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => B x i j) (pt3 x' (-L / 2)) = 0 := fun x' hx' k hk i j => by
    rw [hB_iter, hprev x' hx' k hk i j, sub_self]
  have hA12_eq : A₁ p₀ = A₂ p₀ := by
    ext i j
    exact hprev x₀ (Metric.mem_ball_self hδ) 0 (by omega) i j
  have hA22_pos : 0 < A₁ p₀ 2 2 := by
    have h := (hE₁ p₀).2 (fun i : Fin 3 => if i = 2 then 1 else 0)
    have hsum : (∑ i : Fin 3, (if i = (2 : Fin 3) then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp
    have hdot : dotProduct (fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0)
        ((A₁ p₀).mulVec (fun i : Fin 3 => if i = 2 then 1 else 0)) = A₁ p₀ 2 2 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hsum, hdot] at h; linarith [h.1]
  have hA2_22_ne : A₂ p₀ 2 2 ≠ 0 := by rw [← hA12_eq]; exact hA22_pos.ne'
  -- Step 1: for every ξ ≠ 0, Q_B(ξ) = 0
  have hQB_zero : ∀ ξ : R2, ξ ≠ 0 →
      (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        (iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2) *
          (∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β) = 0 := by
    intro ξ hξ
    set Q1 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β
    have hQ1 : 0 < Q1 := by
      let v : Fin 3 → ℝ := ![ξ 0, ξ 1, 0]
      have h := (hE₁ p₀).2 v
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
      have hdot : dotProduct v ((A₁ p₀).mulVec v) = Q1 := by
        simp [Q1, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, v]; ring
      rw [hdot] at h; nlinarith only [h.1, hv_pos, hc_min]
    set ρ₀ : ℝ := Real.sqrt (Q1 / A₁ p₀ 2 2)
    have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.mpr (div_pos hQ1 hA22_pos)
    have heik1 : A₁ p₀ 2 2 * ρ₀ ^ 2 = Q1 := by
      dsimp only [ρ₀]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)]
      field_simp [hA22_pos.ne']
    have heik2_neg : A₂ p₀ 2 2 * ρ₀ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [← hA12_eq, heik1]; dsimp only [Q1]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    set K : ℕ := 2 * m + 2
    set r₀ : ℝ := min (r_g / 2) (L / 2)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set s_max : ℝ := min 1 (min δ (min (r_g / 2) (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|))))
    have hs_max : 0 < s_max :=
      lt_min zero_lt_one (lt_min hδ (lt_min (by positivity) (lt_min (by linarith) (by linarith))))
    have hs_le1 : s_max ≤ 1 := min_le_left _ _
    have hs_δ : s_max / 2 < δ := by
      have : s_max ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hs_rg : s_max / 2 + r₀ < r_g := by
      have h1 : s_max ≤ r_g / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : r₀ ≤ r_g / 2 := min_le_left _ _
      linarith
    have hs_box0 : s_max / 2 < L / 2 - |x₀ 0| := by
      have : s_max ≤ L / 2 - |x₀ 0| := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hs_box1 : s_max / 2 < L / 2 - |x₀ 1| := by
      have : s_max ≤ L / 2 - |x₀ 1| := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    obtain ⟨C_as, hCas_nn, hCas⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₁) (A₂ := A₂) (B := B)
      hB hL hρ₀ hr₀ hδ hr₀L (fun x hx => by
        obtain ⟨a1, b1, c1, d1, _⟩ := hBNG₁ x hx
        obtain ⟨a2, b2, c2, d2, _⟩ := hBNG₂ x hx
        exact ⟨by simp [B, a1, a2], by simp [B, b1, b2], by simp [B, c1, c2], by simp [B, d1, d2]⟩)
      m K hB_van hs_le1 hs_δ hs_rg hs_box0 hs_box1
    obtain ⟨G1, hG1_nn, hG1⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1
    obtain ⟨G2, hG2_nn, hG2⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨R1, hR1_nn, hR1⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₀ hr₀ hA22_pos.ne' hBNG₁ heik1
      (by omega : 1 ≤ K) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2, hR2_nn, hR2⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₀ hr₀ hA2_22_ne hBNG₂ heik2_neg
      (by omega : 1 ≤ K) hs_le1 hs_rg hs_box0 hs_box1
    -- Entrywise bound on B = A₁ - A₂ on closedBox ⊆ closedBall 0 (2*L)
    have hMB_ex : ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B := by
      have hpt : ∀ i j : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall (0 : R3) (2 * L),
          |B x i j| ≤ M := fun i j => by
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) (2 * L)).exists_bound_of_continuousOn
          (hB i j).continuous.continuousOn
        exact ⟨max M 0, le_max_right _ _, fun x hx =>
          (by simpa [Real.norm_eq_abs] using hM x hx : |_| ≤ M).trans (le_max_left _ _)⟩
      choose Mij hMij_nn hMij using hpt
      refine ⟨∑ i : Fin 3, ∑ j : Fin 3, Mij i j,
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMij_nn i j, fun x hx i j => ?_⟩
      have hx_cl : x ∈ Metric.closedBall (0 : R3) (2 * L) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
            have hk := hx k
            have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
            rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have h0 : x 0 ^ 2 ≤ (L / 2) ^ 2 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
          have h1 : x 1 ^ 2 ≤ (L / 2) ^ 2 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
          have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
          nlinarith only [h0, h1, h2, hL]
        nlinarith only [hsq, norm_nonneg x, hL]
      exact (hMij i j x hx_cl).trans
        ((Finset.single_le_sum (fun j' _ => hMij_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hMij_nn i' j')
          (Finset.mem_univ i)))
    obtain ⟨M_B, hMB_nn, hMB⟩ := hMB_ex
    set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
    set CP : ℝ := 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt G1 +
      Real.sqrt G2 * Real.sqrt (κ * R1) + Real.sqrt (κ * R2) * Real.sqrt (κ * R1))
    set L_val : ℂ := (((chiIntegral2D / (2 * ρ₀) ^ (m + 1) *
      ((∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2) : ℝ)) : ℂ)
    have hL0 : L_val = 0 := eq_of_norm_sub_le_mul_s hs_max (by positivity : 0 ≤ C_as + CP)
      fun s hs hss => by
        have hs1 : s ≤ 1 := hss.trans hs_le1
        have hgp_sm := contDiff_wkbBdryTrace L x₀ ξ r₀ hr₀ s
        have hgm_sm := contDiff_wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s
        obtain ⟨u1, hu1, hp1, ht1⟩ := (hdtn _ hgp_sm).1
        obtain ⟨u2, hu2, hp2, ht2⟩ := (hdtn _ hgm_sm).2.1
        have hs0' : s / 2 < L / 2 - |x₀ 0| := by linarith
        have hs1' : s / 2 < L / 2 - |x₀ 1| := by linarith
        have htr1 : HasSameBdryTrace L u1 (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := ξ) ρ₀ hr₀ hr₀L K
              hs hs0' hs1' j y hy
            exact ⟨(ht1 j y hy).1.trans hb.1.symm, (ht1 j y hy).2.trans hb.2.symm⟩
        have htr2 : HasSameBdryTrace L u2 (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) :=
          fun j y hy => by
            have hb := wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := -ξ) ρ₀ hr₀ hr₀L K
              hs hs0' hs1' j y hy
            exact ⟨(ht2 j y hy).1.trans hb.1.symm, (ht2 j y hy).2.trans hb.2.symm⟩
        have hal0 := hasEqualAnisoDtN_alessandrini_zero hL (fun i j => (hA₁ i j).of_le (by simp))
          (fun i j => (hA₂ i j).of_le (by simp)) (fun x => (hE₂ x).1) hdtn hgp_sm hu1 hu2
          hp1 hp2 ht1
        have hpert := aniso_bilinear_perturbation_bound hL hc_min hMB_nn
          (fun i j => (hA₁ i j).of_le (by simp)) (fun i j => (hA₂ i j).of_le (by simp))
          (fun i j => (hB i j).of_le (by simp)) hE₁ hE₂ hMB
          hu1 ((contDiff_wkbQuasimode ..).of_le (by simp))
          hu2 ((contDiff_wkbQuasimode ..).of_le (by simp))
          hp1 hp2 htr1 htr2 hG1_nn hG2_nn (by positivity) (by positivity)
          (hG1 s hs hss) (hG2 s hs hss) (hR1 s hs hss) (hR2 s hs hss)
        rw [hal0, zero_sub, norm_neg] at hpert
        have hsq_pull : ∀ R : ℝ, 0 ≤ R →
            Real.sqrt (κ * (R * s ^ (2 * (K - 1)))) = Real.sqrt (κ * R) * s ^ (2 * m + 1) :=
          fun R hR => by
            have hexp : 2 * (K - 1) = (2 * m + 1) * 2 := by dsimp [K]; omega
            rw [hexp, pow_mul, show κ * (R * (s ^ (2 * m + 1)) ^ 2) =
              (κ * R) * (s ^ (2 * m + 1)) ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hs.le _)]
        set X : ℂ := (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j *
              dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
              dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x)
        have hp_bd : ‖X‖ ≤ CP * s := by
          dsimp only [X]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)]
          rw [hsq_pull R1 hR1_nn, hsq_pull R2 hR2_nn] at hpert
          have hs_sq : s ^ (2 * m + 1) * s ^ (2 * m + 1) ≤ s ^ (2 * m + 1) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
          have hpert2 : ‖∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC B x i j *
                dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
                dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ≤
              CP * s ^ (2 * m + 1) := by
            refine hpert.trans ?_
            have hcoef_nn : 0 ≤ 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) := by
              positivity
            have hle_last : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) ≤
                3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) * s ^ (2 * m + 1) := by
              have hrew : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                  (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) =
                  (3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1))) *
                    (s ^ (2 * m + 1) * s ^ (2 * m + 1)) := by ring
              rw [hrew]; exact mul_le_mul_of_nonneg_left hs_sq hcoef_nn
            dsimp only [CP]
            linarith
          calc _ ≤ (s ^ (2 * m))⁻¹ * (CP * s ^ (2 * m + 1)) :=
                mul_le_mul_of_nonneg_left hpert2 (by positivity)
            _ = CP * s := by
                have hs0 : s ≠ 0 := hs.ne'; rw [pow_succ]; field_simp [hs0]
        have has : ‖X - L_val‖ ≤ C_as * s := hCas s hs hss
        rw [sub_zero]
        have htri : ‖L_val‖ ≤ ‖X‖ + ‖X - L_val‖ := by
          simpa [sub_sub_cancel] using norm_sub_le X (X - L_val)
        linarith
    have hL_re := congrArg Complex.re hL0
    simp only [L_val, Complex.ofReal_re, Complex.zero_re] at hL_re
    have hfac_pos : 0 < chiIntegral2D / (2 * ρ₀) ^ (m + 1) :=
      div_pos chiIntegral2D_pos (pow_pos (by positivity) _)
    have hq0 : (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2 = 0 :=
      (mul_eq_zero.mp hL_re).resolve_left hfac_pos.ne'
    have hρ2 : ρ₀ ^ 2 = Q1 / A₁ p₀ 2 2 := by
      dsimp only [ρ₀]; exact Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)
    rw [hρ2] at hq0
    exact hq0.symm ▸ (by dsimp only [Q1]; ring)
  -- Step 2: deduce ∂₂^m B_{αβ} = -λ A₁_{αβ} and kill λ via det(Ã) = 1 Leibniz identity
  set lam : ℝ := iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2
  have he0_ne : e2 0 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 0) h; simp at this
  have he1_ne : e2 1 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 1) h; simp at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 0) h; simp at this
  have h00 := hQB_zero (e2 0) he0_ne
  have h11 := hQB_zero (e2 1) he1_ne
  have h01 := hQB_zero (e2 0 + e2 1) he01_ne
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, hc0, hc1, PiLp.add_apply, e2_apply_00, e2_apply_01, e2_apply_10,
    e2_apply_11, mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
  have hBsym : iterDirDerivR 2 m (fun x => B x 1 0) p₀ =
      iterDirDerivR 2 m (fun x => B x 0 1) p₀ := by
    have hfn : (fun x : R3 => B x 1 0) = fun x => B x 0 1 := funext fun x => by
      have s1 := congrFun (congrFun (hE₁ x).1 0) 1
      have s2 := congrFun (congrFun (hE₂ x).1 0) 1
      simp only [Matrix.transpose_apply] at s1 s2
      simp [B, s1, s2]
    rw [hfn]
  have hAsym : A₁ p₀ 1 0 = A₁ p₀ 0 1 := by
    have := congrFun (congrFun (hE₁ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have hdB00 : iterDirDerivR 2 m (fun x => B x 0 0) p₀ = -lam * A₁ p₀ 0 0 := by
    dsimp only [lam]; linarith
  have hdB11 : iterDirDerivR 2 m (fun x => B x 1 1) p₀ = -lam * A₁ p₀ 1 1 := by
    dsimp only [lam]; linarith
  have hdB01 : iterDirDerivR 2 m (fun x => B x 0 1) p₀ = -lam * A₁ p₀ 0 1 := by
    rw [hBsym, hAsym] at h01; dsimp only [lam]; linarith
  -- Differentiate A₀₀ A₁₁ - A₀₁² = 1 m times along b3 2 at 0
  let φ : ℝ → R3 := fun τ => p₀ + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hdet_ev : (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1 - A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) =ᶠ[𝓝 0]
      (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1 - A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) := by
    have hopen : IsOpen (Metric.ball (0 : ℝ) r_g) := Metric.isOpen_ball
    filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr_g)] with τ hτ
    have hmem : φ τ ∈ Metric.ball p₀ r_g := by
      rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
      simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
      simpa using hτ
    obtain ⟨_, _, _, _, hd1⟩ := hBNG₁ (φ τ) hmem
    obtain ⟨_, _, _, _, hd2⟩ := hBNG₂ (φ τ) hmem
    linarith [sq (A₁ (φ τ) 0 1), sq (A₂ (φ τ) 0 1)]
  have hdet_m := hdet_ev.iteratedDeriv_eq m
  have hlt_eq : ∀ i j : Fin 3, ∀ k < m,
      iteratedDeriv k (fun τ => A₁ (φ τ) i j) 0 = iteratedDeriv k (fun τ => A₂ (φ τ) i j) 0 := by
    intro i j k hk
    rw [iteratedDeriv_comp_line 2 k (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 k (hA₂ i j) p₀ 0,
      zero_smul, add_zero]
    exact hprev x₀ (Metric.mem_ball_self hδ) k hk i j
  have hf1_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 0) := (hA₁ 0 0).comp hφ
  have hf1_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 1 1) := (hA₁ 1 1).comp hφ
  have hf1_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 1) := (hA₁ 0 1).comp hφ
  have hf2_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 0) := (hA₂ 0 0).comp hφ
  have hf2_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 1 1) := (hA₂ 1 1).comp hφ
  have hf2_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 1) := (hA₂ 0 1).comp hφ
  have hsub_0011 := iteratedDeriv_mul_sub_of_lt_eq hf1_00 hf2_00 hf1_11 hf2_11
    hm (hlt_eq 0 0) (hlt_eq 1 1)
  have hsub_0101 := iteratedDeriv_mul_sub_of_lt_eq hf1_01 hf2_01 hf1_01 hf2_01
    hm (hlt_eq 0 1) (hlt_eq 0 1)
  have hdiff0 : (iteratedDeriv m (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1) 0) -
      (iteratedDeriv m (fun τ => A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) 0) = 0 := by
    rw [iteratedDeriv_fun_sub ((hf1_00.mul hf1_11).contDiffAt.of_le (by simp))
        ((hf1_01.mul hf1_01).contDiffAt.of_le (by simp)),
      iteratedDeriv_fun_sub ((hf2_00.mul hf2_11).contDiffAt.of_le (by simp))
        ((hf2_01.mul hf2_01).contDiffAt.of_le (by simp))] at hdet_m
    linarith
  rw [hsub_0011, hsub_0101] at hdiff0
  have hlink : ∀ i j : Fin 3,
      iteratedDeriv m (fun τ => A₁ (φ τ) i j) 0 - iteratedDeriv m (fun τ => A₂ (φ τ) i j) 0 =
        iterDirDerivR 2 m (fun x => B x i j) p₀ := fun i j => by
    rw [iteratedDeriv_comp_line 2 m (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 m (hA₂ i j) p₀ 0,
      zero_smul, add_zero, hB_iter]
  simp only [hlink, φ, zero_smul, add_zero, hdB00, hdB11, hdB01] at hdiff0
  obtain ⟨_, _, _, _, hdet1⟩ := hBNG₁ p₀ (Metric.mem_ball_self hr_g)
  have hlam0 : lam = 0 := by
    have : -2 * lam * (A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2) = 0 := by linarith
    rw [hdet1, mul_one] at this; linarith
  have hdB22 : iterDirDerivR 2 m (fun x => B x 2 2) p₀ = 0 := by
    dsimp only [lam] at hlam0
    exact (div_eq_zero_iff.mp hlam0).resolve_right hA22_pos.ne'
  have hdB_off : ∀ (i j : Fin 3), (∀ x ∈ Metric.ball p₀ r_g, B x i j = 0) →
      iterDirDerivR 2 m (fun x => B x i j) p₀ = 0 := fun i j h0 => by
    have hev : (fun τ => B (φ τ) i j) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_g)] with τ hτ
      have hmem : φ τ ∈ Metric.ball p₀ r_g := by
        rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
        simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
        simpa using hτ
      exact h0 (φ τ) hmem
    have h1 := iteratedDeriv_comp_line 2 m (hB i j) p₀ 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1, hev.iteratedDeriv_eq m, iteratedDeriv_const]; split_ifs <;> rfl
  have hB0 : ∀ i j : Fin 3, iterDirDerivR 2 m (fun x => B x i j) p₀ = 0 := fun i j => by
    fin_cases i <;> fin_cases j
    · change iterDirDerivR 2 m (fun x => B x 0 0) p₀ = 0; rw [hdB00, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 0 1) p₀ = 0; rw [hdB01, hlam0]; ring
    · exact hdB_off 0 2 fun x hx => by
        obtain ⟨a1, _, _, _, _⟩ := hBNG₁ x hx; obtain ⟨a2, _, _, _, _⟩ := hBNG₂ x hx
        simp [B, a1, a2]
    · change iterDirDerivR 2 m (fun x => B x 1 0) p₀ = 0; rw [hBsym, hdB01, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 1 1) p₀ = 0; rw [hdB11, hlam0]; ring
    · exact hdB_off 1 2 fun x hx => by
        obtain ⟨_, a1, _, _, _⟩ := hBNG₁ x hx; obtain ⟨_, a2, _, _, _⟩ := hBNG₂ x hx
        simp [B, a1, a2]
    · exact hdB_off 2 0 fun x hx => by
        obtain ⟨_, _, a1, _, _⟩ := hBNG₁ x hx; obtain ⟨_, _, a2, _, _⟩ := hBNG₂ x hx
        simp [B, a1, a2]
    · exact hdB_off 2 1 fun x hx => by
        obtain ⟨_, _, _, a1, _⟩ := hBNG₁ x hx; obtain ⟨_, _, _, a2, _⟩ := hBNG₂ x hx
        simp [B, a1, a2]
    · exact hdB22
  intro i j
  have h := hB0 i j
  rw [hB_iter] at h
  linarith

/-- **Full Infinite Normal-Jet Boundary Determination (`∀ m : ℕ`):**
if smooth uniformly elliptic `A₁, A₂` are in boundary normal gauge on `B(p₀, r_g)` and share
their DtN map on `Q_L`, then all normal derivatives `∂₂^m A₁` and `∂₂^m A₂` of EVERY order `m : ℕ`
agree everywhere on the boundary disk `B(x₀, δ) × {-L/2}`. -/
theorem aniso_full_boundary_jet_determination_3D {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (_hδ : 0 < δ) (hδrg : δ < r_g)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    ∀ (m : ℕ), ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x' hx'
    have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
    have hrg' : 0 < r_g - δ := by linarith
    have hsub_rg : Metric.ball (pt3 x' (-L / 2)) (r_g - δ) ⊆ Metric.ball (pt3 x₀ (-L / 2)) r_g := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have h1 := norm_pt3_sub_le x' x₀ (-L / 2) (-L / 2)
      rw [sub_self, abs_zero, add_zero] at h1
      have htri : ‖z - pt3 x₀ (-L / 2)‖ ≤
          ‖z - pt3 x' (-L / 2)‖ + ‖pt3 x' (-L / 2) - pt3 x₀ (-L / 2)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - pt3 x' (-L / 2))
          (pt3 x' (-L / 2) - pt3 x₀ (-L / 2))
      linarith
    have hBNG1' : IsBdryNormalGauge (Metric.ball (pt3 x' (-L / 2)) (r_g - δ)) A₁ :=
      fun z hz => hBNG₁ z (hsub_rg hz)
    have hBNG2' : IsBdryNormalGauge (Metric.ball (pt3 x' (-L / 2)) (r_g - δ)) A₂ :=
      fun z hz => hBNG₂ z (hsub_rg hz)
    have hx'0 : |x' 0| < L / 2 := by
      have h0 : |x' 0 - x₀ 0| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 0
      have htri : |x' 0| ≤ |x' 0 - x₀ 0| + |x₀ 0| := by
        simpa [sub_add_cancel] using abs_add_le (x' 0 - x₀ 0) (x₀ 0)
      linarith
    have hx'1 : |x' 1| < L / 2 := by
      have h1 : |x' 1 - x₀ 1| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 1
      have htri : |x' 1| ≤ |x' 1 - x₀ 1| + |x₀ 1| := by
        simpa [sub_add_cancel] using abs_add_le (x' 1 - x₀ 1) (x₀ 1)
      linarith
    cases m with
    | zero =>
      have heq := aniso_bdry_value_determination_3D hL hc_min hrg' hA₁ hA₂ hE₁ hE₂ hx'0 hx'1
        hBNG1' hBNG2' hdtn
      intro i j; exact congrFun (congrFun heq i) j
    | succ m =>
      set δ' : ℝ := δ - ‖x' - x₀‖
      have hδ' : 0 < δ' := by linarith
      have hsub_δ : Metric.ball x' δ' ⊆ Metric.ball x₀ δ := fun y hy => by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y - x₀‖ ≤ ‖y - x'‖ + ‖x' - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - x₀)
        linarith
      exact aniso_bdry_normal_deriv_step_3D hL hc_min hrg' hδ' hA₁ hA₂ hE₁ hE₂ hx'0 hx'1
        hBNG1' hBNG2' hdtn (Nat.succ_le_succ (Nat.zero_le m))
        (fun y hy k hk => ih k hk y (hsub_δ hy))

end BdryJetDetermination

/-! ## Section 5: Global real-analytic uniqueness & Tartar diffeomorphism theorem -/

section GlobalRealAnalyticUniqueness

/-- If a 1D real-analytic function at `0` has all iterated derivatives vanishing at `0`,
then it vanishes on a neighborhood of `0`. -/
theorem analytic_eq_zero_of_all_iteratedDeriv_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h0 : ∀ n : ℕ, iteratedDeriv n f 0 = 0) : f =ᶠ[𝓝 (0 : ℝ)] 0 := by
  obtain ⟨p, r, hp⟩ := hf
  filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hp.r_pos)] with τ hτ
  have hp0 : ∀ n : ℕ, p n (fun _ : Fin n => (1 : ℝ)) = 0 := fun n => by
    have hiter := hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => (1 : ℝ))
    rw [← iteratedDeriv_eq_iteratedFDeriv, h0 n] at hiter
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hiter
    exact (mul_eq_zero.mp hiter.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hterm0 : ∀ n : ℕ, p n (fun _ : Fin n => τ) = 0 := fun n => by
    have hsm : (fun _ : Fin n => τ) = fun _ : Fin n => τ • (1 : ℝ) := funext fun _ => by simp
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, hp0 n, smul_zero]
  have hsum1 := hp.hasSum_sub hτ
  simp only [sub_zero, hterm0] at hsum1
  exact hsum1.unique hasSum_zero

/-- **Global Real-Analytic 3D Anisotropic Calderón Theorem (Boundary Normal Gauge):**
if smooth uniformly elliptic conductivities `A₁, A₂` are real-analytic on an open preconnected
domain `U ⊆ ℝ³` containing `B(p₀, r_g)`, lie in boundary normal gauge on `B(p₀, r_g)`, and have
equal Dirichlet-to-Neumann maps on `Q_L`, then `A₁ x = A₂ x` for EVERY `x ∈ U`. -/
theorem real_analytic_anisotropic_calderon_bdryNormal_3D {L c_min C_max r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    ∀ x ∈ U, A₁ x = A₂ x := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set δ : ℝ := min (r_g / 2) (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδrg : δ < r_g := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx0δ : |x₀ 0| + δ < L / 2 := by
    have : δ ≤ (L / 2 - |x₀ 0|) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hx1δ : |x₀ 1| + δ < L / 2 := by
    have : δ ≤ (L / 2 - |x₀ 1|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hjet := aniso_full_boundary_jet_determination_3D hL hc_min hδ hδrg hA₁_sm hA₂_sm hE₁ hE₂
    hx0δ hx1δ hBNG₁ hBNG₂ hdtn
  have hp0_mem : p₀ ∈ U := hball_sub (Metric.mem_ball_self hr_g)
  have hentry : ∀ (i j : Fin 3), ∀ x ∈ U, A₁ x i j = A₂ x i j := fun i j => by
    let D : R3 → ℝ := fun x => A₁ x i j - A₂ x i j
    have hD_an : AnalyticOnNhd ℝ D U := (hA₁_an i j).sub (hA₂_an i j)
    -- Show D = 0 on the uniform 3D ball B(p₀, δ / 2) via 1D analyticity along vertical lines
    set R0 : ℝ := δ / 2
    have hR0 : 0 < R0 := by positivity
    have hD_ev : D =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hproj_lt : ‖proj2 z - x₀‖ < δ := by
        have hsq : ‖proj2 z - x₀‖ ^ 2 ≤ ‖z - p₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, proj2_apply_0,
            proj2_apply_1, p₀, pt3_apply_0, pt3_apply_1, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z 2 - pt3 x₀ (-L / 2) 2)]
        have hle : ‖proj2 z - x₀‖ ≤ ‖z - p₀‖ := by
          nlinarith only [hsq, norm_nonneg (proj2 z - x₀), norm_nonneg (z - p₀)]
        dsimp only [R0] at hz; linarith
      have hτ_lt : |z 2 + L / 2| < R0 := by
        have hle := PiLp.norm_apply_le (z - p₀) 2
        simp only [PiLp.sub_apply, p₀, pt3_apply_2, Real.norm_eq_abs] at hle
        have hrew : z 2 - (-L / 2) = z 2 + L / 2 := by ring
        rw [hrew] at hle; linarith
      let q : R3 := pt3 (proj2 z) (-L / 2)
      let g : ℝ → ℝ := fun τ => D (q + τ • b3 2)
      have hline_an : ∀ τ : ℝ, AnalyticAt ℝ (fun t : ℝ => q + t • b3 2) τ := fun τ =>
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hg_an : AnalyticOnNhd ℝ g (Set.Ioo (-R0) R0) := fun τ hτ => by
        have hmem : q + τ • b3 2 ∈ Metric.ball p₀ r_g := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 := norm_pt3_sub_le (proj2 z) x₀ (-L / 2) (-L / 2)
          rw [sub_self, abs_zero, add_zero] at h1
          have htri : ‖q + τ • b3 2 - p₀‖ ≤ ‖q - p₀‖ + ‖τ • b3 2‖ := by
            simpa [add_sub_right_comm] using norm_add_le (q - p₀) (τ • b3 2)
          have hτb : ‖τ • b3 2‖ = |τ| := by
            rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
          rw [hτb] at htri
          have hτabs : |τ| < R0 := abs_lt.mpr hτ
          have hδ_half : δ ≤ r_g / 2 := min_le_left _ _
          dsimp only [R0] at hτabs
          linarith
        exact AnalyticAt.comp (g := D) (f := fun t : ℝ => q + t • b3 2)
          (hD_an _ (hball_sub hmem)) (hline_an τ)
      have hg_all0 : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n => by
        have h1 := iteratedDeriv_comp_line 2 n (hA₁_sm i j) q 0
        have h2 := iteratedDeriv_comp_line 2 n (hA₂_sm i j) q 0
        simp only [zero_smul, add_zero] at h1 h2
        have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hpx_mem : proj2 z ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hproj_lt
        have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (q + τ • b3 2) i j) :=
          (hA₁_sm i j).comp hline_cd
        have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (q + τ • b3 2) i j) :=
          (hA₂_sm i j).comp hline_cd
        change iteratedDeriv n (fun τ => A₁ (q + τ • b3 2) i j - A₂ (q + τ • b3 2) i j) 0 = 0
        rw [iteratedDeriv_fun_sub (hc1.contDiffAt.of_le (by simp))
            (hc2.contDiffAt.of_le (by simp)),
          h1, h2, hjet n (proj2 z) hpx_mem i j, sub_self]
      have hg_ev0 : g =ᶠ[𝓝 (0 : ℝ)] 0 :=
        analytic_eq_zero_of_all_iteratedDeriv_zero (hg_an 0 ⟨by linarith, hR0⟩) hg_all0
      have hg_zero_on := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
        ⟨by linarith, hR0⟩ hg_ev0
      have hz_eq : q + (z 2 + L / 2) • b3 2 = z := by
        ext k
        fin_cases k <;> simp [q, pt3_apply_0, pt3_apply_1, pt3_apply_2, proj2_apply_0,
          proj2_apply_1, b3, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hres := hg_zero_on (abs_lt.mp hτ_lt)
      dsimp only [g] at hres
      rwa [hz_eq] at hres
    intro x hx
    have h0 := hD_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hp0_mem hD_ev hx
    exact sub_eq_zero.mp h0
  intro x hx; ext i j; exact hentry i j x hx

/-- Open interior `(-L/2, L/2)³` of `boxSetND b3 L`. -/
private def boxInt3D (L : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)}

private lemma isOpen_boxInt3D (L : ℝ) : IsOpen (boxInt3D L) := by
  have heq : boxInt3D L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [boxInt3D]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous

private lemma boxInt3D_subset_boxSetND (L : ℝ) : boxInt3D L ⊆ boxSetND b3 L := fun x hx j => by
  have hi : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
  rw [hi]; exact Set.Ioo_subset_Ioc_self (hx j)

private lemma mem_closure_boxInt3D {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ boxSetND b3 L) :
    x ∈ closure (boxInt3D L) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • x, ?_, ?_⟩
  · intro j
    have hj := hx j
    have hi : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hi] at hj
    simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Ioo]
    constructor <;> nlinarith [hj.1, hj.2]
  · rw [dist_eq_norm, show x - (1 - t) • x = t • x by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    have ht2 : t ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
    have hmul : t * ‖x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ht2 (norm_nonneg x)
    have hlt : ε / (2 * (‖x‖ + 1)) * ‖x‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x‖ + 1))]
      nlinarith [norm_nonneg x]
    linarith

/-- Fundamental lemma of the calculus of variations on `boxSetND b3 L`: if `h : R3 → ℝ` is
continuous and `∫_{Q_L} φ h = 0` for every smooth `φ` vanishing on `∂Q_L`, then `h = 0` on `Q_L`. -/
private lemma eq_zero_on_boxSetND_of_orthogonal_bumps {L : ℝ} (hL : 0 < L) {h : R3 → ℝ}
    (hh : Continuous h)
    (horth : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        φ (boxPoint b3 j (L / 2) y) = 0 ∧ φ (boxPoint b3 j (-L / 2) y) = 0) →
      ∫ x in boxSetND b3 L, φ x * h x = 0) :
    ∀ x ∈ boxSetND b3 L, h x = 0 := by
  have hint0 : ∀ x ∈ boxInt3D L, h x = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen ({z : R3 | h z ≠ 0} ∩ boxInt3D L) :=
      (isOpen_ne.preimage hh).inter (isOpen_boxInt3D L)
    have hsign_open : IsOpen ({z : R3 | 0 < h x * h z} ∩ boxInt3D L) :=
      (isOpen_lt continuous_const (continuous_const.mul hh)).inter (isOpen_boxInt3D L)
    have hx_mem : x ∈ {z : R3 | 0 < h x * h z} ∩ boxInt3D L :=
      ⟨mul_self_pos.mpr hne, hx⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hsign_open x hx_mem
    let ψ : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
    have hψ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        ψ (boxPoint b3 j (L / 2) y) = 0 ∧ ψ (boxPoint b3 j (-L / 2) y) = 0 := fun j y _ => by
      have hnot_in : ∀ z : R3, z ∉ boxInt3D L → ψ z = 0 := fun z hz =>
        ψ.zero_of_le_dist (by
          by_contra hlt; push Not at hlt
          exact hz (hr_sub (Metric.mem_ball.mpr hlt)).2)
      refine ⟨hnot_in _ (fun hm => ?_), hnot_in _ (fun hm => ?_)⟩
      · have h1 := hm j
        have hc : boxPoint b3 j (L / 2) y j = L / 2 := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 j (L / 2) y
        rw [hc] at h1; linarith [h1.2]
      · have h1 := hm j
        have hc : boxPoint b3 j (-L / 2) y j = -L / 2 := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 j (-L / 2) y
        rw [hc] at h1; linarith [h1.1]
    have h0 := horth ψ ψ.contDiff hψ_bdry
    -- Multiply by h x: ∫ ψ(z) * (h x * h z) = 0, yet integrand ≥ 0 and > 0 on ball x (r/2)!
    let g : R3 → ℝ := fun z => ψ z * (h x * h z)
    have hg_cont : Continuous g := ψ.continuous.mul (continuous_const.mul hh)
    have hg_int0 : ∫ z in boxSetND b3 L, g z = 0 := by
      have heq : (fun z => g z) = fun z => h x * (ψ z * h z) := funext fun z => by dsimp [g]; ring
      rw [heq, integral_const_mul, h0, mul_zero]
    have hg_nn : ∀ z, 0 ≤ g z := fun z => by
      by_cases hzb : z ∈ Metric.ball x r
      · exact mul_nonneg (ψ.nonneg' z) (hr_sub hzb).1.le
      · rw [Metric.mem_ball] at hzb; push Not at hzb
        have hψ0 : ψ z = 0 := ψ.zero_of_le_dist (by simpa [ψ] using hzb)
        simp [g, hψ0]
    -- Lower bound on ball x (r/4) ⊆ boxSetND b3 L
    have hpos_open : IsOpen {z : R3 | (h x * h x) / 2 < h x * h z} :=
      isOpen_lt continuous_const (continuous_const.mul hh)
    have hx_pos : x ∈ {z : R3 | (h x * h x) / 2 < h x * h z} := by
      change (h x * h x) / 2 < h x * h x; linarith [mul_self_pos.mpr hne]
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hpos_open x hx_pos
    set ρ : ℝ := min (r / 2) r'
    have hρ_pos : 0 < ρ := lt_min (by positivity) hr'_pos
    have hsub_box : Metric.ball x ρ ⊆ boxSetND b3 L := fun z hz =>
      boxInt3D_subset_boxSetND L (hr_sub (Metric.ball_subset_ball
        ((min_le_left _ _).trans (by linarith)) hz)).2
    have hlb_ball : ∀ z ∈ Metric.ball x ρ, (h x * h x) / 2 ≤ g z := fun z hz => by
      have hψ1 : ψ z = 1 := ψ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall]
        exact (Metric.mem_ball.mp hz).le.trans (min_le_left _ _))
      have hh2 : (h x * h x) / 2 < h x * h z :=
        hr'_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
      dsimp only [g]; rw [hψ1, one_mul]; exact hh2.le
    have hmono1 : ∫ z in Metric.ball x ρ, g z ≤ ∫ z in boxSetND b3 L, g z :=
      setIntegral_mono_set (integrableOn_boxSetND_real hg_cont)
        (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall hsub_box)
    have hmono2 : ∫ _z in Metric.ball x ρ, ((h x * h x) / 2) ≤ ∫ z in Metric.ball x ρ, g z :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((integrableOn_boxSetND_real hg_cont).mono_set hsub_box)
        Metric.isOpen_ball.measurableSet hlb_ball
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono2
    have hvol_pos : 0 < (volume (Metric.ball x ρ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ_pos).ne' measure_ball_lt_top.ne
    have hprod_pos : 0 < (volume (Metric.ball x ρ)).toReal * ((h x * h x) / 2) :=
      mul_pos hvol_pos (by linarith [mul_self_pos.mpr hne])
    linarith
  intro x hx
  exact (isClosed_eq hh continuous_const).closure_subset_iff.mpr hint0 (mem_closure_boxInt3D hL hx)

private lemma eq_zero_on_boxSetND_of_nonneg_integral_le_zero {L : ℝ} (hL : 0 < L)
    {g : R3 → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_le : ∫ x in boxSetND b3 L, g x ≤ 0) :
    ∀ x ∈ boxSetND b3 L, g x = 0 := by
  have hint0 : ∀ x ∈ boxInt3D L, g x = 0 := fun x hx => by
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_boxInt3D L) x hx
    obtain ⟨r₂, hr₂_pos, hr₂_near⟩ :=
      Metric.continuousAt_iff.mp hg_cont.continuousAt (g x / 2) (by linarith)
    set ρ : ℝ := min r₁ r₂
    have hρ_pos : 0 < ρ := lt_min hr₁_pos hr₂_pos
    have hsub_box : Metric.ball x ρ ⊆ boxSetND b3 L := fun z hz =>
      boxInt3D_subset_boxSetND L (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz))
    have hlb : ∀ z ∈ Metric.ball x ρ, g x / 2 ≤ g z := fun z hz => by
      have hd := hr₂_near (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz))
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hmono1 : ∫ z in Metric.ball x ρ, g z ≤ ∫ z in boxSetND b3 L, g z :=
      setIntegral_mono_set (integrableOn_boxSetND_real hg_cont)
        (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall hsub_box)
    have hmono2 : ∫ _z in Metric.ball x ρ, (g x / 2) ≤ ∫ z in Metric.ball x ρ, g z :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((integrableOn_boxSetND_real hg_cont).mono_set hsub_box)
        Metric.isOpen_ball.measurableSet hlb
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono2
    have hvol_pos : 0 < (volume (Metric.ball x ρ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ_pos).ne' measure_ball_lt_top.ne
    have hprod_pos : 0 < (volume (Metric.ball x ρ)).toReal * (g x / 2) :=
      mul_pos hvol_pos (by linarith)
    linarith
  intro x hx
  exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hint0
    (mem_closure_boxInt3D hL hx)

/-- **Tartar Diffeomorphism Invariance of `HasEqualAnisoDtN`:**
if `Φ, Ψ : R3 → R3` form a `C²` boundary-fixing diffeomorphism of `Q_L`, `A` is uniformly elliptic
and `C²`, and `Atilde = pushforwardAniso Ψ (fun x => clmToMat (fderiv ℝ Φ x)) A` is `C²`, then
`Atilde` and `A` have the exact same Dirichlet-to-Neumann map on `Q_L` (`HasEqualAnisoDtN L`). -/
theorem hasEqualAnisoDtN_pushforward_of_fix_bdry {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {Φ Ψ : R3 → R3} {A : AnisoMatR 3}
    (hΦ_c2 : ContDiff ℝ 2 Φ) (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hA_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    (hA_tilde_c2 : ∀ i j : Fin 3, ContDiff ℝ 2
      (fun x => pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A x i j))
    (himg : Φ '' boxSetND b3 L = boxSetND b3 L) (hinj : Set.InjOn Φ (boxSetND b3 L))
    (hleft : ∀ x ∈ boxSetND b3 L, Ψ (Φ x) = x)
    (_hright : ∀ x ∈ boxSetND b3 L, Φ (Ψ x) = x)
    (hdet : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ x).det ≠ 0)
    (hΦ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hsol_A : ∀ g : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      ∃ u : R3 → ℂ, ContDiff ℝ 2 u ∧
        (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A) u x = 0) ∧
        HasSameBdryTrace L u g) :
    HasEqualAnisoDtN L (pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A) A := by
  let Atilde : AnisoMatR 3 := pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_c2 i j)
  have hAtildec : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC Atilde x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA_tilde_c2 i j)
  -- Helper: complex energy = real energy on Re + i Im, preserved by tartar_gauge_invariance_ND
  have hreal_energy_eq : ∀ {w u : R3 → ℝ}, ContDiff ℝ 2 w → ContDiff ℝ 2 u →
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          Atilde x i j * fderiv ℝ w x (b3 i) * fderiv ℝ u x (b3 j) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          A x i j * fderiv ℝ (w ∘ Φ) x (b3 i) * fderiv ℝ (u ∘ Φ) x (b3 j) := fun {w u} hw hu => by
    have hgt := tartar_gauge_invariance_ND (A := A) (measurableSet_boxSetND b3 L) himg hinj hleft
      (fun x _ => hΦ_c2.differentiable (by norm_num) x) hdet
      (fun x _ => hw.differentiable (by norm_num) (Φ x))
      (fun x _ => hu.differentiable (by norm_num) (Φ x))
    have hlhs : anisoWeakEnergy (boxSetND b3 L) Atilde w u =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          Atilde x i j * fderiv ℝ w x (b3 i) * fderiv ℝ u x (b3 j) := by
      unfold anisoWeakEnergy
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, gradVec, b3,
        EuclideanSpace.basisFun_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hrhs : anisoWeakEnergy (boxSetND b3 L) A (w ∘ Φ) (u ∘ Φ) =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          A x i j * fderiv ℝ (w ∘ Φ) x (b3 i) * fderiv ℝ (u ∘ Φ) x (b3 j) := by
      unfold anisoWeakEnergy
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, gradVec, b3,
        EuclideanSpace.basisFun_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hlhs, ← hrhs]; exact hgt
  have hcomplex_energy_eq : ∀ {w u : R3 → ℂ}, ContDiff ℝ 2 w → ContDiff ℝ 2 u →
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC Atilde x i j * dirDeriv b3 i w x * dirDeriv b3 j u x =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i (w ∘ Φ) x * dirDeriv b3 j (u ∘ Φ) x :=
    fun {w u} hw hu => by
      let wr : R3 → ℝ := fun x => (w x).re
      let wi : R3 → ℝ := fun x => (w x).im
      let ur : R3 → ℝ := fun x => (u x).re
      let ui : R3 → ℝ := fun x => (u x).im
      have hwr : ContDiff ℝ 2 wr := Complex.reCLM.contDiff.comp hw
      have hwi : ContDiff ℝ 2 wi := Complex.imCLM.contDiff.comp hw
      have hur : ContDiff ℝ 2 ur := Complex.reCLM.contDiff.comp hu
      have hui : ContDiff ℝ 2 ui := Complex.imCLM.contDiff.comp hu
      have hdir_re : ∀ {f : R3 → ℂ}, ContDiff ℝ 2 f → ∀ j x,
          dirDeriv b3 j f x = ((fderiv ℝ (fun y => (f y).re) x (b3 j) : ℝ) : ℂ) +
            Complex.I * ((fderiv ℝ (fun y => (f y).im) x (b3 j) : ℝ) : ℂ) := fun {f} hf j x => by
        have hr : (dirDeriv b3 j f x).re = fderiv ℝ (fun y => (f y).re) x (b3 j) := by
          unfold dirDeriv
          have hfd := Complex.reCLM.hasFDerivAt.comp x
            (hf.differentiable (by norm_num) x).hasFDerivAt
          change _ = fderiv ℝ (Complex.reCLM ∘ f) x (b3 j); rw [hfd.fderiv]; rfl
        have hi : (dirDeriv b3 j f x).im = fderiv ℝ (fun y => (f y).im) x (b3 j) := by
          unfold dirDeriv
          have hfd := Complex.imCLM.hasFDerivAt.comp x
            (hf.differentiable (by norm_num) x).hasFDerivAt
          change _ = fderiv ℝ (Complex.imCLM ∘ f) x (b3 j); rw [hfd.fderiv]; rfl
        rw [← hr, ← hi]; exact (Complex.re_add_im _).symm.trans (by ring)
      have hsplit_c : ∀ {M : AnisoMatR 3} {f g : R3 → ℂ},
          (∀ i j, ContDiff ℝ 2 (fun x => M x i j)) → ContDiff ℝ 2 f → ContDiff ℝ 2 g →
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC M x i j * dirDeriv b3 i f x * dirDeriv b3 j g x) =
          ((∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              M x i j * fderiv ℝ (fun y => (f y).re) x (b3 i) *
                fderiv ℝ (fun y => (g y).re) x (b3 j) : ℝ) : ℂ) -
          ((∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              M x i j * fderiv ℝ (fun y => (f y).im) x (b3 i) *
                fderiv ℝ (fun y => (g y).im) x (b3 j) : ℝ) : ℂ) +
          Complex.I * (((∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              M x i j * fderiv ℝ (fun y => (f y).re) x (b3 i) *
                fderiv ℝ (fun y => (g y).im) x (b3 j) : ℝ) : ℂ) +
            ((∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              M x i j * fderiv ℝ (fun y => (f y).im) x (b3 i) *
                fderiv ℝ (fun y => (g y).re) x (b3 j) : ℝ) : ℂ)) := fun {M f g} hM hf hg => by
        have hre_c : ContDiff ℝ 2 (fun y => (f y).re) := Complex.reCLM.contDiff.comp hf
        have him_c : ContDiff ℝ 2 (fun y => (f y).im) := Complex.imCLM.contDiff.comp hf
        have hre_g : ContDiff ℝ 2 (fun y => (g y).re) := Complex.reCLM.contDiff.comp hg
        have him_g : ContDiff ℝ 2 (fun y => (g y).im) := Complex.imCLM.contDiff.comp hg
        have hterm_c : ∀ (fr gr : R3 → ℝ), ContDiff ℝ 2 fr → ContDiff ℝ 2 gr →
            Continuous (fun x : R3 => ∑ i : Fin 3, ∑ j : Fin 3,
              M x i j * fderiv ℝ fr x (b3 i) * fderiv ℝ gr x (b3 j)) := fun fr gr hfr hgr => by
          have hm : ∀ i j, Continuous (fun x : R3 => M x i j) := fun i j => (hM i j).continuous
          have hf1 : ∀ i, Continuous (fun x : R3 => fderiv ℝ fr x (b3 i)) := fun i =>
            (ContinuousLinearMap.apply ℝ ℝ (b3 i)).continuous.comp
              (hfr.continuous_fderiv (by norm_num))
          have hg1 : ∀ j, Continuous (fun x : R3 => fderiv ℝ gr x (b3 j)) := fun j =>
            (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
              (hgr.continuous_fderiv (by norm_num))
          exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hm i j).mul (hf1 i)).mul (hg1 j)
        let k1 : R3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          M x i j * fderiv ℝ (fun y => (f y).re) x (b3 i) * fderiv ℝ (fun y => (g y).re) x (b3 j)
        let k2 : R3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          M x i j * fderiv ℝ (fun y => (f y).im) x (b3 i) * fderiv ℝ (fun y => (g y).im) x (b3 j)
        let k3 : R3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          M x i j * fderiv ℝ (fun y => (f y).re) x (b3 i) * fderiv ℝ (fun y => (g y).im) x (b3 j)
        let k4 : R3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          M x i j * fderiv ℝ (fun y => (f y).im) x (b3 i) * fderiv ℝ (fun y => (g y).re) x (b3 j)
        have hc1 : Continuous k1 := hterm_c _ _ hre_c hre_g
        have hc2 : Continuous k2 := hterm_c _ _ him_c him_g
        have hc3 : Continuous k3 := hterm_c _ _ hre_c him_g
        have hc4 : Continuous k4 := hterm_c _ _ him_c hre_g
        have hpt : ∀ x : R3, (∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC M x i j * dirDeriv b3 i f x * dirDeriv b3 j g x) =
            (((k1 x : ℝ) : ℂ) - ((k2 x : ℝ) : ℂ)) +
              Complex.I * (((k3 x : ℝ) : ℂ) + ((k4 x : ℝ) : ℂ)) := fun x => by
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          dsimp only [k1, k2, k3, k4]
          simp only [Complex.ofReal_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hdir_re hf i x, hdir_re hg j x]
          dsimp only [anisoRealToC]
          push_cast
          linear_combination ((M x i j : ℝ) : ℂ) *
            ((fderiv ℝ (fun y => (f y).im) x (b3 i) : ℝ) : ℂ) *
            ((fderiv ℝ (fun y => (g y).im) x (b3 j) : ℝ) : ℂ) * hI2
        simp_rw [hpt]
        have hof : ∀ {k : R3 → ℝ}, Continuous k →
            (∫ x in boxSetND b3 L, ((k x : ℝ) : ℂ)) =
              ((∫ x in boxSetND b3 L, k x : ℝ) : ℂ) := fun hk =>
          ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
            (integrableOn_boxSetND_real hk)
        have hi1 : IntegrableOn (fun x => ((k1 x : ℝ) : ℂ)) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hc1)
        have hi2 : IntegrableOn (fun x => ((k2 x : ℝ) : ℂ)) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hc2)
        have hi3 : IntegrableOn (fun x => ((k3 x : ℝ) : ℂ)) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hc3)
        have hi4 : IntegrableOn (fun x => ((k4 x : ℝ) : ℂ)) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hc4)
        have hi12 : IntegrableOn (fun x => ((k1 x : ℝ) : ℂ) - ((k2 x : ℝ) : ℂ)) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L
            ((Complex.continuous_ofReal.comp hc1).sub (Complex.continuous_ofReal.comp hc2))
        have hi34 : IntegrableOn
            (fun x => Complex.I * (((k3 x : ℝ) : ℂ) + ((k4 x : ℝ) : ℂ))) (boxSetND b3 L) :=
          integrableOn_boxSetND_of_continuous b3 L
            (continuous_const.mul
              ((Complex.continuous_ofReal.comp hc3).add (Complex.continuous_ofReal.comp hc4)))
        rw [integral_add hi12 hi34, integral_sub hi1 hi2, integral_const_mul, integral_add hi3 hi4,
          hof hc1, hof hc2, hof hc3, hof hc4]
      rw [hsplit_c hA_tilde_c2 hw hu, hsplit_c hA_c2 (hw.comp hΦ_c2) (hu.comp hΦ_c2)]
      rw [hreal_energy_eq hwr hur, hreal_energy_eq hwi hui,
        hreal_energy_eq hwr hui, hreal_energy_eq hwi hur]; rfl
  -- Helper: ut solves Atilde on Q_L ↔ ut ∘ Φ solves A on Q_L
  have hpde_iff : ∀ {ut : R3 → ℂ}, ContDiff ℝ 2 ut →
      ((∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC Atilde) ut x = 0) ↔
       (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x = 0)) := fun {ut} hut => by
    have hcont_div : ∀ {M : AnisoMatR 3} {f : R3 → ℂ},
        (∀ i j, ContDiff ℝ 2 (fun x => M x i j)) → ContDiff ℝ 2 f →
        Continuous (divAnisoOpND b3 (anisoRealToC M) f) := fun {M f} hM hf => by
      have hMc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC M x i j) := fun i j =>
        Complex.ofRealCLM.contDiff.comp (hM i j)
      unfold divAnisoOpND
      exact continuous_finsetSum _ fun i _ => continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ =>
          ((hMc i j).of_le (by norm_num)).mul (contDiff_dirDeriv b3 j hf))
    have hdiv_test : ∀ {M : AnisoMatR 3} {f : R3 → ℂ},
        (∀ i j, ContDiff ℝ 2 (fun x => M x i j)) → ContDiff ℝ 2 f →
        ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ →
        (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
          φ (boxPoint b3 j (L / 2) y) = 0 ∧ φ (boxPoint b3 j (-L / 2) y) = 0) →
        ∫ x in boxSetND b3 L, ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC M) f x =
          -(∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC M x i j * dirDeriv b3 i (fun z => (φ z : ℂ)) x * dirDeriv b3 j f x) :=
      fun {M f} hM hf φ hφ hφ_b => by
        have hMc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC M x i j) := fun i j =>
          Complex.ofRealCLM.contDiff.comp (hM i j)
        have hφc : ContDiff ℝ 2 (fun z => (φ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
        have hg := box_aniso_greens_first_identity_ND b3 hL hMc hφc hf
        have hfl0 : boxAnisoOutwardFluxND b3 L (anisoRealToC M) (fun z => (φ z : ℂ)) f = 0 := by
          unfold boxAnisoOutwardFluxND
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) (g := fun _ => (0 : ℂ))
            fun y hy => by obtain ⟨hp, hn⟩ := hφ_b j y hy; simp [hp, hn]]
          simp
        rw [hfl0] at hg
        have hc1 : Continuous
            (fun x => ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC M) f x) :=
          hφc.continuous.mul (hcont_div hM hf)
        have hc2 : Continuous (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC M x i j * dirDeriv b3 i (fun z => (φ z : ℂ)) x * dirDeriv b3 j f x) :=
          continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hMc i j).continuous.mul (continuous_dirDeriv b3 i hφc)).mul
              (continuous_dirDeriv b3 j hf)
        rw [integral_add (integrableOn_boxSetND_of_continuous b3 L hc1)
          (integrableOn_boxSetND_of_continuous b3 L hc2)] at hg
        exact eq_neg_of_add_eq_zero_left hg
    constructor
    · intro hpAtilde
      have horth : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ →
          (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
            φ (boxPoint b3 j (L / 2) y) = 0 ∧ φ (boxPoint b3 j (-L / 2) y) = 0) →
          ∫ x in boxSetND b3 L,
            ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x = 0 := by
        intro φ hφ hφ_b
        have hψφ : ContDiff ℝ 2 (φ ∘ Ψ) := hφ.comp hΨ_c2
        have hψφ_b : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
            (φ ∘ Ψ) (boxPoint b3 j (L / 2) y) = 0 ∧ (φ ∘ Ψ) (boxPoint b3 j (-L / 2) y) = 0 :=
          fun j y hy => by
            obtain ⟨hp, hn⟩ := hΨ_bdry j y hy
            simpa [Function.comp_apply, hp, hn] using hφ_b j y hy
        rw [hdiv_test hA_c2 (hut.comp hΦ_c2) φ hφ hφ_b]
        have hcomp_eq : ∀ x ∈ boxSetND b3 L, ∀ i : Fin 3,
            dirDeriv b3 i (fun z => (φ z : ℂ)) x =
              dirDeriv b3 i ((fun z => ((φ ∘ Ψ) z : ℂ)) ∘ Φ) x := fun x hx i => by
          have hcont1 := continuous_dirDeriv b3 i (Complex.ofRealCLM.contDiff.comp hφ)
          have hcont2 := continuous_dirDeriv b3 i
            ((Complex.ofRealCLM.contDiff.comp hψφ).comp hΦ_c2)
          have hint : ∀ z ∈ boxInt3D L,
              dirDeriv b3 i (fun w => (φ w : ℂ)) z =
                dirDeriv b3 i ((fun w => ((φ ∘ Ψ) w : ℂ)) ∘ Φ) z := fun z hz => by
            have hev : (fun w => (φ w : ℂ)) =ᶠ[𝓝 z] ((fun w => ((φ ∘ Ψ) w : ℂ)) ∘ Φ) := by
              filter_upwards [(isOpen_boxInt3D L).mem_nhds hz] with w hw
              simp [Function.comp_apply, hleft w (boxInt3D_subset_boxSetND L hw)]
            exact dirDeriv_eq_of_eventuallyEq i hev
          exact (isClosed_eq hcont1 hcont2).closure_subset_iff.mpr hint
            (mem_closure_boxInt3D hL hx)
        have heq_int : (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC A x i j * dirDeriv b3 i (fun z => (φ z : ℂ)) x *
              dirDeriv b3 j (ut ∘ Φ) x) =
            ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC A x i j * dirDeriv b3 i ((fun z => ((φ ∘ Ψ) z : ℂ)) ∘ Φ) x *
                dirDeriv b3 j (ut ∘ Φ) x :=
          setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcomp_eq x hx i]
        have hψφc : ContDiff ℝ 2 (fun z => ((φ ∘ Ψ) z : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp hψφ
        rw [heq_int, ← hcomplex_energy_eq hψφc hut,
          ← neg_eq_zero, neg_neg, ← neg_eq_zero,
          ← hdiv_test hA_tilde_c2 hut (φ ∘ Ψ) hψφ hψφ_b]
        rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (g := fun _ => (0 : ℂ))
          fun x hx => by rw [hpAtilde x hx, mul_zero]]
        simp
      have hre0 := eq_zero_on_boxSetND_of_orthogonal_bumps hL
        (Complex.continuous_re.comp (hcont_div hA_c2 (hut.comp hΦ_c2))) fun φ hφ hφ_b => by
          have hc := congrArg Complex.re (horth φ hφ hφ_b)
          have hint_on : IntegrableOn
              (fun x => ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x)
              (boxSetND b3 L) :=
            integrableOn_boxSetND_of_continuous b3 L
              ((Complex.continuous_ofReal.comp hφ.continuous).mul
                (hcont_div hA_c2 (hut.comp hΦ_c2)))
          have hint : (∫ x in boxSetND b3 L, ((φ x : ℝ) : ℂ) *
              divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x).re =
              ∫ x in boxSetND b3 L, φ x * (divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x).re := by
            rw [← Complex.reCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_on]
            exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by simp
          rw [hint, Complex.zero_re] at hc; exact hc
      have him0 := eq_zero_on_boxSetND_of_orthogonal_bumps hL
        (Complex.continuous_im.comp (hcont_div hA_c2 (hut.comp hΦ_c2))) fun φ hφ hφ_b => by
          have hc := congrArg Complex.im (horth φ hφ hφ_b)
          have hint_on : IntegrableOn
              (fun x => ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x)
              (boxSetND b3 L) :=
            integrableOn_boxSetND_of_continuous b3 L
              ((Complex.continuous_ofReal.comp hφ.continuous).mul
                (hcont_div hA_c2 (hut.comp hΦ_c2)))
          have hint : (∫ x in boxSetND b3 L, ((φ x : ℝ) : ℂ) *
              divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x).im =
              ∫ x in boxSetND b3 L, φ x * (divAnisoOpND b3 (anisoRealToC A) (ut ∘ Φ) x).im := by
            rw [← Complex.imCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_on]
            exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by simp
          rw [hint, Complex.zero_im] at hc; exact hc
      intro x hx; exact Complex.ext (hre0 x hx) (him0 x hx)
    · intro hpA
      have horth : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ →
          (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
            φ (boxPoint b3 j (L / 2) y) = 0 ∧ φ (boxPoint b3 j (-L / 2) y) = 0) →
          ∫ x in boxSetND b3 L,
            ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC Atilde) ut x = 0 := by
        intro φ hφ hφ_b
        have hφΦ_b : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
            (φ ∘ Φ) (boxPoint b3 j (L / 2) y) = 0 ∧ (φ ∘ Φ) (boxPoint b3 j (-L / 2) y) = 0 :=
          fun j y hy => by
            obtain ⟨hp, hn⟩ := hΦ_bdry j y hy
            simpa [Function.comp_apply, hp, hn] using hφ_b j y hy
        have hφc : ContDiff ℝ 2 (fun z => (φ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
        rw [hdiv_test hA_tilde_c2 hut φ hφ hφ_b, hcomplex_energy_eq hφc hut,
          ← neg_eq_zero, neg_neg, ← neg_eq_zero]
        have hcomp_c : ((fun z => (φ z : ℂ)) ∘ Φ) = fun z => ((φ ∘ Φ) z : ℂ) := rfl
        rw [hcomp_c, ← hdiv_test hA_c2 (hut.comp hΦ_c2) (φ ∘ Φ) (hφ.comp hΦ_c2) hφΦ_b]
        rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (g := fun _ => (0 : ℂ))
          fun x hx => by rw [hpA x hx, mul_zero]]
        simp
      have hre0 := eq_zero_on_boxSetND_of_orthogonal_bumps hL
        (Complex.continuous_re.comp (hcont_div hA_tilde_c2 hut)) fun φ hφ hφ_b => by
          have hc := congrArg Complex.re (horth φ hφ hφ_b)
          have hint_on : IntegrableOn
              (fun x => ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC Atilde) ut x)
              (boxSetND b3 L) :=
            integrableOn_boxSetND_of_continuous b3 L
              ((Complex.continuous_ofReal.comp hφ.continuous).mul (hcont_div hA_tilde_c2 hut))
          have hint : (∫ x in boxSetND b3 L, ((φ x : ℝ) : ℂ) *
              divAnisoOpND b3 (anisoRealToC Atilde) ut x).re =
              ∫ x in boxSetND b3 L,
                φ x * (divAnisoOpND b3 (anisoRealToC Atilde) ut x).re := by
            rw [← Complex.reCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_on]
            exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by simp
          rw [hint, Complex.zero_re] at hc; exact hc
      have him0 := eq_zero_on_boxSetND_of_orthogonal_bumps hL
        (Complex.continuous_im.comp (hcont_div hA_tilde_c2 hut)) fun φ hφ hφ_b => by
          have hc := congrArg Complex.im (horth φ hφ hφ_b)
          have hint_on : IntegrableOn
              (fun x => ((φ x : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC Atilde) ut x)
              (boxSetND b3 L) :=
            integrableOn_boxSetND_of_continuous b3 L
              ((Complex.continuous_ofReal.comp hφ.continuous).mul (hcont_div hA_tilde_c2 hut))
          have hint : (∫ x in boxSetND b3 L, ((φ x : ℝ) : ℂ) *
              divAnisoOpND b3 (anisoRealToC Atilde) ut x).im =
              ∫ x in boxSetND b3 L,
                φ x * (divAnisoOpND b3 (anisoRealToC Atilde) ut x).im := by
            rw [← Complex.imCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_on]
            exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by simp
          rw [hint, Complex.zero_im] at hc; exact hc
      intro x hx; exact Complex.ext (hre0 x hx) (him0 x hx)
  -- Assemble HasEqualAnisoDtN L Atilde A
  intro g hg
  obtain ⟨u, hu, hpu, htu⟩ := hsol_A g hg
  refine ⟨⟨u ∘ Ψ, hu.comp hΨ_c2, ?_, ?_⟩, ⟨u, hu, hpu, htu⟩, ?_⟩
  · refine (hpde_iff (hu.comp hΨ_c2)).mpr fun x hx => ?_
    have hcont1 : Continuous (divAnisoOpND b3 (anisoRealToC A) ((u ∘ Ψ) ∘ Φ)) := by
      unfold divAnisoOpND
      exact continuous_finsetSum _ fun i _ => continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j ((hu.comp hΨ_c2).comp hΦ_c2)))
    have hcont2 : Continuous (divAnisoOpND b3 (anisoRealToC A) u) := by
      unfold divAnisoOpND
      exact continuous_finsetSum _ fun i _ => continuous_dirDeriv_of_contDiff1 i
        (ContDiff.sum fun j _ => ((hAc i j).of_le (by norm_num)).mul (contDiff_dirDeriv b3 j hu))
    have heq_all : divAnisoOpND b3 (anisoRealToC A) ((u ∘ Ψ) ∘ Φ) x =
        divAnisoOpND b3 (anisoRealToC A) u x := by
      have hint : ∀ z ∈ boxInt3D L,
          divAnisoOpND b3 (anisoRealToC A) ((u ∘ Ψ) ∘ Φ) z =
            divAnisoOpND b3 (anisoRealToC A) u z := fun z hz => by
        have hev : ((u ∘ Ψ) ∘ Φ) =ᶠ[𝓝 z] u := by
          filter_upwards [(isOpen_boxInt3D L).mem_nhds hz] with w hw
          simp [Function.comp_apply, hleft w (boxInt3D_subset_boxSetND L hw)]
        exact divAnisoOpND_eq_of_eventuallyEq _ hev
      exact (isClosed_eq hcont1 hcont2).closure_subset_iff.mpr hint (mem_closure_boxInt3D hL hx)
    rw [heq_all, hpu x hx]
  · intro j y hy
    obtain ⟨hp, hn⟩ := hΨ_bdry j y hy
    simpa [Function.comp_apply, hp, hn] using htu j y hy
  · intro u₁ u₂ w hu₁ hu₂ hw hp₁ hp₂ ht₁ ht₂
    have hg1 := box_aniso_greens_first_identity_ND b3 hL hAtildec hw hu₁
    have hg2 := box_aniso_greens_first_identity_ND b3 hL hAc (hw.comp hΦ_c2) (hu₁.comp hΦ_c2)
    have hg3 := box_aniso_greens_first_identity_ND b3 hL hAc hw (hu₁.comp hΦ_c2)
    have hg4 := box_aniso_greens_first_identity_ND b3 hL hAc hw hu₂
    have hpu1Φ : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A) (u₁ ∘ Φ) x = 0 :=
      (hpde_iff hu₁).mp hp₁
    have hfl1 : boxAnisoOutwardFluxND b3 L (anisoRealToC Atilde) w u₁ =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC Atilde x i j * dirDeriv b3 i w x * dirDeriv b3 j u₁ x := by
      rw [← hg1]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [hp₁ x hx, mul_zero, zero_add]
    have hfl2 : boxAnisoOutwardFluxND b3 L (anisoRealToC A) (w ∘ Φ) (u₁ ∘ Φ) =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i (w ∘ Φ) x * dirDeriv b3 j (u₁ ∘ Φ) x := by
      rw [← hg2]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [hpu1Φ x hx, mul_zero, zero_add]
    have hfl3 : boxAnisoOutwardFluxND b3 L (anisoRealToC A) w (u₁ ∘ Φ) =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i w x * dirDeriv b3 j (u₁ ∘ Φ) x := by
      rw [← hg3]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [hpu1Φ x hx, mul_zero, zero_add]
    have hfl4 : boxAnisoOutwardFluxND b3 L (anisoRealToC A) w u₂ =
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i w x * dirDeriv b3 j u₂ x := by
      rw [← hg4]; exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
        rw [hp₂ x hx, mul_zero, zero_add]
    have htr_w : HasSameBdryTrace L (w ∘ Φ) w := fun j y hy => by
      obtain ⟨hp, hn⟩ := hΦ_bdry j y hy; simp [Function.comp_apply, hp, hn]
    -- Show ∂_j(u₁ ∘ Φ) = ∂_j u₂ on Q_L via aniso_box_H1_apriori_est on d := u₁ ∘ Φ - u₂
    let d : R3 → ℂ := fun x => u₁ (Φ x) - u₂ x
    have hd : ContDiff ℝ 2 d := (hu₁.comp hΦ_c2).sub hu₂
    have hd_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        d (boxPoint b3 j (L / 2) y) = 0 ∧ d (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
      obtain ⟨hΦp, hΦn⟩ := hΦ_bdry j y hy
      obtain ⟨h1p, h1n⟩ := ht₁ j y hy
      obtain ⟨h2p, h2n⟩ := ht₂ j y hy
      simp [d, hΦp, hΦn, h1p, h1n, h2p, h2n]
    have hd_pde : ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A) d x = 0 := fun x hx => by
      change divAnisoOpND b3 (anisoRealToC A) (fun z => (u₁ ∘ Φ) z - u₂ z) x = 0
      rw [divAnisoOpND_sub (fun i j => (hAc i j).of_le (by norm_num)) (hu₁.comp hΦ_c2) hu₂ x,
        hpu1Φ x hx, hp₂ x hx, sub_self]
    have hap := aniso_box_H1_apriori_est hL hc_min hA_c2 hA_ell hd hd_bdry
    have hrhs0 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) d x‖ ^ 2 = 0 := by
      rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (g := fun _ => (0 : ℝ))
        fun x hx => by rw [hd_pde x hx, norm_zero, zero_pow two_ne_zero]]
      simp
    rw [hrhs0, mul_zero] at hap
    have hgn_cont : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j d x‖ ^ 2) :=
      continuous_finsetSum _ fun j _ => (continuous_dirDeriv b3 j hd).norm.pow 2
    have hgn_zero := eq_zero_on_boxSetND_of_nonneg_integral_le_zero hL hgn_cont
      (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _) hap
    have hdir_eq : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3,
        dirDeriv b3 j (u₁ ∘ Φ) x = dirDeriv b3 j u₂ x := fun x hx j => by
      have hsum0 := hgn_zero x hx
      have hterm0 : ‖dirDeriv b3 j d x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
      have hd0 : dirDeriv b3 j d x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      have hsub : dirDeriv b3 j d x = dirDeriv b3 j (u₁ ∘ Φ) x - dirDeriv b3 j u₂ x := by
        change (fderiv ℝ (u₁ ∘ Φ - u₂) x) (b3 j) =
          (fderiv ℝ (u₁ ∘ Φ) x) (b3 j) - (fderiv ℝ u₂ x) (b3 j)
        have hf1 := ((hu₁.comp hΦ_c2).differentiable (by norm_num) x).hasFDerivAt
        have hf2 := (hu₂.differentiable (by norm_num) x).hasFDerivAt
        rw [(hf1.sub hf2).fderiv, hf1.fderiv, hf2.fderiv]
        rfl
      exact sub_eq_zero.mp (hsub.symm.trans hd0)
    have hfl_eq : boxAnisoOutwardFluxND b3 L (anisoRealToC A) w (u₁ ∘ Φ) =
        boxAnisoOutwardFluxND b3 L (anisoRealToC A) w u₂ := by
      rw [hfl3, hfl4]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hdir_eq x hx j]
    calc boxAnisoOutwardFluxND b3 L (anisoRealToC Atilde) w u₁
        = ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC Atilde x i j * dirDeriv b3 i w x * dirDeriv b3 j u₁ x := hfl1
      _ = ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC A x i j * dirDeriv b3 i (w ∘ Φ) x * dirDeriv b3 j (u₁ ∘ Φ) x :=
          hcomplex_energy_eq hw hu₁
      _ = boxAnisoOutwardFluxND b3 L (anisoRealToC A) (w ∘ Φ) (u₁ ∘ Φ) := hfl2.symm
      _ = boxAnisoOutwardFluxND b3 L (anisoRealToC A) w (u₁ ∘ Φ) :=
          boxAnisoOutwardFluxND_congr_left htr_w
      _ = boxAnisoOutwardFluxND b3 L (anisoRealToC A) w u₂ := hfl_eq

/-- Symmetry of equal Dirichlet-to-Neumann maps. -/
theorem hasEqualAnisoDtN_symm {L : ℝ} {A₁ A₂ : AnisoMatR 3}
    (h : HasEqualAnisoDtN L A₁ A₂) : HasEqualAnisoDtN L A₂ A₁ := fun g hg => by
  obtain ⟨h1, h2, hflux⟩ := h g hg
  exact ⟨h2, h1, fun u₂ u₁ w hu₂ hu₁ hw hp₂ hp₁ ht₂ ht₁ =>
    (hflux u₁ u₂ w hu₁ hu₂ hw hp₁ hp₂ ht₁ ht₂).symm⟩

/-- Transitivity of equal Dirichlet-to-Neumann maps. -/
theorem hasEqualAnisoDtN_trans {L : ℝ} {A₁ A₂ A₃ : AnisoMatR 3}
    (h12 : HasEqualAnisoDtN L A₁ A₂) (h23 : HasEqualAnisoDtN L A₂ A₃) :
    HasEqualAnisoDtN L A₁ A₃ := fun g hg => by
  obtain ⟨he1, he2, hfl12⟩ := h12 g hg
  obtain ⟨_, he3, hfl23⟩ := h23 g hg
  refine ⟨he1, he3, fun u₁ u₃ w hu₁ hu₃ hw hp₁ hp₃ ht₁ ht₃ => ?_⟩
  obtain ⟨u₂, hu₂, hp₂, ht₂⟩ := he2
  exact (hfl12 u₁ u₂ w hu₁ hu₂ hw hp₁ hp₂ ht₁ ht₂).trans
    (hfl23 u₂ u₃ w hu₂ hu₃ hw hp₂ hp₃ ht₂ ht₃)

/-- **Global Real-Analytic 3D Anisotropic Calderón Theorem Up to Boundary-Fixing Diffeomorphism
(Lee–Uhlmann 1989):**
suppose two uniformly elliptic `C²` conductivities `A₁, A₂` have equal Dirichlet-to-Neumann maps
on `Q_L`, and two `C²` boundary-fixing diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` of `Q_L` put
`A₁, A₂` into smooth real-analytic boundary normal gauges `Ã₁ = (Φ₁)_* A₁` and `Ã₂ = (Φ₂)_* A₂`
on a preconnected domain `U ⊇ B(p₀, r_g)`. Then `Ã₁ x = Ã₂ x` for EVERY `x ∈ U`, i.e., `A₁` and
`A₂` agree globally on `U` up to the boundary-fixing diffeomorphism `Ψ₂ ∘ Φ₁`. -/
theorem real_analytic_anisotropic_calderon_up_to_diffeo_3D
    {L c_min C_max r_g : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (hA₁_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hΦ₁_c2 : ContDiff ℝ 2 Φ₁) (hΨ₁_c2 : ContDiff ℝ 2 Ψ₁)
    (hΦ₂_c2 : ContDiff ℝ 2 Φ₂) (hΨ₂_c2 : ContDiff ℝ 2 Ψ₂)
    (himg₁ : Φ₁ '' boxSetND b3 L = boxSetND b3 L) (hinj₁ : Set.InjOn Φ₁ (boxSetND b3 L))
    (hleft₁ : ∀ x ∈ boxSetND b3 L, Ψ₁ (Φ₁ x) = x)
    (hright₁ : ∀ x ∈ boxSetND b3 L, Φ₁ (Ψ₁ x) = x)
    (hdet₁ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₁ x).det ≠ 0)
    (hΦ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (himg₂ : Φ₂ '' boxSetND b3 L = boxSetND b3 L) (hinj₂ : Set.InjOn Φ₂ (boxSetND b3 L))
    (hleft₂ : ∀ x ∈ boxSetND b3 L, Ψ₂ (Φ₂ x) = x)
    (hright₂ : ∀ x ∈ boxSetND b3 L, Φ₂ (Ψ₂ x) = x)
    (hdet₂ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₂ x).det ≠ 0)
    (hΦ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hAtilde₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j))
    (hAtilde₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j))
    (hAtilde₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j) U)
    (hAtilde₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j) U)
    (hEtilde₁ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hEtilde₂ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    ∀ x ∈ U,
      pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x =
      pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x := by
  have hdtn₁ := hasEqualAnisoDtN_pushforward_of_fix_bdry hL hc_min hΦ₁_c2 hΨ₁_c2 hA₁_c2 hE₁
    (fun i j => (hAtilde₁_sm i j).of_le (by simp)) himg₁ hinj₁ hleft₁ hright₁ hdet₁ hΦ₁_bdry
    hΨ₁_bdry (fun g hg => (hdtn g hg).1)
  have hdtn₂ := hasEqualAnisoDtN_pushforward_of_fix_bdry hL hc_min hΦ₂_c2 hΨ₂_c2 hA₂_c2 hE₂
    (fun i j => (hAtilde₂_sm i j).of_le (by simp)) himg₂ hinj₂ hleft₂ hright₂ hdet₂ hΦ₂_bdry
    hΨ₂_bdry (fun g hg => (hdtn g hg).2.1)
  have hdtn_tilde := hasEqualAnisoDtN_trans (hasEqualAnisoDtN_trans hdtn₁ hdtn)
    (hasEqualAnisoDtN_symm hdtn₂)
  exact real_analytic_anisotropic_calderon_bdryNormal_3D hL hc_min hr_g hU_conn hx0 hx1 hball_sub
    hAtilde₁_sm hAtilde₂_sm hAtilde₁_an hAtilde₂_an hEtilde₁ hEtilde₂ hBNG₁ hBNG₂ hdtn_tilde

/-- **Real-Analytic 3D Anisotropic Calderón Capstone (Lee–Uhlmann 1989 / Kohn–Vogelius 1984):**
bundles both the full infinite-order boundary jet determination (`∀ m : ℕ`) and global
real-analytic uniqueness in boundary normal gauge on any connected domain `U ⊇ B(p₀, r_g)`.
Note: general smooth (non-analytic) 3D anisotropic Calderón without product/CTA structure
remains a famous open problem in inverse problems. -/
theorem real_analytic_anisotropic_calderon_3D_capstone
    {L c_min C_max r_g δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hδ : 0 < δ) (hδrg : δ < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0δ : |x₀ 0| + δ < L / 2) (hx1δ : |x₀ 1| + δ < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    (∀ (m : ℕ) (x' : R2), x' ∈ Metric.ball x₀ δ → ∀ (i j : Fin 3),
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
      iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2))) ∧
    (∀ x ∈ U, A₁ x = A₂ x) := by
  exact ⟨aniso_full_boundary_jet_determination_3D hL hc_min hδ hδrg hA₁_sm hA₂_sm hE₁ hE₂
    hx0δ hx1δ hBNG₁ hBNG₂ hdtn,
    real_analytic_anisotropic_calderon_bdryNormal_3D hL hc_min (lt_trans hδ hδrg) hU_conn
      (by linarith) (by linarith) hball_sub hA₁_sm hA₂_sm hA₁_an hA₂_an hE₁ hE₂ hBNG₁ hBNG₂
      hdtn⟩

end GlobalRealAnalyticUniqueness

end MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
