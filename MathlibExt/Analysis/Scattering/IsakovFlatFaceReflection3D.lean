/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Isakov flat-face reflection and quantitative 3D corner non-scattering (AH15)

Formalizes Novel 4A in two complementary parts connecting flat-face reflection rigidity to
CGO–Laplace quantitative 3D corner scattering:

1. **`FlatFaceReflection3D`:**
   - Isometric reflection `reflectLin`, affine hyperplane reflection `reflectPlane`, involution,
     inner-product flip, fixed-point characterization, and `ContDiff` regularity.
   - Exact Laplacian invariance `laplacian_comp_reflectPlane` under reflection across any plane
     with unit normal `ν`.
   - Odd (Dirichlet) and even (Neumann) Schwarz-type Helmholtz reflection across a flat face
     (`helmholtz_oddReflection_negHalf`, `helmholtz_evenReflection_negHalf`) and the Isakov
     flat-face obstruction `isakov_flat_face_no_C2_vanishing` forbidding a `C²` scattered field
     from vanishing across a flat face where the source has a nonzero one-sided limit.
2. **`OctantCornerCGOLaplace3D`:**
   - Positive octant `octant3D`, corner cube `cornerCube δ`, unit orthogonal directions
     `cornerMu = (1/√3, 1/√3, 1/√3)` and `cornerNu = (1/√2, -1/√2, 0)`, and the null-shell
     CGO wave `cornerCgoWave k τ` solving `(Δ + k²) w = 0` everywhere on `ℝ³`.
   - Exact 1D Laplace integrals, 3D octant Fubini factorization, exact closed-form octant CGO
     Laplace integral `√3 / (τ * ((5/6) τ² + k²/2))`, lower bound `1 / τ³` for `|k| ≤ τ`, linear
     moment bound `27 / τ⁴`, and exterior corner-cube tail bound `27 / (δ τ⁴)`.
3. **`CornerNonScattering3D`:**
   - Explicit threshold `cornerTau0 k δ c₀ L_lip M` and quantitative lower bound
     `‖q₀‖ / (2 τ³) ≤ ‖∫_{octant3D} f · cornerCgoWave k τ‖`.
   - Boundary-flux lower bound `corner_boxBoundaryFlux_lower_bound_3D` via
     `box_helmholtz_greens_identity_ND`.
   - Quantitative corner non-scattering `corner_farField_ne_zero_3D` via
     `RellichVolumePotential3DND.helmholtzVolumeRaw_eq_zero_of_farField_eq_zero`.
4. **`Capstone`:**
   - `isakov_flat_face_reflection_and_corner_scattering_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R SupportedL2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
  (e3 laplacian_eq_sum_fderiv_apply iteratedFDeriv_two_eq_fderiv_apply
   continuous_laplacian_of_contDiff)

/-! ## Section 1: Flat-face reflection and Isakov `C²` obstruction -/

section FlatFaceReflection3D

/-- Linear Householder reflection across the hyperplane orthogonal to `ν`. -/
def reflectLinFun (ν x : R3) : R3 :=
  x - (2 * ⟪x, ν⟫) • ν

theorem reflectLinFun_add (ν x y : R3) :
    reflectLinFun ν (x + y) = reflectLinFun ν x + reflectLinFun ν y := by
  unfold reflectLinFun
  rw [inner_add_left, mul_add, add_smul]
  abel

theorem reflectLinFun_smul (ν : R3) (c : ℝ) (x : R3) :
    reflectLinFun ν (c • x) = c • reflectLinFun ν x := by
  unfold reflectLinFun
  rw [real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

theorem reflectLinFun_involutive {ν : R3} (hν : ‖ν‖ = 1) (x : R3) :
    reflectLinFun ν (reflectLinFun ν x) = x := by
  unfold reflectLinFun
  have h1 : ⟪x - (2 * ⟪x, ν⟫) • ν, ν⟫ = -⟪x, ν⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    ring
  rw [h1, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem norm_reflectLinFun {ν : R3} (hν : ‖ν‖ = 1) (x : R3) :
    ‖reflectLinFun ν x‖ = ‖x‖ := by
  have hsq : ‖reflectLinFun ν x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold reflectLinFun
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one,
      real_inner_smul_right, sq_abs]
    ring
  nlinarith [norm_nonneg (reflectLinFun ν x), norm_nonneg x]

/-- Linear isometric reflection across the hyperplane `ν⊥` for a unit vector `ν`. -/
def reflectLin {ν : R3} (hν : ‖ν‖ = 1) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := reflectLinFun ν
  invFun := reflectLinFun ν
  map_add' := reflectLinFun_add ν
  map_smul' := reflectLinFun_smul ν
  left_inv := reflectLinFun_involutive hν
  right_inv := reflectLinFun_involutive hν
  norm_map' := norm_reflectLinFun hν

@[simp]
theorem reflectLin_apply {ν : R3} (hν : ‖ν‖ = 1) (x : R3) :
    reflectLin hν x = reflectLinFun ν x := rfl

@[simp]
theorem reflectLin_symm {ν : R3} (hν : ‖ν‖ = 1) :
    (reflectLin hν).symm = reflectLin hν := rfl

/-- Affine reflection across the hyperplane `{x | ⟪x - x₀, ν⟫ = 0}`. -/
def reflectPlane (ν x₀ x : R3) : R3 :=
  x - (2 * ⟪x - x₀, ν⟫) • ν

theorem reflectPlane_eq_reflectLin_add {ν : R3} (hν : ‖ν‖ = 1) (x₀ x : R3) :
    reflectPlane ν x₀ x = reflectLin hν x + (2 * ⟪x₀, ν⟫) • ν := by
  unfold reflectPlane
  change x - (2 * ⟪x - x₀, ν⟫) • ν = (x - (2 * ⟪x, ν⟫) • ν) + (2 * ⟪x₀, ν⟫) • ν
  rw [inner_sub_left, mul_sub, sub_smul]
  abel

theorem inner_reflectPlane {ν : R3} (hν : ‖ν‖ = 1) (x₀ x : R3) :
    ⟪reflectPlane ν x₀ x - x₀, ν⟫ = -⟪x - x₀, ν⟫ := by
  unfold reflectPlane
  have heq : x - (2 * ⟪x - x₀, ν⟫) • ν - x₀ = (x - x₀) - (2 * ⟪x - x₀, ν⟫) • ν := by abel
  rw [heq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  ring

theorem reflectPlane_involutive {ν : R3} (hν : ‖ν‖ = 1) (x₀ x : R3) :
    reflectPlane ν x₀ (reflectPlane ν x₀ x) = x := by
  have h := inner_reflectPlane hν x₀ x
  unfold reflectPlane at h ⊢
  rw [h, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem reflectPlane_eq_self_iff {ν : R3} (hν : ‖ν‖ = 1) (x₀ x : R3) :
    reflectPlane ν x₀ x = x ↔ ⟪x - x₀, ν⟫ = 0 := by
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hν
    norm_num at hν
  unfold reflectPlane
  rw [sub_eq_self, smul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hν0
  · intro h
    left
    linarith

theorem contDiff_reflectPlane {ν : R3} (hν : ‖ν‖ = 1) (x₀ : R3) :
    ContDiff ℝ 2 (reflectPlane ν x₀) := by
  have hfun : reflectPlane ν x₀ =
      fun x => (reflectLin hν).toContinuousLinearMap x + (2 * ⟪x₀, ν⟫) • ν :=
    funext fun x => reflectPlane_eq_reflectLin_add hν x₀ x
  rw [hfun]
  exact ((reflectLin hν).toContinuousLinearMap.contDiff).add contDiff_const

private theorem hasFDerivAt_reflectPlane {ν : R3} (hν : ‖ν‖ = 1) (x₀ x : R3) :
    HasFDerivAt (reflectPlane ν x₀) (reflectLin hν).toContinuousLinearMap x := by
  have hfun : reflectPlane ν x₀ =
      fun y => (reflectLin hν).toContinuousLinearMap y + (2 * ⟪x₀, ν⟫) • ν :=
    funext fun y => reflectPlane_eq_reflectLin_add hν x₀ y
  rw [hfun]
  exact ((reflectLin hν).toContinuousLinearMap.hasFDerivAt).add_const _

/-- Exact invariance of the Laplacian under affine reflection across a plane with unit normal. -/
theorem laplacian_comp_reflectPlane {ν : R3} (hν : ‖ν‖ = 1) (x₀ : R3)
    {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    Δ (fun y => f (reflectPlane ν x₀ y)) x = Δ f (reflectPlane ν x₀ x) := by
  set R : R3 →L[ℝ] R3 := (reflectLin hν).toContinuousLinearMap
  have hcomp_cd : ContDiff ℝ 2 (fun y => f (reflectPlane ν x₀ y)) :=
    hf.comp (contDiff_reflectPlane hν x₀)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf_fderiv_cd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf_fderiv_d : Differentiable ℝ (fderiv ℝ f) := hf_fderiv_cd.differentiable one_ne_zero
  have hfirst : ∀ (v y : R3),
      fderiv ℝ (fun z => f (reflectPlane ν x₀ z)) y v = fderiv ℝ f (reflectPlane ν x₀ y) (R v) := by
    intro v y
    have hd := (hf1 (reflectPlane ν x₀ y)).hasFDerivAt.comp y (hasFDerivAt_reflectPlane hν x₀ y)
    change fderiv ℝ (f ∘ reflectPlane ν x₀) y v = _
    rw [hd.fderiv]
    rfl
  have hsecond : ∀ v : R3,
      fderiv ℝ (fun y => fderiv ℝ (fun z => f (reflectPlane ν x₀ z)) y v) x v =
        iteratedFDeriv ℝ 2 f (reflectPlane ν x₀ x) ![R v, R v] := by
    intro v
    have hfun : (fun y => fderiv ℝ (fun z => f (reflectPlane ν x₀ z)) y v) =
        fun y => fderiv ℝ f (reflectPlane ν x₀ y) (R v) := funext (hfirst v)
    rw [hfun, iteratedFDeriv_two_eq_fderiv_apply hf (reflectPlane ν x₀ x) (R v)]
    have hg : DifferentiableAt ℝ (fun z => fderiv ℝ f z (R v)) (reflectPlane ν x₀ x) :=
      (hf_fderiv_d.clm_apply (differentiable_const (R v))) (reflectPlane ν x₀ x)
    have hd := hg.hasFDerivAt.comp x (hasFDerivAt_reflectPlane hν x₀ x)
    change fderiv ℝ ((fun z => fderiv ℝ f z (R v)) ∘ reflectPlane ν x₀) x v = _
    rw [hd.fderiv]
    rfl
  rw [laplacian_eq_sum_fderiv_apply hcomp_cd x,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (e3.map (reflectLin hν))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsecond (e3 i)]
  rfl

/-- Open positive half-space `{x | 0 < ⟪x - x₀, ν⟫}`. -/
def posHalf (ν x₀ : R3) : Set R3 := {x : R3 | 0 < ⟪x - x₀, ν⟫}

/-- Open negative half-space `{x | ⟪x - x₀, ν⟫ < 0}`. -/
def negHalf (ν x₀ : R3) : Set R3 := {x : R3 | ⟪x - x₀, ν⟫ < 0}

/-- Odd (Dirichlet-preserving) reflection of `u` across the plane through `x₀` with normal `ν`. -/
def oddReflect (ν x₀ : R3) (u : R3 → ℂ) (x : R3) : ℂ :=
  -u (reflectPlane ν x₀ x)

/-- Even (Neumann-preserving) reflection of `u` across the plane through `x₀` with normal `ν`. -/
def evenReflect (ν x₀ : R3) (u : R3 → ℂ) (x : R3) : ℂ :=
  u (reflectPlane ν x₀ x)

theorem reflectPlane_mem_posHalf_of_mem_negHalf {ν : R3} (hν : ‖ν‖ = 1) {x₀ x : R3}
    (hx : x ∈ negHalf ν x₀) : reflectPlane ν x₀ x ∈ posHalf ν x₀ := by
  change 0 < ⟪reflectPlane ν x₀ x - x₀, ν⟫
  rw [inner_reflectPlane hν]
  exact neg_pos.mpr hx

theorem oddReflect_on_plane {ν : R3} (hν : ‖ν‖ = 1) {x₀ x : R3}
    (hx : ⟪x - x₀, ν⟫ = 0) (u : R3 → ℂ) :
    oddReflect ν x₀ u x = -u x := by
  unfold oddReflect
  rw [(reflectPlane_eq_self_iff hν x₀ x).mpr hx]

theorem evenReflect_on_plane {ν : R3} (hν : ‖ν‖ = 1) {x₀ x : R3}
    (hx : ⟪x - x₀, ν⟫ = 0) (u : R3 → ℂ) :
    evenReflect ν x₀ u x = u x := by
  unfold evenReflect
  rw [(reflectPlane_eq_self_iff hν x₀ x).mpr hx]

theorem fderiv_oddReflect_normal {ν : R3} (hν : ‖ν‖ = 1) {x₀ x : R3}
    (hx : ⟪x - x₀, ν⟫ = 0) {u : R3 → ℂ} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (oddReflect ν x₀ u) x ν = fderiv ℝ u x ν := by
  have hrx : reflectPlane ν x₀ x = x := (reflectPlane_eq_self_iff hν x₀ x).mpr hx
  have hRν : reflectLin hν ν = -ν := by
    change ν - (2 * ⟪ν, ν⟫) • ν = -ν
    rw [real_inner_self_eq_norm_sq, hν, one_pow, mul_one, two_smul]
    abel
  have hd_comp : HasFDerivAt (fun y => u (reflectPlane ν x₀ y))
      ((fderiv ℝ u x).comp (reflectLin hν).toContinuousLinearMap) x := by
    have hu' : HasFDerivAt u (fderiv ℝ u x) (reflectPlane ν x₀ x) := hrx.symm ▸ hu.hasFDerivAt
    exact hu'.comp x (hasFDerivAt_reflectPlane hν x₀ x)
  have hd : HasFDerivAt (oddReflect ν x₀ u)
      (-((fderiv ℝ u x).comp (reflectLin hν).toContinuousLinearMap)) x := hd_comp.neg
  rw [hd.fderiv]
  change -(fderiv ℝ u x (reflectLin hν ν)) = fderiv ℝ u x ν
  rw [hRν, map_neg, neg_neg]

theorem fderiv_evenReflect_normal {ν : R3} (hν : ‖ν‖ = 1) {x₀ x : R3}
    (hx : ⟪x - x₀, ν⟫ = 0) {u : R3 → ℂ} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (evenReflect ν x₀ u) x ν = -fderiv ℝ u x ν := by
  have hrx : reflectPlane ν x₀ x = x := (reflectPlane_eq_self_iff hν x₀ x).mpr hx
  have hRν : reflectLin hν ν = -ν := by
    change ν - (2 * ⟪ν, ν⟫) • ν = -ν
    rw [real_inner_self_eq_norm_sq, hν, one_pow, mul_one, two_smul]
    abel
  have hd : HasFDerivAt (evenReflect ν x₀ u)
      ((fderiv ℝ u x).comp (reflectLin hν).toContinuousLinearMap) x := by
    have hu' : HasFDerivAt u (fderiv ℝ u x) (reflectPlane ν x₀ x) := hrx.symm ▸ hu.hasFDerivAt
    exact hu'.comp x (hasFDerivAt_reflectPlane hν x₀ x)
  rw [hd.fderiv]
  change fderiv ℝ u x (reflectLin hν ν) = -fderiv ℝ u x ν
  rw [hRν, map_neg]

/-- Odd reflection preserves the homogeneous Helmholtz PDE across a flat face. -/
theorem helmholtz_oddReflection_negHalf {ν : R3} (hν : ‖ν‖ = 1) (x₀ : R3) (k : ℝ)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ y ∈ posHalf ν x₀, Δ u y + (k : ℂ) ^ 2 * u y = 0)
    {x : R3} (hx : x ∈ negHalf ν x₀) :
    Δ (oddReflect ν x₀ u) x + (k : ℂ) ^ 2 * oddReflect ν x₀ u x = 0 := by
  have hfun : oddReflect ν x₀ u = -(fun y => u (reflectPlane ν x₀ y)) := rfl
  rw [hfun, InnerProductSpace.laplacian_neg]
  change -(Δ (fun y => u (reflectPlane ν x₀ y)) x) + (k : ℂ) ^ 2 * -u (reflectPlane ν x₀ x) = 0
  rw [laplacian_comp_reflectPlane hν x₀ hu x]
  have hp := hpde (reflectPlane ν x₀ x) (reflectPlane_mem_posHalf_of_mem_negHalf hν hx)
  linear_combination -hp

/-- Even reflection preserves the homogeneous Helmholtz PDE across a flat face. -/
theorem helmholtz_evenReflection_negHalf {ν : R3} (hν : ‖ν‖ = 1) (x₀ : R3) (k : ℝ)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ y ∈ posHalf ν x₀, Δ u y + (k : ℂ) ^ 2 * u y = 0)
    {x : R3} (hx : x ∈ negHalf ν x₀) :
    Δ (evenReflect ν x₀ u) x + (k : ℂ) ^ 2 * evenReflect ν x₀ u x = 0 := by
  change Δ (fun y => u (reflectPlane ν x₀ y)) x + (k : ℂ) ^ 2 * u (reflectPlane ν x₀ x) = 0
  rw [laplacian_comp_reflectPlane hν x₀ hu x]
  exact hpde (reflectPlane ν x₀ x) (reflectPlane_mem_posHalf_of_mem_negHalf hν hx)

/-- **Isakov flat-face `C²` obstruction:** no `ContDiff ℝ 2` function `u` can satisfy
`(Δ + k²) u = 0` on the negative half-space and `(Δ + k²) u = -f` on the positive half-space
when `f` approaches a nonzero limit `f₀` from the positive side at `x₀`. -/
theorem isakov_flat_face_no_C2_vanishing {ν : R3} (hν : ‖ν‖ = 1) (x₀ : R3) (k : ℝ)
    {u f : R3 → ℂ} {f₀ : ℂ} (hu : ContDiff ℝ 2 u)
    (hneg : ∀ x ∈ negHalf ν x₀, Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hpos : ∀ x ∈ posHalf ν x₀, Δ u x + (k : ℂ) ^ 2 * u x = -f x)
    (hf : Tendsto f (𝓝[posHalf ν x₀] x₀) (𝓝 f₀)) (hf₀ : f₀ ≠ 0) :
    False := by
  set g : R3 → ℂ := fun x => Δ u x + (k : ℂ) ^ 2 * u x
  have hg_cont : Continuous g :=
    (continuous_laplacian_of_contDiff hu).add (continuous_const.mul hu.continuous)
  have hinv_t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpos_seq : Tendsto (fun n : ℕ => x₀ + ((n : ℝ) + 1)⁻¹ • ν) atTop (𝓝[posHalf ν x₀] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using tendsto_const_nhds.add (hinv_t.smul_const ν)
    · change 0 < ⟪x₀ + ((n : ℝ) + 1)⁻¹ • ν - x₀, ν⟫
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one]
      positivity
  have hneg_seq : Tendsto (fun n : ℕ => x₀ - ((n : ℝ) + 1)⁻¹ • ν) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.sub (hinv_t.smul_const ν)
  have hneg_lim : Tendsto (fun n : ℕ => g (x₀ - ((n : ℝ) + 1)⁻¹ • ν)) atTop (𝓝 (g x₀)) :=
    (hg_cont.tendsto x₀).comp hneg_seq
  have hneg_zero : ∀ n : ℕ, g (x₀ - ((n : ℝ) + 1)⁻¹ • ν) = 0 := fun n => by
    refine hneg _ ?_
    change ⟪x₀ - ((n : ℝ) + 1)⁻¹ • ν - x₀, ν⟫ < 0
    have heq : x₀ - ((n : ℝ) + 1)⁻¹ • ν - x₀ = -(((n : ℝ) + 1)⁻¹ • ν) := by abel
    rw [heq, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    exact neg_lt_zero.mpr (by positivity)
  have hg0 : g x₀ = 0 :=
    tendsto_nhds_unique hneg_lim (by simp_rw [hneg_zero]; exact tendsto_const_nhds)
  have hpos_lim : Tendsto (fun n : ℕ => g (x₀ + ((n : ℝ) + 1)⁻¹ • ν)) atTop (𝓝 (g x₀)) :=
    (hg_cont.tendsto x₀).comp (tendsto_nhdsWithin_iff.mp hpos_seq).1
  have hpos_eq : ∀ n : ℕ, g (x₀ + ((n : ℝ) + 1)⁻¹ • ν) = -f (x₀ + ((n : ℝ) + 1)⁻¹ • ν) :=
    fun n => hpos _ (by
      change 0 < ⟪x₀ + ((n : ℝ) + 1)⁻¹ • ν - x₀, ν⟫
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one]
      positivity)
  have hpos_lim_f : Tendsto (fun n : ℕ => -f (x₀ + ((n : ℝ) + 1)⁻¹ • ν)) atTop (𝓝 (-f₀)) :=
    (hf.comp hpos_seq).neg
  have heq : g x₀ = -f₀ :=
    tendsto_nhds_unique hpos_lim (by simp_rw [hpos_eq]; exact hpos_lim_f)
  rw [hg0] at heq
  exact hf₀ (neg_eq_zero.mp heq.symm)

end FlatFaceReflection3D

/-! ## Section 2: Octant corner CGO wave and exact 3D Laplace integrals -/

section OctantCornerCGOLaplace3D

/-- Open positive octant `{x ∈ ℝ³ | ∀ j, 0 < x j}`. -/
def octant3D : Set R3 := {x : R3 | ∀ j : Fin 3, 0 < x j}

/-- Open corner cube `{x ∈ ℝ³ | ∀ j, 0 < x j ∧ x j < δ}`. -/
def cornerCube (δ : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, 0 < x j ∧ x j < δ}

theorem measurableSet_octant3D : MeasurableSet octant3D := by
  have heq : octant3D = ⋂ j : Fin 3, {x : R3 | 0 < x j} := by
    ext x
    simp [octant3D]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  exact isOpen_lt continuous_const (EuclideanSpace.proj j).continuous |>.measurableSet

theorem measurableSet_cornerCube (δ : ℝ) : MeasurableSet (cornerCube δ) := by
  have heq : cornerCube δ = ⋂ j : Fin 3, {x : R3 | 0 < x j} ∩ {x : R3 | x j < δ} := by
    ext x
    simp [cornerCube]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  exact (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const).measurableSet

theorem cornerCube_subset_octant3D (δ : ℝ) : cornerCube δ ⊆ octant3D :=
  fun _ hx j => (hx j).1

/-- Unit direction `(1/√3, 1/√3, 1/√3)` pointing strictly into the positive octant. -/
def cornerMu : R3 := WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- Unit direction `(1/√2, -1/√2, 0)` orthogonal to `cornerMu`. -/
def cornerNu : R3 := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

theorem norm_cornerMu : ‖cornerMu‖ = 1 := by
  have hsq : ‖cornerMu‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [cornerMu, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  nlinarith [norm_nonneg cornerMu]

theorem norm_cornerNu : ‖cornerNu‖ = 1 := by
  have hsq : ‖cornerNu‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [cornerNu, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_sq, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg cornerNu]

theorem inner_cornerMu_cornerNu : ⟪cornerMu, cornerNu⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin 3, cornerNu i * cornerMu i = 0
  rw [Fin.sum_univ_three]
  simp only [cornerMu, cornerNu, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Complex wavevector `ζ(k, τ) = √(τ² + k²) · cornerNu + i τ · cornerMu`. -/
def cornerCgoVec (k τ : ℝ) : ComplexVec 3 where
  re := Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu
  im := τ • cornerMu

/-- Corner CGO plane wave `w_{k,τ}(x) = exp(i ζ(k, τ) · x)`. -/
def cornerCgoWave (k τ : ℝ) : R3 → ℂ :=
  cgoPlaneWaveND (cornerCgoVec k τ)

theorem cdotND_cornerCgoVec_self (k τ : ℝ) :
    cdotND (cornerCgoVec k τ) (cornerCgoVec k τ) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  have hre : ‖(cornerCgoVec k τ).re‖ ^ 2 = τ ^ 2 + k ^ 2 := by
    change ‖Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, norm_cornerNu, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
  have him : ‖(cornerCgoVec k τ).im‖ ^ 2 = τ ^ 2 := by
    change ‖τ • cornerMu‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, norm_cornerMu, mul_one, sq_abs]
  have horth : ⟪(cornerCgoVec k τ).re, (cornerCgoVec k τ).im⟫ = 0 := by
    change ⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, τ • cornerMu⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm cornerMu cornerNu,
      inner_cornerMu_cornerNu]
    ring
  rw [hre, him, horth]
  push_cast
  ring

theorem contDiff_cornerCgoWave (k τ : ℝ) : ContDiff ℝ 2 (cornerCgoWave k τ) := by
  have hfun : cornerCgoWave k τ =
      fun x : R3 => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) x) := by
    ext x
    simp [cornerCgoWave, cgoPlaneWaveND]
  rw [hfun]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul ((evalRCLMND (cornerCgoVec k τ)).contDiff))

theorem helmholtz_cornerCgoWave (k τ : ℝ) (x : R3) :
    Δ (cornerCgoWave k τ) x + (k : ℂ) ^ 2 * cornerCgoWave k τ x = 0 := by
  simpa [cornerCgoWave, cdotND_cornerCgoVec_self] using
    laplacian_cgoPlaneWaveND (cornerCgoVec k τ) x

private theorem cornerCgoWave_eq_prod (k τ : ℝ) (x : R3) :
    cornerCgoWave k τ x =
      ∏ j : Fin 3,
        Complex.exp
          ((![-(τ / Real.sqrt 3 : ℂ) +
                Complex.I * (Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℂ),
              -(τ / Real.sqrt 3 : ℂ) -
                Complex.I * (Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℂ),
              -(τ / Real.sqrt 3 : ℂ)] j) * (x j : ℂ)) := by
  unfold cornerCgoWave cgoPlaneWaveND evalRND cornerCgoVec
  rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, real_inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.I *
      (((Real.sqrt (τ ^ 2 + k ^ 2) * ∑ i : Fin 3, x i * cornerNu i : ℝ) : ℂ) +
        Complex.I * ((τ * ∑ i : Fin 3, x i * cornerMu i : ℝ) : ℂ)) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cornerMu, cornerNu, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem norm_cornerCgoWave (k τ : ℝ) (x : R3) :
    ‖cornerCgoWave k τ x‖ =
      Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
  unfold cornerCgoWave cgoPlaneWaveND evalRND cornerCgoVec
  rw [Complex.norm_exp]
  congr 1
  have hre : (Complex.I * ((⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, x⟫ : ℂ) +
      Complex.I * (⟪τ • cornerMu, x⟫ : ℂ))).re = -⟪τ • cornerMu, x⟫ := by
    simp [mul_add, mul_left_comm Complex.I]
  rw [hre, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  change -(τ * ∑ i : Fin 3, x i * cornerMu i) = _
  rw [Fin.sum_univ_three]
  simp only [cornerMu, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- 1D complex Laplace transform `∫₀^∞ exp(-a t) dt = 1 / a` for `Re a > 0`. -/
theorem integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ t : ℝ in Ioi 0, Complex.exp (-a * (t : ℂ)) = 1 / a := by
  rw [integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0]
  simp

/-- 1D real Laplace transform `∫₀^∞ exp(-a t) dt = 1 / a` for `a > 0`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, Real.exp (-a * t) = 1 / a := by
  rw [integral_exp_mul_Ioi (a := -a) (by linarith) 0]
  simp

private theorem hasDerivAt_mul_exp_antideriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(s / a + 1 / a ^ 2) * Real.exp (-a * s))
      (t * Real.exp (-a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(s / a + 1 / a ^ 2)) (-(1 / a)) t := by
    have h0 := (((hasDerivAt_id t).div_const a).add_const (1 / a ^ 2)).neg
    convert h0 using 1
    ext s
    simp only [Pi.neg_apply, id_eq]
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-a)).exp
  convert h1.mul h2 using 1
  field_simp [ha.ne']
  ring

private theorem tendsto_mul_exp_antideriv_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => -(s / a + 1 / a ^ 2) * Real.exp (-a * s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (a * s) * Real.exp (-(a * s))) atTop (𝓝 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp := hpow.comp (tendsto_id.const_mul_atTop ha)
    simpa only [Function.comp_def, pow_one, id_eq] using hcomp
  have h2 : Tendsto (fun s : ℝ => Real.exp (-(a * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
  have heq : (fun s : ℝ => -(s / a + 1 / a ^ 2) * Real.exp (-a * s)) =
      fun s : ℝ => -(1 / a ^ 2) * ((a * s) * Real.exp (-(a * s))) -
        (1 / a ^ 2) * Real.exp (-(a * s)) := by
    ext s
    rw [neg_mul]
    field_simp [ha.ne']
    ring
  rw [heq]
  simpa only [mul_zero, sub_zero] using
    (h1.const_mul (-(1 / a ^ 2))).sub (h2.const_mul (1 / a ^ 2))

/-- Integrability of `t ↦ t * exp(-a t)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-a * t)) (Ioi 0) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg
    ((hasDerivAt_mul_exp_antideriv ha 0).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_mul_exp_antideriv ha t)
    (fun t ht => mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)
    (tendsto_mul_exp_antideriv_atTop ha)

/-- First-moment 1D Laplace integral `∫₀^∞ t exp(-a t) dt = 1 / a²` for `a > 0`. -/
theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, t * Real.exp (-a * t) = 1 / a ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_mul_exp_antideriv ha t)
    (integrableOn_Ioi_mul_exp_neg_mul ha)
    (tendsto_mul_exp_antideriv_atTop ha)]
  simp

private def posOctPi : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Ioi (0 : ℝ)

private theorem preimage_toLp_octant3D :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹' octant3D = posOctPi := by
  ext c
  simp [octant3D, posOctPi]

private theorem restrict_posOctPi_eq_pi :
    (volume : Measure (Fin 3 → ℝ)).restrict posOctPi =
      Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioi 0) :=
  Measure.restrict_pi_pi (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioi 0)

/-- 3D octant Fubini factorization for separable complex functions. -/
theorem integral_octant3D_prod (f : Fin 3 → ℝ → ℂ) :
    ∫ x in octant3D, ∏ j : Fin 3, f j (x j) =
      ∏ j : Fin 3, ∫ t : ℝ in Ioi 0, f j t := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_octant3D
  rw [preimage_toLp_octant3D] at hmp
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp' : MeasurePreserving e
      ((volume : Measure (Fin 3 → ℝ)).restrict posOctPi) (volume.restrict octant3D) := hmp
  have h1 := (hmp'.integral_comp' (fun x : R3 => ∏ j : Fin 3, f j (x j))).symm
  rw [h1, restrict_posOctPi_eq_pi]
  exact integral_fintype_prod_eq_prod f

/-- 3D octant Fubini factorization for separable real functions. -/
theorem integral_octant3D_prod_real (f : Fin 3 → ℝ → ℝ) :
    ∫ x in octant3D, ∏ j : Fin 3, f j (x j) =
      ∏ j : Fin 3, ∫ t : ℝ in Ioi 0, f j t := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_octant3D
  rw [preimage_toLp_octant3D] at hmp
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp' : MeasurePreserving e
      ((volume : Measure (Fin 3 → ℝ)).restrict posOctPi) (volume.restrict octant3D) := hmp
  have h1 := (hmp'.integral_comp' (fun x : R3 => ∏ j : Fin 3, f j (x j))).symm
  rw [h1, restrict_posOctPi_eq_pi]
  exact integral_fintype_prod_eq_prod f

private theorem integrableOn_octant3D_prod_real {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ j : Fin 3, IntegrableOn (f j) (Ioi 0) volume) :
    IntegrableOn (fun x : R3 => ∏ j : Fin 3, f j (x j)) octant3D volume := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_octant3D
  rw [preimage_toLp_octant3D] at hmp
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp ?_
  change Integrable (fun c : Fin 3 → ℝ => ∏ j : Fin 3, f j (c j))
    ((volume : Measure (Fin 3 → ℝ)).restrict posOctPi)
  rw [restrict_posOctPi_eq_pi]
  exact Integrable.fintype_prod hf

private theorem integrableOn_octant3D_norm_cornerCgoWave (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun x : R3 => ‖cornerCgoWave k τ x‖) octant3D volume := by
  set β : ℝ := τ / Real.sqrt 3
  have hβ : 0 < β := by positivity
  have hfun : (fun x : R3 => ‖cornerCgoWave k τ x‖) =
      fun x : R3 => ∏ j : Fin 3, Real.exp (-β * x j) := by
    ext x
    rw [norm_cornerCgoWave, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact integrableOn_octant3D_prod_real fun _ => integrableOn_exp_mul_Ioi (by linarith) 0

private theorem integrableOn_octant3D_cornerCgoWave (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (cornerCgoWave k τ) octant3D volume :=
  (integrable_norm_iff (contDiff_cornerCgoWave k τ).continuous.aestronglyMeasurable).mp
    (integrableOn_octant3D_norm_cornerCgoWave k hτ)

/-- **Exact 3D octant CGO Laplace integral:**
`∫_{octant3D} cornerCgoWave k τ x dx = √3 / (τ * ((5/6) τ² + k²/2))` for every `τ > 0`. -/
theorem integral_octant3D_cornerCgoWave (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in octant3D, cornerCgoWave k τ x =
      ((Real.sqrt 3 / (τ * ((5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2)) : ℝ) : ℂ) := by
  set β : ℝ := τ / Real.sqrt 3
  set α : ℝ := Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2
  have hβ : 0 < β := by positivity
  let a : Fin 3 → ℂ :=
    ![-(β : ℂ) + Complex.I * (α : ℂ), -(β : ℂ) - Complex.I * (α : ℂ), -(β : ℂ)]
  have hfun : ∀ x : R3, cornerCgoWave k τ x = ∏ j : Fin 3, Complex.exp (a j * (x j : ℂ)) := by
    intro x
    rw [cornerCgoWave_eq_prod k τ x]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    fin_cases j <;> simp [a, β, α]
  have hint_eq : ∫ x in octant3D, cornerCgoWave k τ x =
      ∫ x in octant3D, ∏ j : Fin 3, Complex.exp (a j * (x j : ℂ)) :=
    setIntegral_congr_fun measurableSet_octant3D fun x _ => hfun x
  rw [hint_eq, integral_octant3D_prod (fun j t => Complex.exp (a j * (t : ℂ))),
    Fin.prod_univ_three]
  have h0 : ∫ t : ℝ in Ioi 0, Complex.exp (a 0 * (t : ℂ)) =
      1 / ((β : ℂ) - Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) - Complex.I * (α : ℂ)) (by simpa using hβ)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h1 : ∫ t : ℝ in Ioi 0, Complex.exp (a 1 * (t : ℂ)) =
      1 / ((β : ℂ) + Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) + Complex.I * (α : ℂ)) (by simpa using hβ)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h2 : ∫ t : ℝ in Ioi 0, Complex.exp (a 2 * (t : ℂ)) = 1 / (β : ℂ) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ)) (by simpa using hβ)
    simpa [a] using this
  rw [h0, h1, h2]
  have hβsq : β ^ 2 = τ ^ 2 / 3 := by
    dsimp only [β]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hαsq : α ^ 2 = (τ ^ 2 + k ^ 2) / 2 := by
    dsimp only [α]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : β ^ 2 + α ^ 2 = (5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2 := by
    rw [hβsq, hαsq]; ring
  have hsum_pos : 0 < β ^ 2 + α ^ 2 := by positivity
  have hden0 : ((β : ℂ) - Complex.I * (α : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hden1 : ((β : ℂ) + Complex.I * (α : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hden2 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hprod : ((β : ℂ) - Complex.I * (α : ℂ)) * ((β : ℂ) + Complex.I * (α : ℂ)) =
      ((β ^ 2 + α ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc 1 / ((β : ℂ) - Complex.I * (α : ℂ)) * (1 / ((β : ℂ) + Complex.I * (α : ℂ))) *
        (1 / (β : ℂ))
      = 1 / ((((β : ℂ) - Complex.I * (α : ℂ)) * ((β : ℂ) + Complex.I * (α : ℂ))) * (β : ℂ)) := by
          field_simp [hden0, hden1, hden2]
    _ = 1 / (((β ^ 2 + α ^ 2) * β : ℝ) : ℂ) := by
          rw [hprod]; push_cast; ring
    _ = ((Real.sqrt 3 / (τ * ((5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [hsum]
          dsimp only [β]
          push_cast
          have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
          have hqc : (((5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by rw [← hsum]; exact hsum_pos.ne')
          field_simp [hs3, hτc, hqc]

/-- Lower bound `1 / τ³ ≤ ‖∫_{octant3D} cornerCgoWave k τ x dx‖` whenever `|k| ≤ τ` and `0 < τ`. -/
theorem norm_integral_octant3D_cornerCgoWave_ge {k τ : ℝ} (hτ : 0 < τ) (hkτ : |k| ≤ τ) :
    1 / τ ^ 3 ≤ ‖∫ x in octant3D, cornerCgoWave k τ x‖ := by
  rw [integral_octant3D_cornerCgoWave k hτ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hksq : k ^ 2 ≤ τ ^ 2 := by
    have h := abs_le.mp hkτ
    nlinarith
  have hden_le : τ * ((5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2) ≤ (4 / 3 : ℝ) * τ ^ 3 := by
    nlinarith [sq_nonneg τ]
  have hs3 : (4 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have h1 : (4 / 3 : ℝ) ^ 2 ≤ 3 := by norm_num
    exact Real.le_sqrt_of_sq_le h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hτ 3]

/-- Linear-moment upper bound `∫_{octant3D} ‖x‖ · ‖cornerCgoWave k τ x‖ dx ≤ 27 / τ⁴`. -/
theorem integral_octant3D_norm_linear_cornerCgoWave (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in octant3D, ‖x‖ * ‖cornerCgoWave k τ x‖ ≤ 27 / τ ^ 4 := by
  set β : ℝ := τ / Real.sqrt 3
  have hβ : 0 < β := by positivity
  let ffac : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-β * t) else Real.exp (-β * t)
  let term : Fin 3 → R3 → ℝ := fun i x => ∏ j : Fin 3, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 3) (x : R3), term i x = x i * ‖cornerCgoWave k τ x‖ := by
    intro i x
    rw [norm_cornerCgoWave]
    fin_cases i <;>
      simp only [term, ffac, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte]
    · calc x 0 * Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)
          = x 0 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 0 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
    · calc Real.exp (-β * x 0) * (x 1 * Real.exp (-β * x 1)) * Real.exp (-β * x 2)
          = x 1 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 1 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
    · calc Real.exp (-β * x 0) * Real.exp (-β * x 1) * (x 2 * Real.exp (-β * x 2))
          = x 2 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 2 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
  have hterm_int : ∀ i : Fin 3, IntegrableOn (term i) octant3D volume := fun i =>
    integrableOn_octant3D_prod_real (f := ffac i) fun j => by
      dsimp only [ffac]
      split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hβ
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R3 => ∑ i : Fin 3, term i x) octant3D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  have hle : ∀ x ∈ octant3D,
      ‖x‖ * ‖cornerCgoWave k τ x‖ ≤ ∑ i : Fin 3, term i x := by
    intro x hx
    have hnorm_le : ‖x‖ ≤ x 0 + x 1 + x 2 := by
      have h0 : 0 ≤ x 0 := (hx 0).le
      have h1 : 0 ≤ x 1 := (hx 1).le
      have h2 : 0 ≤ x 2 := (hx 2).le
      have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1 + x 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg x]
    rw [Fin.sum_univ_three, hterm_eq 0 x, hterm_eq 1 x, hterm_eq 2 x]
    nlinarith [norm_nonneg (cornerCgoWave k τ x)]
  have hterm_val : ∀ i : Fin 3, ∫ x in octant3D, term i x = 1 / β ^ 4 := by
    intro i
    dsimp only [term]
    rw [integral_octant3D_prod_real]
    fin_cases i <;>
      simp only [ffac, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte,
        integral_Ioi_mul_exp_neg_mul hβ, integral_Ioi_exp_neg_mul hβ] <;>
      field_simp [hβ.ne']
  have hlin_int : IntegrableOn (fun x : R3 => ‖x‖ * ‖cornerCgoWave k τ x‖) octant3D volume := by
    refine hsum_int.mono'
      ((continuous_norm.mul (contDiff_cornerCgoWave k τ).continuous.norm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
    exact hle x hx
  calc ∫ x in octant3D, ‖x‖ * ‖cornerCgoWave k τ x‖
      ≤ ∫ x in octant3D, ∑ i : Fin 3, term i x :=
        setIntegral_mono_on hlin_int hsum_int measurableSet_octant3D hle
    _ = ∑ i : Fin 3, ∫ x in octant3D, term i x :=
        integral_finsetSum _ fun i _ => hterm_int i
    _ = 3 / β ^ 4 := by
        simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 27 / τ ^ 4 := by
        dsimp only [β]
        rw [div_pow]
        have hs3 : Real.sqrt 3 ^ 4 = 9 := by
          have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        rw [hs3]
        field_simp [hτ.ne']
        ring

private theorem integrableOn_octant3D_norm_linear_cornerCgoWave (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun x : R3 => ‖x‖ * ‖cornerCgoWave k τ x‖) octant3D volume := by
  set β : ℝ := τ / Real.sqrt 3
  have hβ : 0 < β := by positivity
  let ffac : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-β * t) else Real.exp (-β * t)
  let term : Fin 3 → R3 → ℝ := fun i x => ∏ j : Fin 3, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 3) (x : R3), term i x = x i * ‖cornerCgoWave k τ x‖ := by
    intro i x
    rw [norm_cornerCgoWave]
    fin_cases i <;>
      simp only [term, ffac, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte]
    · calc x 0 * Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)
          = x 0 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 0 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
    · calc Real.exp (-β * x 0) * (x 1 * Real.exp (-β * x 1)) * Real.exp (-β * x 2)
          = x 1 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 1 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
    · calc Real.exp (-β * x 0) * Real.exp (-β * x 1) * (x 2 * Real.exp (-β * x 2))
          = x 2 * (Real.exp (-β * x 0) * Real.exp (-β * x 1) * Real.exp (-β * x 2)) := by ring
        _ = x 2 * Real.exp (-(τ / Real.sqrt 3) * (x 0 + x 1 + x 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [β]; ring
  have hterm_int : ∀ i : Fin 3, IntegrableOn (term i) octant3D volume := fun i =>
    integrableOn_octant3D_prod_real (f := ffac i) fun j => by
      dsimp only [ffac]
      split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hβ
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R3 => ∑ i : Fin 3, term i x) octant3D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  refine hsum_int.mono'
    ((continuous_norm.mul (contDiff_cornerCgoWave k τ).continuous.norm).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_octant3D] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
  have hnorm_le : ‖x‖ ≤ x 0 + x 1 + x 2 := by
    have h0 : 0 ≤ x 0 := (hx 0).le
    have h1 : 0 ≤ x 1 := (hx 1).le
    have h2 : 0 ≤ x 2 := (hx 2).le
    have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1 + x 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  rw [Fin.sum_univ_three, hterm_eq 0 x, hterm_eq 1 x, hterm_eq 2 x]
  nlinarith [norm_nonneg (cornerCgoWave k τ x)]

/-- Exterior corner-cube tail bound `∫_{octant3D \ cornerCube δ} ‖w_{k,τ}‖ ≤ 27 / (δ τ⁴)`. -/
theorem integral_octant3D_diff_cornerCube_norm_le (k : ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∫ x in octant3D \ cornerCube δ, ‖cornerCgoWave k τ x‖ ≤ 27 / (δ * τ ^ 4) := by
  have hmeas_diff : MeasurableSet (octant3D \ cornerCube δ) :=
    measurableSet_octant3D.diff (measurableSet_cornerCube δ)
  have hsub : octant3D \ cornerCube δ ⊆ octant3D := Set.sdiff_subset
  have hlin_int : IntegrableOn (fun x : R3 => (1 / δ) * (‖x‖ * ‖cornerCgoWave k τ x‖))
      (octant3D \ cornerCube δ) volume :=
    ((integrableOn_octant3D_norm_linear_cornerCgoWave k hτ).mono_set hsub).const_mul (1 / δ)
  have hw_int := (integrableOn_octant3D_norm_cornerCgoWave k hτ).mono_set hsub
  have hpt : ∀ x ∈ octant3D \ cornerCube δ,
      ‖cornerCgoWave k τ x‖ ≤ (1 / δ) * (‖x‖ * ‖cornerCgoWave k τ x‖) := by
    intro x hx
    have hnot : ¬ ∀ j : Fin 3, 0 < x j ∧ x j < δ := hx.2
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hxj : δ ≤ x j := hj (hx.1 j)
    have hnorm : δ ≤ ‖x‖ := by
      calc δ ≤ x j := hxj
        _ ≤ |x j| := le_abs_self _
        _ = ‖x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have h1 : 1 ≤ (1 / δ) * ‖x‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]
      linarith
    nlinarith [norm_nonneg (cornerCgoWave k τ x)]
  calc ∫ x in octant3D \ cornerCube δ, ‖cornerCgoWave k τ x‖
      ≤ ∫ x in octant3D \ cornerCube δ, (1 / δ) * (‖x‖ * ‖cornerCgoWave k τ x‖) :=
        setIntegral_mono_on hw_int hlin_int hmeas_diff hpt
    _ = (1 / δ) * ∫ x in octant3D \ cornerCube δ, ‖x‖ * ‖cornerCgoWave k τ x‖ :=
        integral_const_mul _ _
    _ ≤ (1 / δ) * ∫ x in octant3D, ‖x‖ * ‖cornerCgoWave k τ x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set (integrableOn_octant3D_norm_linear_cornerCgoWave k hτ)
          (ae_of_all _ fun x => mul_nonneg (norm_nonneg x) (norm_nonneg _))
          (Eventually.of_forall hsub)
    _ ≤ (1 / δ) * (27 / τ ^ 4) :=
        mul_le_mul_of_nonneg_left (integral_octant3D_norm_linear_cornerCgoWave k hτ) (by positivity)
    _ = 27 / (δ * τ ^ 4) := by ring

end OctantCornerCGOLaplace3D

/-! ## Section 3: Quantitative 3D corner non-scattering via box Green's identity and Rellich -/

section CornerNonScattering3D

/-- Explicit CGO frequency threshold ensuring corner dominance over Lipschitz and tail errors. -/
def cornerTau0 (k δ c₀ L_lip M : ℝ) : ℝ :=
  max (max |k| 1) (54 * (L_lip + (M + c₀) / δ) / c₀)

theorem cornerTau0_ge_one (k δ c₀ L_lip M : ℝ) : 1 ≤ cornerTau0 k δ c₀ L_lip M :=
  le_trans (le_max_right |k| 1) (le_max_left _ _)

theorem abs_k_le_cornerTau0 (k δ c₀ L_lip M : ℝ) : |k| ≤ cornerTau0 k δ c₀ L_lip M :=
  le_trans (le_max_left |k| 1) (le_max_left _ _)

/-- **Quantitative 3D corner CGO integral lower bound:** if `f` is bounded by `M` on `octant3D`
and Lipschitz-close to `q₀` (with `‖q₀‖ ≥ c₀ > 0`) on `cornerCube δ`, then for every
`τ ≥ cornerTau0 k δ c₀ L_lip M`, `‖∫_{octant3D} f · cornerCgoWave k τ‖ ≥ ‖q₀‖ / (2 τ³)`. -/
theorem norm_integral_corner_cgo_lower_bound {k δ c₀ L_lip M τ : ℝ} {q₀ : ℂ} {f : R3 → ℂ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f volume)
    (hlip : ∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖)
    (hbdd : ∀ x ∈ octant3D, ‖f x‖ ≤ M)
    (hτ : cornerTau0 k δ c₀ L_lip M ≤ τ) :
    ‖q₀‖ / (2 * τ ^ 3) ≤ ‖∫ x in octant3D, f x * cornerCgoWave k τ x‖ := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_trans (cornerTau0_ge_one ..) hτ)
  have hkτ : |k| ≤ τ := le_trans (abs_k_le_cornerTau0 ..) hτ
  have hτ_dom : 54 * (L_lip + (M + c₀) / δ) / c₀ ≤ τ := le_trans (le_max_right _ _) hτ
  set w := cornerCgoWave k τ
  have hw_int : IntegrableOn w octant3D volume := integrableOn_octant3D_cornerCgoWave k hτ_pos
  have hnw_int : IntegrableOn (fun x => ‖w x‖) octant3D volume :=
    integrableOn_octant3D_norm_cornerCgoWave k hτ_pos
  have hq0w_int : IntegrableOn (fun x => q₀ * w x) octant3D volume := hw_int.const_mul q₀
  have hfw_int : IntegrableOn (fun x => f x * w x) octant3D volume := by
    refine (hnw_int.const_mul M).mono'
      (hmeas.restrict.mul (contDiff_cornerCgoWave k τ).continuous.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbdd x hx) (norm_nonneg _)
  have hdiff_int : IntegrableOn (fun x => (f x - q₀) * w x) octant3D volume := by
    have heq : (fun x => (f x - q₀) * w x) = fun x => f x * w x - q₀ * w x := by
      ext x; ring
    rw [heq]
    exact hfw_int.sub hq0w_int
  have hsplit : ∫ x in octant3D, f x * w x =
      (q₀ * ∫ x in octant3D, w x) + ∫ x in octant3D, (f x - q₀) * w x := by
    calc ∫ x in octant3D, f x * w x
        = ∫ x in octant3D, (q₀ * w x + (f x - q₀) * w x) :=
          setIntegral_congr_fun measurableSet_octant3D fun x _ => by ring
      _ = (∫ x in octant3D, q₀ * w x) + ∫ x in octant3D, (f x - q₀) * w x :=
          integral_add hq0w_int hdiff_int
      _ = (q₀ * ∫ x in octant3D, w x) + ∫ x in octant3D, (f x - q₀) * w x := by
          rw [integral_const_mul]
  have hdiff_norm_int : IntegrableOn (fun x => ‖(f x - q₀) * w x‖) octant3D volume :=
    hdiff_int.norm
  have herr_split :
      ∫ x in octant3D, ‖(f x - q₀) * w x‖ =
        (∫ x in cornerCube δ, ‖(f x - q₀) * w x‖) +
          ∫ x in octant3D \ cornerCube δ, ‖(f x - q₀) * w x‖ := by
    have hunion : cornerCube δ ∪ (octant3D \ cornerCube δ) = octant3D :=
      Set.union_sdiff_cancel (cornerCube_subset_octant3D δ)
    have hu := setIntegral_union (μ := volume) (f := fun x => ‖(f x - q₀) * w x‖)
      disjoint_sdiff_self_right
      (measurableSet_octant3D.diff (measurableSet_cornerCube δ))
      (hdiff_norm_int.mono_set (cornerCube_subset_octant3D δ))
      (hdiff_norm_int.mono_set Set.sdiff_subset)
    rwa [hunion] at hu
  have hlin_int := integrableOn_octant3D_norm_linear_cornerCgoWave k hτ_pos
  have hcube_err : ∫ x in cornerCube δ, ‖(f x - q₀) * w x‖ ≤ 27 * L_lip / τ ^ 4 := by
    calc ∫ x in cornerCube δ, ‖(f x - q₀) * w x‖
        ≤ ∫ x in cornerCube δ, L_lip * (‖x‖ * ‖w x‖) := by
          refine setIntegral_mono_on
            (hdiff_norm_int.mono_set (cornerCube_subset_octant3D δ))
            ((hlin_int.mono_set (cornerCube_subset_octant3D δ)).const_mul L_lip)
            (measurableSet_cornerCube δ) fun x hx => ?_
          rw [norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hlip x hx) (norm_nonneg _)
      _ = L_lip * ∫ x in cornerCube δ, ‖x‖ * ‖w x‖ := integral_const_mul _ _
      _ ≤ L_lip * ∫ x in octant3D, ‖x‖ * ‖w x‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hlin_int
              (ae_of_all _ fun x => mul_nonneg (norm_nonneg x) (norm_nonneg _))
              (Eventually.of_forall (cornerCube_subset_octant3D δ))) hL
      _ ≤ L_lip * (27 / τ ^ 4) :=
          mul_le_mul_of_nonneg_left (integral_octant3D_norm_linear_cornerCgoWave k hτ_pos) hL
      _ = 27 * L_lip / τ ^ 4 := by ring
  have htail_err :
      ∫ x in octant3D \ cornerCube δ, ‖(f x - q₀) * w x‖ ≤ 27 * (M + ‖q₀‖) / (δ * τ ^ 4) := by
    calc ∫ x in octant3D \ cornerCube δ, ‖(f x - q₀) * w x‖
        ≤ ∫ x in octant3D \ cornerCube δ, (M + ‖q₀‖) * ‖w x‖ := by
          refine setIntegral_mono_on
            (hdiff_norm_int.mono_set Set.sdiff_subset)
            ((hnw_int.mono_set Set.sdiff_subset).const_mul (M + ‖q₀‖))
            (measurableSet_octant3D.diff (measurableSet_cornerCube δ)) fun x hx => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [norm_sub_le (f x) q₀, hbdd x hx.1]
      _ = (M + ‖q₀‖) * ∫ x in octant3D \ cornerCube δ, ‖w x‖ := integral_const_mul _ _
      _ ≤ (M + ‖q₀‖) * (27 / (δ * τ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (integral_octant3D_diff_cornerCube_norm_le k hτ_pos hδ) (by positivity)
      _ = 27 * (M + ‖q₀‖) / (δ * τ ^ 4) := by ring
  have hratio : (L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖ ≤ (L_lip + (M + c₀) / δ) / c₀ := by
    have hq_pos : 0 < ‖q₀‖ := lt_of_lt_of_le hc₀ hq₀
    rw [div_le_div_iff₀ hq_pos hc₀]
    have h1 : L_lip * c₀ ≤ L_lip * ‖q₀‖ := mul_le_mul_of_nonneg_left hq₀ hL
    have h2 : M / δ * c₀ ≤ M / δ * ‖q₀‖ := mul_le_mul_of_nonneg_left hq₀ (by positivity)
    have h3 : (M + ‖q₀‖) / δ * c₀ = M / δ * c₀ + c₀ * ‖q₀‖ / δ := by ring
    have h4 : (M + c₀) / δ * ‖q₀‖ = M / δ * ‖q₀‖ + c₀ * ‖q₀‖ / δ := by ring
    linarith
  have herr_le : ‖∫ x in octant3D, (f x - q₀) * w x‖ ≤ ‖q₀‖ / (2 * τ ^ 3) := by
    have h1 : ‖∫ x in octant3D, (f x - q₀) * w x‖ ≤ ∫ x in octant3D, ‖(f x - q₀) * w x‖ :=
      norm_integral_le_integral_norm _
    have h2 : 27 * (L_lip + (M + ‖q₀‖) / δ) / τ ^ 4 ≤ ‖q₀‖ / (2 * τ ^ 3) := by
      have hq_pos : 0 < ‖q₀‖ := lt_of_lt_of_le hc₀ hq₀
      have hdom' : 54 * (L_lip + (M + ‖q₀‖) / δ) ≤ τ * ‖q₀‖ := by
        have hstep : 54 * (L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖ ≤ τ := by
          calc 54 * (L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖
              = 54 * ((L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖) := by ring
            _ ≤ 54 * ((L_lip + (M + c₀) / δ) / c₀) := mul_le_mul_of_nonneg_left hratio (by norm_num)
            _ = 54 * (L_lip + (M + c₀) / δ) / c₀ := by ring
            _ ≤ τ := hτ_dom
        exact (div_le_iff₀ hq_pos).mp hstep
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hτ_pos 3]
    calc ‖∫ x in octant3D, (f x - q₀) * w x‖
        ≤ 27 * L_lip / τ ^ 4 + 27 * (M + ‖q₀‖) / (δ * τ ^ 4) := by
          linarith [h1, herr_split, hcube_err, htail_err]
      _ = 27 * (L_lip + (M + ‖q₀‖) / δ) / τ ^ 4 := by
          field_simp [hδ.ne', hτ_pos.ne']
      _ ≤ ‖q₀‖ / (2 * τ ^ 3) := h2
  have hmain_ge : ‖q₀‖ / τ ^ 3 ≤ ‖q₀ * ∫ x in octant3D, w x‖ := by
    rw [norm_mul]
    calc ‖q₀‖ / τ ^ 3 = ‖q₀‖ * (1 / τ ^ 3) := by ring
      _ ≤ ‖q₀‖ * ‖∫ x in octant3D, w x‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_octant3D_cornerCgoWave_ge hτ_pos hkτ)
            (norm_nonneg q₀)
  have hrev := norm_sub_norm_le (q₀ * ∫ x in octant3D, w x)
    (-(∫ x in octant3D, (f x - q₀) * w x))
  rw [sub_neg_eq_add, norm_neg] at hrev
  have hhalf : ‖q₀‖ / τ ^ 3 - ‖q₀‖ / (2 * τ ^ 3) = ‖q₀‖ / (2 * τ ^ 3) := by ring
  rw [hsplit]
  linarith

/-- **Quantitative 3D corner box-boundary flux lower bound:** via
`box_helmholtz_greens_identity_ND`, any `C²` solution `u_s` of `(Δ + k²) u_s = -f` on
`boxSetND e3 L` whose source `f` vanishes outside `octant3D ∩ boxSetND e3 L` carries a nonzero
`Ω(τ⁻³)` boundary Wronskian flux against `cornerCgoWave k τ`. -/
theorem corner_boxBoundaryFlux_lower_bound_3D {k L δ c₀ L_lip M τ : ℝ} {q₀ : ℂ}
    {f u_s : R3 → ℂ} (hL : 0 < L)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hu_s : ContDiff ℝ 2 u_s) (hmeas : AEStronglyMeasurable f volume)
    (hpde : ∀ x ∈ boxSetND e3 L, Δ u_s x + (k : ℂ) ^ 2 * u_s x = -f x)
    (hsupp_oct : ∀ x ∈ boxSetND e3 L, x ∉ octant3D → f x = 0)
    (hsupp_box : ∀ x ∈ octant3D, x ∉ boxSetND e3 L → f x = 0)
    (hlip : ∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖)
    (hbdd : ∀ x ∈ octant3D, ‖f x‖ ≤ M)
    (hτ : cornerTau0 k δ c₀ L_lip M ≤ τ) :
    ‖q₀‖ / (2 * τ ^ 3) ≤ ‖boxBoundaryFluxND e3 L u_s (cornerCgoWave k τ)‖ := by
  have hid := box_helmholtz_greens_identity_ND e3 hL k hu_s (contDiff_cornerCgoWave k τ)
  have hflux_eq : boxBoundaryFluxND e3 L u_s (cornerCgoWave k τ) =
      ∫ x in boxSetND e3 L, f x * cornerCgoWave k τ x := by
    rw [← hid]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    rw [helmholtz_cornerCgoWave k τ x, hpde x hx]
    ring
  have hset_eq : ∫ x in boxSetND e3 L, f x * cornerCgoWave k τ x =
      ∫ x in octant3D, f x * cornerCgoWave k τ x := by
    have h1 : ∫ x in boxSetND e3 L, f x * cornerCgoWave k τ x =
        ∫ x in boxSetND e3 L ∩ octant3D, f x * cornerCgoWave k τ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_boxSetND e3 L).nullMeasurableSet
        Set.inter_subset_left (ae_of_all _ fun x hx => ?_)
      have hno : x ∉ octant3D := fun ho => hx.2 ⟨hx.1, ho⟩
      rw [hsupp_oct x hx.1 hno, zero_mul]
    have h2 : ∫ x in octant3D, f x * cornerCgoWave k τ x =
        ∫ x in boxSetND e3 L ∩ octant3D, f x * cornerCgoWave k τ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_octant3D.nullMeasurableSet
        Set.inter_subset_right (ae_of_all _ fun x hx => ?_)
      have hnb : x ∉ boxSetND e3 L := fun hb => hx.2 ⟨hb, hx.1⟩
      rw [hsupp_box x hx.1 hnb, zero_mul]
    rw [h1, ← h2]
  rw [hflux_eq, hset_eq]
  exact norm_integral_corner_cgo_lower_bound hδ hc₀ hq₀ hL_lip hM hmeas hlip hbdd hτ

/-- **Quantitative 3D corner non-scattering theorem:** if a scatterer `X` is contained in
`octant3D ∩ closedBall 0 R`, `u_s` is a `C²` extension of the scattered volume potential
`helmholtzVolumeRaw k η u` solving `(Δ + k²) u_s = -s` on `boxSetND e3 (2 * R + 4)` where
`s = 1_X · k² η u`, and `s` approaches a nonzero value `q₀` (with `‖q₀‖ ≥ c₀ > 0`) in a
Lipschitz manner on `cornerCube δ` while remaining bounded by `M` on `octant3D`, then the
far-field amplitude `farFieldAmplitude3D k η u` cannot vanish identically on `S²`. -/
theorem corner_farField_ne_zero_3D {k R δ c₀ L_lip M : ℝ} {q₀ : ℂ}
    {X : Set R3} {hX : MeasurableSet X} (hk : 0 < k) (hR : 0 ≤ R)
    (hXsub : X ⊆ octant3D ∩ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (u_s : R3 → ℂ)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hu_s : ContDiff ℝ 2 u_s)
    (hext : ∀ x : R3, R < ‖x‖ → u_s x = helmholtzVolumeRaw k η u x)
    (hpde : ∀ x ∈ boxSetND e3 (2 * R + 4),
      Δ u_s x + (k : ℂ) ^ 2 * u_s x =
        -X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x)
    (hlip : ∀ x ∈ cornerCube δ,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x - q₀‖ ≤
        L_lip * ‖x‖)
    (hbdd : ∀ x ∈ octant3D,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x‖ ≤ M) :
    ∃ ω : R3, ‖ω‖ = 1 ∧ farFieldAmplitude3D k η u ω ≠ 0 := by
  by_contra hcontra
  push Not at hcontra
  set L : ℝ := 2 * R + 4
  have hL : 0 < L := by positivity
  set s : R3 → ℂ := X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y)
  set τ : ℝ := cornerTau0 k δ c₀ L_lip M
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  have hXball : X ⊆ Metric.closedBall (0 : R3) R := fun x hx => (hXsub hx).2
  have hzero_ext : ∀ x : R3, R < ‖x‖ → u_s x = 0 := fun x hx => by
    rw [hext x hx]
    exact helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR hXball η u hcontra hx
  have hvanish_face : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = R + 2 →
      u_s (boxPoint e3 j t y) = 0 ∧ dirDeriv e3 j u_s (boxPoint e3 j t y) = 0 := by
    intro j t y ht
    set p : R3 := boxPoint e3 j t y
    have hp_norm : R + 2 ≤ ‖p‖ := by
      have h1 : |⟪e3 j, p⟫| ≤ ‖e3 j‖ * ‖p‖ := abs_real_inner_le_norm (e3 j) p
      rw [boxPoint_inner_same, ht, e3.orthonormal.1 j, one_mul] at h1
      exact h1
    have hball_zero : ∀ z ∈ Metric.ball p 1, u_s z = 0 := by
      intro z hz
      refine hzero_ext z ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri : ‖p‖ - ‖z‖ ≤ ‖p - z‖ := norm_sub_norm_le p z
      rw [norm_sub_rev] at hz
      linarith
    have hup : u_s p = 0 := hball_zero p (Metric.mem_ball_self (by norm_num))
    have hev : u_s =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds p (by norm_num)) hball_zero
    have hfderiv : fderiv ℝ u_s p = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨hup, by unfold dirDeriv; rw [hfderiv]; rfl⟩
  have hflux_zero : boxBoundaryFluxND e3 L u_s (cornerCgoWave k τ) = 0 := by
    unfold boxBoundaryFluxND
    refine Finset.sum_eq_zero fun j _ => ?_
    have hface : ∀ y : Fin 2 → ℝ, boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j y = 0 := by
      intro y
      have hpos_t : |L / 2| = R + 2 := by
        rw [show L / 2 = R + 2 by dsimp only [L]; ring, abs_of_pos (by positivity)]
      have hneg_t : |-L / 2| = R + 2 := by
        rw [show -L / 2 = -(R + 2) by dsimp only [L]; ring, abs_neg, abs_of_pos (by positivity)]
      obtain ⟨hup, hdp⟩ := hvanish_face j (L / 2) y hpos_t
      obtain ⟨hun, hdn⟩ := hvanish_face j (-L / 2) y hneg_t
      unfold boxFaceWronskian
      rw [hup, hdp, hun, hdn]
      ring
    simp_rw [hface]
    exact integral_zero _ _
  have hmeas_s : AEStronglyMeasurable s volume := by
    change AEStronglyMeasurable
      (X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y)) volume
    rw [aestronglyMeasurable_indicator_iff hX]
    exact (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (η : L2R 3)).restrict).mul
      (Lp.aestronglyMeasurable u)
  have hsupp_oct : ∀ x ∈ boxSetND e3 L, x ∉ octant3D → s x = 0 := fun x _ hx =>
    Set.indicator_of_notMem (fun hxX => hx (hXsub hxX).1) _
  have hsupp_box : ∀ x ∈ octant3D, x ∉ boxSetND e3 L → s x = 0 := fun x _ hx =>
    Set.indicator_of_notMem (fun hxX => hx (by
      have hcb := (hXsub hxX).2
      rw [Metric.mem_closedBall, dist_zero_right] at hcb
      intro j
      have hj : |x j| ≤ R := by
        calc |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x‖ := PiLp.norm_apply_le x j
          _ ≤ R := hcb
      have hinner : ⟪e3 j, x⟫ = x j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e3, EuclideanSpace.basisFun_apply]
      rw [hinner]
      have hl : -L / 2 = -(R + 2) := by dsimp only [L]; ring
      have hu : L / 2 = R + 2 := by dsimp only [L]; ring
      rw [hl, hu]
      constructor <;> linarith [(abs_le.mp hj).1, (abs_le.mp hj).2])) _
  have hlb := corner_boxBoundaryFlux_lower_bound_3D hL hδ hc₀ hq₀ hL_lip hM hu_s hmeas_s hpde
    hsupp_oct hsupp_box hlip hbdd (le_refl τ)
  rw [hflux_zero, norm_zero] at hlb
  have hpos_lb : 0 < ‖q₀‖ / (2 * τ ^ 3) := div_pos (lt_of_lt_of_le hc₀ hq₀) (by positivity)
  linarith

end CornerNonScattering3D

/-! ## Section 4: Unified Novel 4A capstone -/

section Capstone

/-- **Unified Novel 4A capstone (`IsakovFlatFaceReflection3D`):** simultaneously packages
(1) exact Laplacian reflection invariance and odd/even Schwarz–Helmholtz reflection across any flat
face, (2) Isakov's flat-face `C²` vanishing obstruction, (3) the exact 3D octant CGO Laplace
integral and quantitative `Ω(τ⁻³)` corner boundary-flux lower bound, and (4) quantitative 3D
corner non-scattering (`farFieldAmplitude3D k η u ≠ 0` on `S²`). -/
theorem isakov_flat_face_reflection_and_corner_scattering_3D_capstone :
    (∀ {ν : R3}, ‖ν‖ = 1 → ∀ (x₀ : R3) (k : ℝ) {u : R3 → ℂ}, ContDiff ℝ 2 u →
      (∀ y ∈ posHalf ν x₀, Δ u y + (k : ℂ) ^ 2 * u y = 0) →
      ∀ {x : R3}, x ∈ negHalf ν x₀ →
        Δ (fun y => u (reflectPlane ν x₀ y)) x = Δ u (reflectPlane ν x₀ x) ∧
        Δ (oddReflect ν x₀ u) x + (k : ℂ) ^ 2 * oddReflect ν x₀ u x = 0 ∧
        Δ (evenReflect ν x₀ u) x + (k : ℂ) ^ 2 * evenReflect ν x₀ u x = 0) ∧
    (∀ {ν : R3}, ‖ν‖ = 1 → ∀ (x₀ : R3) (k : ℝ) {u f : R3 → ℂ} {f₀ : ℂ}, ContDiff ℝ 2 u →
      (∀ x ∈ negHalf ν x₀, Δ u x + (k : ℂ) ^ 2 * u x = 0) →
      (∀ x ∈ posHalf ν x₀, Δ u x + (k : ℂ) ^ 2 * u x = -f x) →
      Tendsto f (𝓝[posHalf ν x₀] x₀) (𝓝 f₀) → f₀ ≠ 0 → False) ∧
    (∀ (k : ℝ) {τ : ℝ}, 0 < τ →
      ∫ x in octant3D, cornerCgoWave k τ x =
        ((Real.sqrt 3 / (τ * ((5 / 6 : ℝ) * τ ^ 2 + k ^ 2 / 2)) : ℝ) : ℂ)) ∧
    (∀ {k R δ c₀ L_lip M : ℝ} {q₀ : ℂ} {X : Set R3} {hX : MeasurableSet X},
      0 < k → 0 ≤ R → X ⊆ octant3D ∩ Metric.closedBall (0 : R3) R →
      ∀ (η : SupportedL2 X hX) (u : LInfR3 X) (u_s : R3 → ℂ),
      0 < δ → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M → ContDiff ℝ 2 u_s →
      (∀ x : R3, R < ‖x‖ → u_s x = helmholtzVolumeRaw k η u x) →
      (∀ x ∈ boxSetND e3 (2 * R + 4),
        Δ u_s x + (k : ℂ) ^ 2 * u_s x =
          -X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x) →
      (∀ x ∈ cornerCube δ,
        ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x - q₀‖ ≤
          L_lip * ‖x‖) →
      (∀ x ∈ octant3D,
        ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x‖ ≤ M) →
      ∃ ω : R3, ‖ω‖ = 1 ∧ farFieldAmplitude3D k η u ω ≠ 0) :=
  ⟨fun hν x₀ k _ hu hpde _ hx =>
     ⟨laplacian_comp_reflectPlane hν x₀ hu _,
      helmholtz_oddReflection_negHalf hν x₀ k hu hpde hx,
      helmholtz_evenReflection_negHalf hν x₀ k hu hpde hx⟩,
   fun hν x₀ k _ _ _ hu hneg hpos hf hf₀ =>
     isakov_flat_face_no_C2_vanishing hν x₀ k hu hneg hpos hf hf₀,
   fun k _ hτ => integral_octant3D_cornerCgoWave k hτ,
   fun hk hR hXsub η u u_s hδ hc₀ hq₀ hL_lip hM hu_s hext hpde hlip hbdd =>
     corner_farField_ne_zero_3D hk hR hXsub η u u_s hδ hc₀ hq₀ hL_lip hM hu_s hext hpde
       hlip hbdd⟩

end Capstone

end MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
