/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D
public import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Vector 3D Maxwell electromagnetic scattering, polarization combining, and stability (AH14)

Formalizes Tier-1 vector 3D Maxwell electromagnetic scattering on `ℂ³` and connects it to the
closed-form 3D diffraction tomography, Wave-2 Schur-Born, and partial-direction visible-wedge
stability stack:

1. **`VectorAlgebraAndMaxwellPDE3D`:**
   - `C3`, `vec3`, `ofReal3`, `cDot`, `cross3`, `transverseProj` with BAC–CAB, transversality,
     idempotence, Pythagorean split, and Lagrange norm identity.
   - `partDeriv3`, `grad3`, `div3`, `curl3`, `vecLaplacian3`, Clairaut symmetry `partDeriv3_comm`
     (via `second_derivative_symmetric`), `div3_curl3_eq_zero`, `curl3_grad3_eq_zero`, and
     `curl3_curl3_eq_grad3_div3_sub_laplacian`.
   - `maxwell_implies_curl_curl`, `maxwell_implies_div_D_eq_zero`,
     `maxwell_implies_vectorHelmholtz`, and transverse EM plane waves `emPlaneWaveE`,
     `emPlaneWaveH` solving the full time-harmonic Maxwell system.
2. **`DyadicEMFarFieldAndPolarizationCombining3D`:**
   - `emFarFieldE`, `emFarFieldH`, transversality, Silver–Müller relation and `‖H_∞‖ = ‖E_∞‖`,
     and Lorentz reciprocity (`emFarField_lorentz_reciprocity`).
   - `exists_shared_unit_transverse_pol`, `norm_transverseProj_orthonormal_pair`,
     dual-polarization H/V combiner `dualPolCombine` with exact scalar recovery
     (`dualPolCombine_emFarFieldE`), unit-gain noise transfer (`norm_dualPolCombine_sub_le`),
     and single-shared-polarization `1×` noise transfer (`norm_emFarField_shared_pol_scalar_le`).
3. **`VectorMaxwellTomographyStability3D`:**
   - `maxwell_farField_uniqueness_3D`, `maxwell_full_aperture_elem_log_stability_3D`,
     `maxwell_schur_born_sobolev_stability_3D`, `maxwell_orthCaps_inscribed_ball_stability_3D`,
     and `maxwell_microwave_3GHz_wavelength_benchmark`.
4. **`Capstone`:**
   - `vector_maxwell_scattering_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D

open MeasureTheory Filter Topology Metric Set Real FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (contrastExt memLp_two_contrastExt)
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability (measBound)
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.RefractiveIndexTomography
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D
open MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D
open MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3 laplacian_eq_sum_fderiv_apply)
open MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D (ofReal_mem_nonResonantSet_iff)

/-! ## Section 1: Complex 3-vector algebra, vector calculus, and time-harmonic Maxwell PDE -/

section VectorAlgebraAndMaxwellPDE3D

/-- Complex Euclidean 3-space `ℂ³`. -/
abbrev C3 := EuclideanSpace ℂ (Fin 3)

/-- Explicit constructor for a 3-vector in `ℂ³`. -/
def vec3 (a b c : ℂ) : C3 := WithLp.toLp 2 ![a, b, c]

/-- Complexification embedding `ℝ³ ↪ ℂ³`. -/
def ofReal3 (x : R3) : C3 := WithLp.toLp 2 (fun i => (x i : ℂ))

/-- Bilinear complex dot product `u · v = ∑_{i=0}^2 u_i v_i` (no conjugation). -/
def cDot (u v : C3) : ℂ := ∑ i : Fin 3, u i * v i

/-- Complex 3D cross product `u × v`. -/
def cross3 (u v : C3) : C3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

@[simp] theorem vec3_zero (a b c : ℂ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one (a b c : ℂ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two (a b c : ℂ) : vec3 a b c 2 = c := rfl
@[simp] theorem ofReal3_apply (x : R3) (i : Fin 3) : ofReal3 x i = (x i : ℂ) := rfl

theorem cDot_comm (u v : C3) : cDot u v = cDot v u := by
  simp only [cDot, mul_comm]

theorem cDot_add_right (u v w : C3) : cDot u (v + w) = cDot u v + cDot u w := by
  simp only [cDot, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem cDot_sub_right (u v w : C3) : cDot u (v - w) = cDot u v - cDot u w := by
  simp only [cDot, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cDot_smul_right (c : ℂ) (u v : C3) : cDot u (c • v) = c * cDot u v := by
  simp only [cDot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cDot_smul_left (c : ℂ) (u v : C3) : cDot (c • u) v = c * cDot u v := by
  rw [cDot_comm, cDot_smul_right, cDot_comm]

theorem cDot_ofReal3_ofReal3 (x y : R3) :
    cDot (ofReal3 x) (ofReal3 y) = ((⟪x, y⟫ : ℝ) : ℂ) := by
  simp only [cDot, ofReal3_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fin.sum_univ_three]
  push_cast; ring

theorem cDot_ofReal3_self (x : R3) :
    cDot (ofReal3 x) (ofReal3 x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [cDot_ofReal3_ofReal3, real_inner_self_eq_norm_sq]

theorem norm_ofReal3 (x : R3) : ‖ofReal3 x‖ = ‖x‖ := by
  have hsq : ‖ofReal3 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ofReal3_apply, Complex.norm_real]
  nlinarith only [hsq, norm_nonneg (ofReal3 x), norm_nonneg x]

theorem norm_cDot_le (u v : C3) : ‖cDot u v‖ ≤ ‖u‖ * ‖v‖ := by
  have htri : ‖cDot u v‖ ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i : Fin 3, u i * v i‖
        ≤ ∑ i : Fin 3, ‖u i * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
  have hcs : (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : Fin 3, ‖u i‖ ^ 2) * (∑ i : Fin 3, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq] at hcs
  have hnn : 0 ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs' : ∑ i : Fin 3, ‖u i‖ * ‖v i‖ ≤ ‖u‖ * ‖v‖ := by
    nlinarith only [hcs, hnn, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  exact htri.trans hcs'

theorem cross3_antisymm (u v : C3) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_self (u : C3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_right (c : ℂ) (u v : C3) : cross3 u (c • v) = c • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_bac_cab (a b c : C3) :
    cross3 a (cross3 b c) = cDot a c • b - cDot a b • c := by
  ext i; fin_cases i <;> simp [cross3, cDot, Fin.sum_univ_three] <;> ring

theorem cDot_cross3_left (u v : C3) : cDot u (cross3 u v) = 0 := by
  simp [cDot, cross3, Fin.sum_univ_three]; ring

theorem cDot_cross3_right (u v : C3) : cDot v (cross3 u v) = 0 := by
  simp [cDot, cross3, Fin.sum_univ_three]; ring

/-- Transverse projection `P_ω v = v - (ω · v) ω` onto the plane orthogonal to `ω`. -/
def transverseProj (ω : R3) : C3 →L[ℂ] C3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v - cDot (ofReal3 ω) v • ofReal3 ω
      map_add' := fun u v => by rw [cDot_add_right, add_smul]; abel
      map_smul' := fun c v => by
        rw [RingHom.id_apply, cDot_smul_right, smul_sub, smul_smul] }

theorem transverseProj_apply (ω : R3) (v : C3) :
    transverseProj ω v = v - cDot (ofReal3 ω) v • ofReal3 ω := rfl

theorem transverseProj_eq_neg_cross_cross {ω : R3} (hω : ‖ω‖ = 1) (v : C3) :
    transverseProj ω v = -cross3 (ofReal3 ω) (cross3 (ofReal3 ω) v) := by
  rw [transverseProj_apply, cross3_bac_cab, cDot_ofReal3_self, hω]
  simp

theorem cDot_ofReal3_transverseProj {ω : R3} (hω : ‖ω‖ = 1) (v : C3) :
    cDot (ofReal3 ω) (transverseProj ω v) = 0 := by
  rw [transverseProj_apply, cDot_sub_right, cDot_smul_right, cDot_ofReal3_self, hω]
  simp

theorem transverseProj_eq_self_of_orth {ω : R3} {p : C3} (hp : cDot (ofReal3 ω) p = 0) :
    transverseProj ω p = p := by
  rw [transverseProj_apply, hp, zero_smul, sub_zero]

theorem transverseProj_idempotent {ω : R3} (hω : ‖ω‖ = 1) (v : C3) :
    transverseProj ω (transverseProj ω v) = transverseProj ω v :=
  transverseProj_eq_self_of_orth (cDot_ofReal3_transverseProj hω v)

theorem norm_transverseProj_sq_add {ω : R3} (hω : ‖ω‖ = 1) (v : C3) :
    ‖transverseProj ω v‖ ^ 2 + ‖cDot (ofReal3 ω) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ω
    rw [hω, one_pow, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith only [h]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [transverseProj_apply, cDot, Fin.sum_univ_three, ofReal3_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith only [hωsq]

theorem norm_transverseProj_le {ω : R3} (hω : ‖ω‖ = 1) (v : C3) :
    ‖transverseProj ω v‖ ≤ ‖v‖ := by
  have h := norm_transverseProj_sq_add hω v
  nlinarith only [h, sq_nonneg ‖cDot (ofReal3 ω) v‖,
    norm_nonneg (transverseProj ω v), norm_nonneg v]

/-- Lagrange identity for a unit real vector `ω` and transverse `p ∈ ℂ³`: `‖ω × p‖ = ‖p‖`. -/
theorem norm_cross3_ofReal3_eq {ω : R3} (hω : ‖ω‖ = 1) {p : C3}
    (hp : cDot (ofReal3 ω) p = 0) : ‖cross3 (ofReal3 ω) p‖ = ‖p‖ := by
  have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ω
    rw [hω, one_pow, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith only [h]
  have hre : (cDot (ofReal3 ω) p).re = 0 := congrArg Complex.re hp
  have him : (cDot (ofReal3 ω) p).im = 0 := congrArg Complex.im hp
  simp only [cDot, Fin.sum_univ_three, ofReal3_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hsq : ‖cross3 (ofReal3 ω) p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [cross3, vec3_zero, vec3_one, vec3_two, ofReal3_apply, Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith only [hωsq, hre, him]
  nlinarith only [hsq, norm_nonneg (cross3 (ofReal3 ω) p), norm_nonneg p]

/-! ### 3D vector calculus and time-harmonic Maxwell equations -/

/-- Partial derivative `∂_j f(x)` along the standard orthonormal basis `e3 j`. -/
def partDeriv3 (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

/-- Gradient `∇ φ = (∂₀ φ, ∂₁ φ, ∂₂ φ) ∈ ℂ³`. -/
def grad3 (φ : R3 → ℂ) (x : R3) : C3 := WithLp.toLp 2 (fun j => partDeriv3 j φ x)

/-- Divergence `∇ · E = ∑_{j=0}^2 ∂_j E_j`. -/
def div3 (E : R3 → C3) (x : R3) : ℂ := ∑ j : Fin 3, partDeriv3 j (fun y => E y j) x

/-- Curl `∇ × E`. -/
def curl3 (E : R3 → C3) (x : R3) : C3 :=
  vec3
    (partDeriv3 1 (fun y => E y 2) x - partDeriv3 2 (fun y => E y 1) x)
    (partDeriv3 2 (fun y => E y 0) x - partDeriv3 0 (fun y => E y 2) x)
    (partDeriv3 0 (fun y => E y 1) x - partDeriv3 1 (fun y => E y 0) x)

/-- Componentwise vector Laplacian `Δ E`. -/
def vecLaplacian3 (E : R3 → C3) (x : R3) : C3 :=
  WithLp.toLp 2 (fun i => Δ (fun y => E y i) x)

/-- Clairaut symmetry of partial derivatives for `C²` functions `ℝ³ → ℂ`. -/
theorem partDeriv3_comm {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : R3) :
    partDeriv3 i (partDeriv3 j f) x = partDeriv3 j (partDeriv3 i f) x := by
  have h1 : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y => (hf.differentiable (by norm_num) y).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsym := second_derivative_symmetric h1 h2 (e3 i) (e3 j)
  have heval : ∀ a b : Fin 3,
      partDeriv3 a (partDeriv3 b f) x = fderiv ℝ (fderiv ℝ f) x (e3 a) (e3 b) := by
    intro a b
    unfold partDeriv3
    rw [fderiv_clm_apply h2.differentiableAt (differentiableAt_const (e3 b))]
    simp
  rw [heval i j, heval j i, hsym]

theorem partDeriv3_sub {f g : R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv3 j (fun y => f y - g y) x = partDeriv3 j f x - partDeriv3 j g x := by
  unfold partDeriv3
  rw [fderiv_fun_sub hf hg]
  simp

theorem partDeriv3_add {f g : R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv3 j (fun y => f y + g y) x = partDeriv3 j f x + partDeriv3 j g x := by
  unfold partDeriv3
  rw [fderiv_fun_add hf hg]
  simp

theorem partDeriv3_const_mul (c : ℂ) {f : R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partDeriv3 j (fun y => c * f y) x = c * partDeriv3 j f x := by
  unfold partDeriv3
  rw [fderiv_const_mul hf]
  simp

theorem partDeriv3_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partDeriv3 j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partDeriv3 j (f i) x := by
  unfold partDeriv3
  rw [fderiv_fun_sum hf]
  simp

private theorem diffAt_partDeriv3 {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (j : Fin 3) (x : R3) :
    DifferentiableAt ℝ (partDeriv3 j f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  exact hd.clm_apply (differentiableAt_const (e3 j))

/-- Vector calculus identity `∇ · (∇ × E) = 0` for `C²` component fields. -/
theorem div3_curl3_eq_zero {E : R3 → C3} (hE : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i))
    (x : R3) : div3 (curl3 E) x = 0 := by
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partDeriv3 j (fun y => E y i)) x :=
    fun i j => diffAt_partDeriv3 (hE i) j x
  simp only [div3, Fin.sum_univ_three, curl3, vec3_zero, vec3_one, vec3_two]
  rw [partDeriv3_sub 0 (hd 2 1) (hd 1 2),
      partDeriv3_sub 1 (hd 0 2) (hd 2 0),
      partDeriv3_sub 2 (hd 1 0) (hd 0 1),
      partDeriv3_comm (hE 2) 0 1 x, partDeriv3_comm (hE 1) 0 2 x, partDeriv3_comm (hE 0) 1 2 x]
  ring

/-- Vector calculus identity `∇ × (∇ φ) = 0` for `C²` scalar fields. -/
theorem curl3_grad3_eq_zero {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    curl3 (grad3 φ) x = 0 := by
  ext i; fin_cases i
  · change partDeriv3 1 (partDeriv3 2 φ) x - partDeriv3 2 (partDeriv3 1 φ) x = 0
    rw [partDeriv3_comm hφ 1 2 x, sub_self]
  · change partDeriv3 2 (partDeriv3 0 φ) x - partDeriv3 0 (partDeriv3 2 φ) x = 0
    rw [partDeriv3_comm hφ 2 0 x, sub_self]
  · change partDeriv3 0 (partDeriv3 1 φ) x - partDeriv3 1 (partDeriv3 0 φ) x = 0
    rw [partDeriv3_comm hφ 0 1 x, sub_self]

/-- Vector calculus identity `∇ × (∇ × E) = ∇ (∇ · E) - Δ E` for `C²` component fields. -/
theorem curl3_curl3_eq_grad3_div3_sub_laplacian {E : R3 → C3}
    (hE : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i)) (x : R3) :
    curl3 (curl3 E) x = grad3 (div3 E) x - vecLaplacian3 E x := by
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partDeriv3 j (fun y => E y i)) x :=
    fun i j => diffAt_partDeriv3 (hE i) j x
  have hlap : ∀ i : Fin 3, Δ (fun y => E y i) x =
      partDeriv3 0 (partDeriv3 0 (fun y => E y i)) x +
      partDeriv3 1 (partDeriv3 1 (fun y => E y i)) x +
      partDeriv3 2 (partDeriv3 2 (fun y => E y i)) x := fun i => by
    rw [laplacian_eq_sum_fderiv_apply (hE i) x, Fin.sum_univ_three]
    rfl
  ext i; fin_cases i
  · change partDeriv3 1 (fun y => partDeriv3 0 (fun z => E z 1) y -
        partDeriv3 1 (fun z => E z 0) y) x -
      partDeriv3 2 (fun y => partDeriv3 2 (fun z => E z 0) y -
        partDeriv3 0 (fun z => E z 2) y) x =
      partDeriv3 0 (fun y => ∑ j : Fin 3, partDeriv3 j (fun z => E z j) y) x -
      Δ (fun y => E y 0) x
    rw [partDeriv3_sub 1 (hd 1 0) (hd 0 1), partDeriv3_sub 2 (hd 0 2) (hd 2 0),
        partDeriv3_sum Finset.univ 0 (fun j _ => hd j j), Fin.sum_univ_three, hlap 0,
        partDeriv3_comm (hE 1) 1 0 x, partDeriv3_comm (hE 2) 2 0 x]
    ring
  · change partDeriv3 2 (fun y => partDeriv3 1 (fun z => E z 2) y -
        partDeriv3 2 (fun z => E z 1) y) x -
      partDeriv3 0 (fun y => partDeriv3 0 (fun z => E z 1) y -
        partDeriv3 1 (fun z => E z 0) y) x =
      partDeriv3 1 (fun y => ∑ j : Fin 3, partDeriv3 j (fun z => E z j) y) x -
      Δ (fun y => E y 1) x
    rw [partDeriv3_sub 2 (hd 2 1) (hd 1 2), partDeriv3_sub 0 (hd 1 0) (hd 0 1),
        partDeriv3_sum Finset.univ 1 (fun j _ => hd j j), Fin.sum_univ_three, hlap 1,
        partDeriv3_comm (hE 2) 2 1 x, partDeriv3_comm (hE 0) 0 1 x]
    ring
  · change partDeriv3 0 (fun y => partDeriv3 2 (fun z => E z 0) y -
        partDeriv3 0 (fun z => E z 2) y) x -
      partDeriv3 1 (fun y => partDeriv3 1 (fun z => E z 2) y -
        partDeriv3 2 (fun z => E z 1) y) x =
      partDeriv3 2 (fun y => ∑ j : Fin 3, partDeriv3 j (fun z => E z j) y) x -
      Δ (fun y => E y 2) x
    rw [partDeriv3_sub 0 (hd 0 2) (hd 2 0), partDeriv3_sub 1 (hd 2 1) (hd 1 2),
        partDeriv3_sum Finset.univ 2 (fun j _ => hd j j), Fin.sum_univ_three, hlap 2,
        partDeriv3_comm (hE 0) 0 2 x, partDeriv3_comm (hE 1) 1 2 x]
    ring

private theorem curl3_const_smul (c : ℂ) {F : R3 → C3} {x : R3}
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x) :
    curl3 (fun y => c • F y) x = c • curl3 F x := by
  ext i; fin_cases i
  · change partDeriv3 1 (fun y => c * F y 2) x - partDeriv3 2 (fun y => c * F y 1) x =
      c * (partDeriv3 1 (fun y => F y 2) x - partDeriv3 2 (fun y => F y 1) x)
    rw [partDeriv3_const_mul c 1 (hF 2), partDeriv3_const_mul c 2 (hF 1)]; ring
  · change partDeriv3 2 (fun y => c * F y 0) x - partDeriv3 0 (fun y => c * F y 2) x =
      c * (partDeriv3 2 (fun y => F y 0) x - partDeriv3 0 (fun y => F y 2) x)
    rw [partDeriv3_const_mul c 2 (hF 0), partDeriv3_const_mul c 0 (hF 2)]; ring
  · change partDeriv3 0 (fun y => c * F y 1) x - partDeriv3 1 (fun y => c * F y 0) x =
      c * (partDeriv3 0 (fun y => F y 1) x - partDeriv3 1 (fun y => F y 0) x)
    rw [partDeriv3_const_mul c 0 (hF 1), partDeriv3_const_mul c 1 (hF 0)]; ring

private theorem div3_const_smul (c : ℂ) {F : R3 → C3} {x : R3}
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x) :
    div3 (fun y => c • F y) x = c * div3 F x := by
  simp only [div3, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => partDeriv3_const_mul c j (hF j)

/-- Time-harmonic Maxwell curl system implies the curl-curl wave equation
`∇ × (∇ × E) - k² (1 + η) E = 0`. -/
theorem maxwell_implies_curl_curl {k : ℝ} {η : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hH : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H y i) x)
    (hfaraday : curl3 E = fun y => (Complex.I * (k : ℂ)) • H y)
    (hampere : curl3 H x = (-(Complex.I * (k : ℂ))) • ((1 + η x) • E x)) :
    curl3 (curl3 E) x - (k : ℂ) ^ 2 • ((1 + η x) • E x) = 0 := by
  rw [hfaraday, curl3_const_smul _ hH, hampere, smul_smul]
  have hc : Complex.I * (k : ℂ) * -(Complex.I * (k : ℂ)) = (k : ℂ) ^ 2 := by
    calc Complex.I * (k : ℂ) * -(Complex.I * (k : ℂ))
        = -(Complex.I ^ 2) * (k : ℂ) ^ 2 := by ring
      _ = (k : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hc, sub_self]

/-- Ampère's law implies Gauss's law `∇ · ((1 + η) E) = 0` for `k ≠ 0`. -/
theorem maxwell_implies_div_D_eq_zero {k : ℝ} (hk : k ≠ 0) {η : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hH : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => H y i))
    (hD : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => ((1 + η y) • E y) i) x)
    (hampere : curl3 H = fun y => (-(Complex.I * (k : ℂ))) • ((1 + η y) • E y)) :
    div3 (fun y => (1 + η y) • E y) x = 0 := by
  have h0 : div3 (curl3 H) x = 0 := div3_curl3_eq_zero hH x
  rw [hampere, div3_const_smul _ hD] at h0
  have hc : -(Complex.I * (k : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, hk]
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- Divergence-free time-harmonic Maxwell system implies the vector Helmholtz equation
`Δ E + k² (1 + η) E = 0`. -/
theorem maxwell_implies_vectorHelmholtz {k : ℝ} {η : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hE : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i))
    (hH : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H y i) x)
    (hfaraday : curl3 E = fun y => (Complex.I * (k : ℂ)) • H y)
    (hampere : curl3 H x = (-(Complex.I * (k : ℂ))) • ((1 + η x) • E x))
    (hdiv : div3 E = fun _ => 0) :
    vecLaplacian3 E x + (k : ℂ) ^ 2 • ((1 + η x) • E x) = 0 := by
  have hcc := maxwell_implies_curl_curl hH hfaraday hampere
  rw [curl3_curl3_eq_grad3_div3_sub_laplacian hE x, hdiv] at hcc
  have hg : grad3 (fun _ : R3 => (0 : ℂ)) x = 0 := by
    ext i; simp [grad3, partDeriv3]
  rw [hg, zero_sub] at hcc
  have heq : -vecLaplacian3 E x = (k : ℂ) ^ 2 • ((1 + η x) • E x) := sub_eq_zero.mp hcc
  calc vecLaplacian3 E x + (k : ℂ) ^ 2 • ((1 + η x) • E x)
      = vecLaplacian3 E x + -vecLaplacian3 E x := by rw [heq]
    _ = 0 := add_neg_cancel _

/-- Incident transverse electromagnetic plane wave electric field `E_inc(x) = e^{i k ⟨x, θ⟩} p`. -/
def emPlaneWaveE (k : ℝ) (θ : R3) (p : C3) (x : R3) : C3 :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) • p

/-- Incident transverse electromagnetic plane wave magnetic field
`H_inc(x) = e^{i k ⟨x, θ⟩} (θ × p)`. -/
def emPlaneWaveH (k : ℝ) (θ : R3) (p : C3) (x : R3) : C3 :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) • cross3 (ofReal3 θ) p

private theorem partDeriv3_planeWave (k : ℝ) (θ : R3) (j : Fin 3) (x : R3) :
    partDeriv3 j (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) x =
      (Complex.I * (k : ℂ) * (θ j : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) := by
  let L : R3 →L[ℝ] ℂ :=
    (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  have hfun : (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) =
      fun y : R3 => Complex.exp (L y) := by
    ext y
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, real_inner_comm θ y, smul_eq_mul]
  have hfd : HasFDerivAt (fun y : R3 => Complex.exp (L y)) (Complex.exp (L x) • L) x := by
    have h1 := ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (L x))).restrictScalars ℝ).comp L = Complex.exp (L x) • L := by
      ext v; simp [mul_comm]
    rwa [heq] at h1
  unfold partDeriv3
  rw [hfun, hfd.fderiv, smul_apply, smul_eq_mul]
  have hLθ : L (e3 j) = Complex.I * (k : ℂ) * (θ j : ℂ) := by
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [show ⟪θ, e3 j⟫ = θ j by simp [e3, EuclideanSpace.inner_single_right]]
  have hLx : L x = Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) := by
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, real_inner_comm θ x, smul_eq_mul]
  rw [hLθ, hLx, mul_comm]

private theorem diffAt_planeWave (k : ℝ) (θ : R3) (x : R3) :
    DifferentiableAt ℝ (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) x := by
  let L : R3 →L[ℝ] ℂ :=
    (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  have hfun : (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) =
      fun y : R3 => Complex.exp (L y) := by
    ext y
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, real_inner_comm θ y, smul_eq_mul]
  rw [hfun]
  exact (((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x
    L.hasFDerivAt).differentiableAt

private theorem partDeriv3_planeWave_mul (k : ℝ) (θ : R3) (c : ℂ) (j : Fin 3) (x : R3) :
    partDeriv3 j (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * c) x =
      (Complex.I * (k : ℂ) * (θ j : ℂ)) * c *
        Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) := by
  have hfun : (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * c) =
      fun y : R3 => c * Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) := by
    ext y; ring
  rw [hfun, partDeriv3_const_mul c j (diffAt_planeWave k θ x), partDeriv3_planeWave]
  ring

theorem div3_emPlaneWaveE {k : ℝ} {θ : R3} {p : C3} (hp : cDot (ofReal3 θ) p = 0) (x : R3) :
    div3 (emPlaneWaveE k θ p) x = 0 := by
  simp only [div3, emPlaneWaveE, PiLp.smul_apply, smul_eq_mul]
  have h : ∑ j : Fin 3,
      partDeriv3 j (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p j) x =
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))) *
        cDot (ofReal3 θ) p := by
    simp only [partDeriv3_planeWave_mul, cDot, ofReal3_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, hp, mul_zero]

theorem div3_emPlaneWaveH (k : ℝ) (θ : R3) (p : C3) (x : R3) :
    div3 (emPlaneWaveH k θ p) x = 0 :=
  div3_emPlaneWaveE (cDot_cross3_left (ofReal3 θ) p) x

theorem curl3_emPlaneWaveE (k : ℝ) (θ : R3) (p : C3) (x : R3) :
    curl3 (emPlaneWaveE k θ p) x = (Complex.I * (k : ℂ)) • emPlaneWaveH k θ p x := by
  ext i; fin_cases i
  · change partDeriv3 1 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 2) x -
      partDeriv3 2 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 1) x =
      (Complex.I * (k : ℂ)) * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) *
        ((θ 1 : ℂ) * p 2 - (θ 2 : ℂ) * p 1))
    rw [partDeriv3_planeWave_mul, partDeriv3_planeWave_mul]; ring
  · change partDeriv3 2 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 0) x -
      partDeriv3 0 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 2) x =
      (Complex.I * (k : ℂ)) * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) *
        ((θ 2 : ℂ) * p 0 - (θ 0 : ℂ) * p 2))
    rw [partDeriv3_planeWave_mul, partDeriv3_planeWave_mul]; ring
  · change partDeriv3 0 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 1) x -
      partDeriv3 1 (fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * p 0) x =
      (Complex.I * (k : ℂ)) * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) *
        ((θ 0 : ℂ) * p 1 - (θ 1 : ℂ) * p 0))
    rw [partDeriv3_planeWave_mul, partDeriv3_planeWave_mul]; ring

theorem curl3_emPlaneWaveH {k : ℝ} {θ : R3} (hθ : ‖θ‖ = 1) {p : C3}
    (hp : cDot (ofReal3 θ) p = 0) (x : R3) :
    curl3 (emPlaneWaveH k θ p) x = (-(Complex.I * (k : ℂ))) • emPlaneWaveE k θ p x := by
  change curl3 (emPlaneWaveE k θ (cross3 (ofReal3 θ) p)) x = _
  rw [curl3_emPlaneWaveE, emPlaneWaveH, smul_smul, cross3_bac_cab, cDot_ofReal3_self, hθ, hp]
  simp [emPlaneWaveE, smul_smul]

theorem vecLaplacian3_emPlaneWaveE {k : ℝ} {θ : R3} (hθ : ‖θ‖ = 1) (p : C3) (x : R3) :
    vecLaplacian3 (emPlaneWaveE k θ p) x + (k : ℂ) ^ 2 • emPlaneWaveE k θ p x = 0 := by
  have hcont : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => emPlaneWaveE k θ p y i) := by
    intro i
    let L : R3 →L[ℝ] ℂ :=
      (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ))
    have hfun : (fun y => emPlaneWaveE k θ p y i) = fun y => Complex.exp (L y) * p i := by
      ext y
      simp only [emPlaneWaveE, PiLp.smul_apply, smul_eq_mul, L, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_comm θ y]
    rw [hfun]
    exact (Complex.contDiff_exp.comp L.contDiff).mul contDiff_const
  have hθsq : ((θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 + (θ 2 : ℂ) ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq θ
    rw [hθ, one_pow, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    have hr : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by linarith only [h]
    exact_mod_cast hr
  ext i
  change Δ (fun y => emPlaneWaveE k θ p y i) x + (k : ℂ) ^ 2 * emPlaneWaveE k θ p x i = 0
  rw [laplacian_eq_sum_fderiv_apply (hcont i) x, Fin.sum_univ_three]
  have hpd : ∀ j : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ (fun z => emPlaneWaveE k θ p z i) y (e3 j)) x (e3 j) =
        (Complex.I * (k : ℂ) * (θ j : ℂ)) ^ 2 * p i *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) := by
    intro j
    have hfun : (fun y => fderiv ℝ (fun z => emPlaneWaveE k θ p z i) y (e3 j)) =
        fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) *
          ((Complex.I * (k : ℂ) * (θ j : ℂ)) * p i) := by
      ext y
      change partDeriv3 j
        (fun z => Complex.exp (Complex.I * (k : ℂ) * (⟪z, θ⟫ : ℂ)) * p i) y = _
      rw [partDeriv3_planeWave_mul]; ring
    rw [hfun]
    change partDeriv3 j _ x = _
    rw [partDeriv3_planeWave_mul]; ring
  rw [hpd 0, hpd 1, hpd 2]
  simp only [emPlaneWaveE, PiLp.smul_apply, smul_eq_mul]
  calc (Complex.I * (k : ℂ) * (θ 0 : ℂ)) ^ 2 * p i *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) +
        (Complex.I * (k : ℂ) * (θ 1 : ℂ)) ^ 2 * p i *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) +
        (Complex.I * (k : ℂ) * (θ 2 : ℂ)) ^ 2 * p i *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) +
        (k : ℂ) ^ 2 * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)) * p i)
      = (Complex.I ^ 2 * ((θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 + (θ 2 : ℂ) ^ 2) + 1) *
          ((k : ℂ) ^ 2 * p i * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))) := by ring
    _ = 0 := by rw [Complex.I_sq, hθsq]; ring

end VectorAlgebraAndMaxwellPDE3D

/-! ## Section 2: Dyadic EM far field, Silver–Müller, reciprocity, and polarization combining -/

section DyadicEMFarFieldAndPolarizationCombining3D

variable {X : Set R3} {R : ℝ}

/-- Tier-1 dielectric electric far-field pattern `E_∞(ω; θ, p) = A_∞(ω; θ) P_ω p`. -/
def emFarFieldE (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ω θ : R3) (p : C3) : C3 :=
  farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
    (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω • transverseProj ω p

/-- Tier-1 dielectric magnetic far-field pattern `H_∞(ω; θ, p) = ω × E_∞(ω; θ, p)`. -/
def emFarFieldH (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ω θ : R3) (p : C3) : C3 :=
  cross3 (ofReal3 ω) (emFarFieldE k hX hR hXsub η ω θ p)

theorem emFarFieldE_transverse (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1)
    (θ : R3) (p : C3) :
    cDot (ofReal3 ω) (emFarFieldE k hX hR hXsub η ω θ p) = 0 := by
  rw [emFarFieldE, cDot_smul_right, cDot_ofReal3_transverseProj hω, mul_zero]

theorem emFarFieldH_transverse (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ω θ : R3) (p : C3) :
    cDot (ofReal3 ω) (emFarFieldH k hX hR hXsub η ω θ p) = 0 :=
  cDot_cross3_left (ofReal3 ω) _

/-- Silver–Müller far-field relations: `ω × H_∞ = -E_∞` and `‖H_∞‖ = ‖E_∞‖`. -/
theorem emFarField_silverMuller (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1)
    (θ : R3) (p : C3) :
    cross3 (ofReal3 ω) (emFarFieldH k hX hR hXsub η ω θ p) =
      -emFarFieldE k hX hR hXsub η ω θ p ∧
    ‖emFarFieldH k hX hR hXsub η ω θ p‖ = ‖emFarFieldE k hX hR hXsub η ω θ p‖ := by
  have ht := emFarFieldE_transverse k hX hR hXsub η hω θ p
  refine ⟨?_, norm_cross3_ofReal3_eq hω ht⟩
  rw [emFarFieldH, cross3_bac_cab, ht, cDot_ofReal3_self, hω]
  simp

/-- Lorentz electromagnetic reciprocity for non-resonant media:
`q · E_∞(ω; θ, p) = p · E_∞(-θ; -ω, q)`. -/
theorem emFarField_lorentz_reciprocity (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ω θ : R3} {p q : C3}
    (hp : cDot (ofReal3 θ) p = 0) (hq : cDot (ofReal3 ω) q = 0) :
    cDot q (emFarFieldE k hX hR hXsub η ω θ p) =
      cDot p (emFarFieldE k hX hR hXsub η (-θ) (-ω) q) := by
  set η₂ := lInfToSupportedL2 hX hR hXsub η
  have hnr : (k : ℂ) ∈ ComplexWavenumberAnalyticityAndDispersion3DND.nonResonantSet
      hX hR hXsub η₂ :=
    (ofReal_mem_nonResonantSet_iff hX hR hXsub η k).mpr (not_not.mpr hunit)
  have hrec := ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_reciprocity
    hX hR hXsub η₂ hnr ω θ
  rw [ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_ofReal,
      ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_ofReal] at hrec
  have hL : cDot q (transverseProj ω p) = cDot q p := by
    rw [transverseProj_apply, cDot_sub_right, cDot_smul_right, cDot_comm q (ofReal3 ω), hq]
    simp
  have hR' : cDot p (transverseProj (-θ) q) = cDot p q := by
    have hneg : ofReal3 (-θ) = -ofReal3 θ := by ext i; simp [ofReal3_apply]
    have hθp : cDot (ofReal3 (-θ)) p = 0 := by
      rw [hneg, cDot_comm, show cDot p (-ofReal3 θ) = -cDot p (ofReal3 θ) by
        rw [show -ofReal3 θ = (-1 : ℂ) • ofReal3 θ by simp, cDot_smul_right]; ring,
        cDot_comm, hp, neg_zero]
    rw [transverseProj_apply, cDot_sub_right, cDot_smul_right, cDot_comm p (ofReal3 (-θ)), hθp]
    simp
  unfold emFarFieldE
  rw [cDot_smul_right, cDot_smul_right, hL, hR', cDot_comm p q]
  change ScatteringMatrixUnitarity3DND.farFieldKernel3D k hX hR hXsub η₂ ω θ * cDot q p =
    ScatteringMatrixUnitarity3DND.farFieldKernel3D k hX hR hXsub η₂ (-θ) (-ω) * cDot q p
  rw [hrec]

/-- For any two directions `θ, ω ∈ ℝ³`, there exists a unit real polarization `p` orthogonal to
both `θ` and `ω`. -/
theorem exists_shared_unit_transverse_pol (θ ω : R3) :
    ∃ p : R3, ‖p‖ = 1 ∧ ⟪θ, p⟫ = 0 ∧ ⟪ω, p⟫ = 0 := by
  let w : R3 := WithLp.toLp 2
    ![θ 1 * ω 2 - θ 2 * ω 1, θ 2 * ω 0 - θ 0 * ω 2, θ 0 * ω 1 - θ 1 * ω 0]
  by_cases hw : w ≠ 0
  · refine ⟨(‖w‖⁻¹ : ℝ) • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [real_inner_smul_right]
      have h0 : ⟪θ, w⟫ = 0 := by
        simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
      rw [h0, mul_zero]
    · rw [real_inner_smul_right]
      have h0 : ⟪ω, w⟫ = 0 := by
        simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
      rw [h0, mul_zero]
  · push Not at hw
    let c₁ : R3 := WithLp.toLp 2 ![-(θ 1), θ 0, 0]
    let c₃ : R3 := WithLp.toLp 2 ![0, -(θ 2), θ 1]
    by_cases hθ0 : θ = 0
    · subst hθ0
      by_cases hω0 : ω = 0
      · subst hω0
        exact ⟨e3 0, by simp [e3], by simp, by simp⟩
      · by_cases ha : ω 0 ≠ 0 ∨ ω 1 ≠ 0
        · let q : R3 := WithLp.toLp 2 ![-(ω 1), ω 0, 0]
          have hq0 : q ≠ 0 := by
            intro h; rcases ha with h0 | h1
            · exact h0 (by simpa [q] using congrArg (fun v : R3 => v 1) h)
            · exact h1 (by simpa [q] using congrArg (fun v : R3 => -(v 0)) h)
          refine ⟨(‖q‖⁻¹ : ℝ) • q, ?_, by simp, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq0)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0)]
          · rw [real_inner_smul_right]
            have : ⟪ω, q⟫ = 0 := by
              simp [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
              ring
            rw [this, mul_zero]
        · push Not at ha
          refine ⟨e3 0, by simp [e3], by simp, ?_⟩
          simp [e3, EuclideanSpace.inner_single_right, ha.1]
    · by_cases ha : θ 0 ≠ 0 ∨ θ 1 ≠ 0
      · have hc10 : c₁ ≠ 0 := by
          intro h; rcases ha with h0 | h1
          · exact h0 (by simpa [c₁] using congrArg (fun v : R3 => v 1) h)
          · exact h1 (by simpa [c₁] using congrArg (fun v : R3 => -(v 0)) h)
        have h1 : ⟪θ, c₁⟫ = 0 := by
          simp [c₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
        have hpar : ∀ j : Fin 3, ‖θ‖ ^ 2 * ω j = ⟪θ, ω⟫ * θ j := by
          have hcross_eq : ∀ i : Fin 3, w i = 0 := fun i => by rw [hw]; rfl
          have h0 := hcross_eq 0; have h1' := hcross_eq 1; have h2' := hcross_eq 2
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
            at h0 h1' h2'
          intro j
          have hn : ‖θ‖ ^ 2 = θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
          have hi : ⟪θ, ω⟫ = θ 0 * ω 0 + θ 1 * ω 1 + θ 2 * ω 2 := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
          fin_cases j
          · change ‖θ‖ ^ 2 * ω 0 = ⟪θ, ω⟫ * θ 0
            rw [hn, hi]; linear_combination θ 2 * h1' - θ 1 * h2'
          · change ‖θ‖ ^ 2 * ω 1 = ⟪θ, ω⟫ * θ 1
            rw [hn, hi]; linear_combination θ 0 * h2' - θ 2 * h0
          · change ‖θ‖ ^ 2 * ω 2 = ⟪θ, ω⟫ * θ 2
            rw [hn, hi]; linear_combination θ 1 * h0 - θ 0 * h1'
        have hmul : ‖θ‖ ^ 2 * ⟪ω, c₁⟫ = ⟪θ, ω⟫ * ⟪θ, c₁⟫ := by
          have hl : ‖θ‖ ^ 2 * ⟪ω, c₁⟫ =
              c₁ 0 * (‖θ‖ ^ 2 * ω 0) + c₁ 1 * (‖θ‖ ^ 2 * ω 1) + c₁ 2 * (‖θ‖ ^ 2 * ω 2) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
          rw [hl, hpar 0, hpar 1, hpar 2]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
        rw [h1, mul_zero] at hmul
        have hωc1 : ⟪ω, c₁⟫ = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (by positivity)
        refine ⟨(‖c₁‖⁻¹ : ℝ) • c₁, ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc10)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc10)]
        · rw [real_inner_smul_right, h1, mul_zero]
        · rw [real_inner_smul_right, hωc1, mul_zero]
      · push Not at ha
        have hθ2 : θ 2 ≠ 0 := by
          intro h2; apply hθ0; ext i; fin_cases i
          · exact ha.1
          · exact ha.2
          · exact h2
        have hc30 : c₃ ≠ 0 := by
          intro h; exact hθ2 (by simpa [c₃] using congrArg (fun v : R3 => -(v 1)) h)
        have h3 : ⟪θ, c₃⟫ = 0 := by
          simp [c₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
        have hcross_eq : ∀ i : Fin 3, w i = 0 := fun i => by rw [hw]; rfl
        have h0 := hcross_eq 0; have h1' := hcross_eq 1
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, ha.1, ha.2] at h0 h1'
        have hω1 : ω 1 = 0 := by
          have : -(θ 2 * ω 1) = 0 := by linarith only [h0]
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hθ2
        have hωc3 : ⟪ω, c₃⟫ = 0 := by
          simp [c₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
            ha.2, hω1]
        refine ⟨(‖c₃‖⁻¹ : ℝ) • c₃, ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc30)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc30)]
        · rw [real_inner_smul_right, h3, mul_zero]
        · rw [real_inner_smul_right, hωc3, mul_zero]

/-- Parseval identity for the transverse projections of an orthonormal polarization pair `(p₁, p₂)`
orthogonal to `θ`: `‖P_ω p₁‖² + ‖P_ω p₂‖² = 1 + ⟨ω, θ⟩²`. -/
theorem norm_transverseProj_orthonormal_pair {ω θ p₁ p₂ : R3}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hθ1 : ⟪θ, p₁⟫ = 0) (hθ2 : ⟪θ, p₂⟫ = 0) (h12 : ⟪p₁, p₂⟫ = 0) :
    ‖transverseProj ω (ofReal3 p₁)‖ ^ 2 + ‖transverseProj ω (ofReal3 p₂)‖ ^ 2 =
      1 + ⟪ω, θ⟫ ^ 2 := by
  have hs1 := norm_transverseProj_sq_add hω (ofReal3 p₁)
  have hs2 := norm_transverseProj_sq_add hω (ofReal3 p₂)
  rw [norm_ofReal3, hp₁, one_pow, cDot_ofReal3_ofReal3, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hs1
  rw [norm_ofReal3, hp₂, one_pow, cDot_ofReal3_ofReal3, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hs2
  let b : Fin 3 → R3 := ![θ, p₁, p₂]
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [b, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        one_ne_zero, zero_ne_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, real_inner_self_eq_norm_sq,
        hθ, hp₁, hp₂, one_pow, hθ1, hθ2, h12]
    · rw [real_inner_comm]; exact hθ1
    · rw [real_inner_comm]; exact hθ2
    · rw [real_inner_comm]; exact h12
  let ob : OrthonormalBasis (Fin 3) ℝ R3 :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := b) hon (by
      have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = 3 := by
        rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
      have htop : Submodule.span ℝ (Set.range b) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hspan, finrank_euclideanSpace_fin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hpars : ⟪ω, θ⟫ ^ 2 + ⟪ω, p₁⟫ ^ 2 + ⟪ω, p₂⟫ ^ 2 = 1 := by
    have h := ob.sum_sq_norm_inner_right ω
    rw [hω, one_pow, Fin.sum_univ_three] at h
    have heq : ∀ i : Fin 3, ob i = b i := fun i => by
      simp [ob]
    simp only [heq, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs] at h
    rw [real_inner_comm θ ω, real_inner_comm p₁ ω, real_inner_comm p₂ ω]
    linarith only [h]
  linarith only [hs1, hs2, hpars]

/-- Dual-polarization (H/V) maximum-ratio combiner recovering the scalar scattering amplitude
from two orthogonal incident polarizations `p₁, p₂ ⊥ θ`. -/
def dualPolCombine (ω θ p₁ p₂ : R3) (E₁ E₂ : C3) : ℂ :=
  (cDot (transverseProj ω (ofReal3 p₁)) E₁ + cDot (transverseProj ω (ofReal3 p₂)) E₂) /
    ((1 + ⟪ω, θ⟫ ^ 2 : ℝ) : ℂ)

private theorem cDot_transverseProj_ofReal3_self (ω p : R3) :
    cDot (transverseProj ω (ofReal3 p)) (transverseProj ω (ofReal3 p)) =
      ((‖transverseProj ω (ofReal3 p)‖ ^ 2 : ℝ) : ℂ) := by
  let r : R3 := p - ⟪ω, p⟫ • ω
  have heq : transverseProj ω (ofReal3 p) = ofReal3 r := by
    ext i
    simp [transverseProj_apply, cDot_ofReal3_ofReal3, r, ofReal3_apply]
  rw [heq, cDot_ofReal3_self, norm_ofReal3]

/-- Exact scalar amplitude recovery from orthogonal H/V polarizations via `dualPolCombine`. -/
theorem dualPolCombine_emFarFieldE (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ω θ p₁ p₂ : R3}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hθ1 : ⟪θ, p₁⟫ = 0) (hθ2 : ⟪θ, p₂⟫ = 0) (h12 : ⟪p₁, p₂⟫ = 0) :
    dualPolCombine ω θ p₁ p₂
      (emFarFieldE k hX hR hXsub η ω θ (ofReal3 p₁))
      (emFarFieldE k hX hR hXsub η ω θ (ofReal3 p₂)) =
    farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
      (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω := by
  have hsum := norm_transverseProj_orthonormal_pair hω hθ hp₁ hp₂ hθ1 hθ2 h12
  have hpos : (1 + ⟪ω, θ⟫ ^ 2 : ℝ) ≠ 0 := by positivity
  unfold dualPolCombine emFarFieldE
  rw [cDot_smul_right, cDot_smul_right, cDot_transverseProj_ofReal3_self,
      cDot_transverseProj_ofReal3_self, ← mul_add, ← Complex.ofReal_add, hsum]
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hpos)]

/-- Unit-gain noise transfer for the dual-polarization H/V combiner:
`‖dualPolCombine(E₁, E₂) - dualPolCombine(E₁', E₂')‖ ≤
√((‖E₁-E₁'‖² + ‖E₂-E₂'‖²) / (1 + ⟨ω,θ⟩²))`. -/
theorem norm_dualPolCombine_sub_le {ω θ p₁ p₂ : R3}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hθ1 : ⟪θ, p₁⟫ = 0) (hθ2 : ⟪θ, p₂⟫ = 0) (h12 : ⟪p₁, p₂⟫ = 0)
    (E₁ E₂ E₁' E₂' : C3) :
    ‖dualPolCombine ω θ p₁ p₂ E₁ E₂ - dualPolCombine ω θ p₁ p₂ E₁' E₂'‖ ≤
      Real.sqrt ((‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) / (1 + ⟪ω, θ⟫ ^ 2)) := by
  set u₁ := transverseProj ω (ofReal3 p₁)
  set u₂ := transverseProj ω (ofReal3 p₂)
  set D : ℝ := 1 + ⟪ω, θ⟫ ^ 2
  have hDpos : 0 < D := by positivity
  have hsum : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = D :=
    norm_transverseProj_orthonormal_pair hω hθ hp₁ hp₂ hθ1 hθ2 h12
  have hnum : ‖cDot u₁ (E₁ - E₁') + cDot u₂ (E₂ - E₂')‖ ≤
      Real.sqrt D * Real.sqrt (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) := by
    have htri : ‖cDot u₁ (E₁ - E₁') + cDot u₂ (E₂ - E₂')‖ ≤
        ‖u₁‖ * ‖E₁ - E₁'‖ + ‖u₂‖ * ‖E₂ - E₂'‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_cDot_le _ _) (norm_cDot_le _ _))
    have hcs : (‖u₁‖ * ‖E₁ - E₁'‖ + ‖u₂‖ * ‖E₂ - E₂'‖) ^ 2 ≤
        D * (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) := by
      rw [← hsum]; nlinarith only [sq_nonneg (‖u₁‖ * ‖E₂ - E₂'‖ - ‖u₂‖ * ‖E₁ - E₁'‖)]
    have hrhs_sq : (Real.sqrt D * Real.sqrt (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2)) ^ 2 =
        D * (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hDpos.le, Real.sq_sqrt (by positivity)]
    nlinarith only [htri, hcs, hrhs_sq, norm_nonneg (cDot u₁ (E₁ - E₁') + cDot u₂ (E₂ - E₂')),
      mul_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2))]
  have hdiff : dualPolCombine ω θ p₁ p₂ E₁ E₂ - dualPolCombine ω θ p₁ p₂ E₁' E₂' =
      (cDot u₁ (E₁ - E₁') + cDot u₂ (E₂ - E₂')) / (D : ℂ) := by
    unfold dualPolCombine
    rw [← sub_div, show cDot u₁ E₁ + cDot u₂ E₂ - (cDot u₁ E₁' + cDot u₂ E₂') =
        (cDot u₁ E₁ - cDot u₁ E₁') + (cDot u₂ E₂ - cDot u₂ E₂') by ring,
      ← cDot_sub_right, ← cDot_sub_right]
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le,
      Real.sqrt_div (by positivity)]
  calc ‖cDot u₁ (E₁ - E₁') + cDot u₂ (E₂ - E₂')‖ / D
      ≤ Real.sqrt D * Real.sqrt (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) / D :=
        div_le_div_of_nonneg_right hnum hDpos.le
    _ = Real.sqrt (‖E₁ - E₁'‖ ^ 2 + ‖E₂ - E₂'‖ ^ 2) / Real.sqrt D := by
        have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
        have hsd : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
        field_simp [hsd, hDpos.ne']; rw [sq, hsq]; ring

/-- Single-shared-polarization `1×` noise transfer from vector EM far fields to scalar
far-field amplitude. -/
theorem norm_emFarField_shared_pol_scalar_le (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X) {ω θ : R3} {δ : ℝ}
    (hdata : ∀ p : R3, ‖p‖ = 1 → ⟪θ, p⟫ = 0 →
      ‖emFarFieldE k hX hR hXsub η₁ ω θ (ofReal3 p) -
        emFarFieldE k hX hR hXsub η₂ ω θ (ofReal3 p)‖ ≤ δ) :
    ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ := by
  obtain ⟨p, hp, hθp, hωp⟩ := exists_shared_unit_transverse_pol θ ω
  have hproj : transverseProj ω (ofReal3 p) = ofReal3 p :=
    transverseProj_eq_self_of_orth (by rw [cDot_ofReal3_ofReal3, hωp, Complex.ofReal_zero])
  have h := hdata p hp hθp
  rw [emFarFieldE, emFarFieldE, hproj, ← sub_smul, norm_smul, norm_ofReal3, hp, mul_one] at h
  exact h

end DyadicEMFarFieldAndPolarizationCombining3D

/-! ## Section 3: Vector Maxwell uniqueness, Wave-2 Schur-Born, and partial-direction stability -/

section VectorMaxwellTomographyStability3D

variable {X : Set R3} {R : ℝ}

/-- Global 3D vector Maxwell uniqueness for passive dielectric contrasts `ε_r = 1 + η`
(`Im η ≥ 0`) from transverse electric far-field measurements at a single frequency `k > 0`. -/
theorem maxwell_farField_uniqueness_3D {k L : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hdata : ∀ ω θ p : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖p‖ = 1 → ⟪θ, p⟫ = 0 →
      emFarFieldE k hX hR hXsub η₁ ω θ (ofReal3 p) =
        emFarFieldE k hX hR hXsub η₂ ω θ (ofReal3 p)) :
    η₁ = η₂ := by
  refine refractive_uniqueness_3D hk hX hR hXsub hRL η₁ η₂ hp₁ hp₂ fun θ ω hθ hω => ?_
  have h := norm_emFarField_shared_pol_scalar_le k hX hR hXsub η₁ η₂ (ω := ω) (θ := θ) (δ := 0)
    fun p hp hθp => by rw [hdata ω θ p hω hθ hp hθp, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Full-aperture elementary closed-form 3D log-stability for vector Maxwell dielectric
tomography (wavelength form `λ = 2π / k`). -/
theorem maxwell_full_aperture_elem_log_stability_3D {k L M α S_H γ δ : ℝ}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hδ : 0 < δ) (hδt : δ < elemNoiseThreshold3D k R L M α γ)
    (hdata : ∀ ω θ p : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖p‖ = 1 → ⟪θ, p⟫ = 0 →
      ‖emFarFieldE k hX hR hXsub η₁ ω θ (ofReal3 p) -
        emFarFieldE k hX hR hXsub η₂ ω θ (ofReal3 p)‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) :=
  refractive_full_aperture_elem_log_stability_3D hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob hδ hδt fun θ ω hθ hω =>
      norm_emFarField_shared_pol_scalar_le k hX hR hXsub η₁ η₂ fun p hp hθp =>
        hdata ω θ p hω hθ hp hθp

/-- Wave-2 Schur-Born high-frequency Sobolev stability transferred to vector Maxwell far-field
measurements (`1×` noise transfer via shared transverse polarization). -/
theorem maxwell_schur_born_sobolev_stability_3D (hX : MeasurableSet X)
    {k q θ α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {η₁ η₂ : LInfR3 X}
    (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q)
    (hsmall : 4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) *
      schurNonlinearFactor3D q ≤ θ)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hdata : ∀ ω θ₀ p : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 → ‖p‖ = 1 → ⟪θ₀, p⟫ = 0 →
      ‖emFarFieldE k hX hR hXsub η₁ ω θ₀ (ofReal3 p) -
        emFarFieldE k hX hR hXsub η₂ ω θ₀ (ofReal3 p)‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ) ^ 2 +
        (Real.pi ^ α * S_H * k ^ (-α)) ^ 2) :=
  schur_highFreq_born_sobolev_stability_3D hX hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ
    h₁ h₂ hsmall hsob fun ω θ₀ hω hθ₀ =>
      norm_emFarField_shared_pol_scalar_le k hX hR hXsub η₁ η₂ fun p hp hθp =>
        hdata ω θ₀ p hω hθ₀ hp hθp

/-- Partial-direction orthogonal-cap visible-wedge stability (`AH11`) transferred directly to
vector Maxwell electromagnetic far-field data. -/
theorem maxwell_orthCaps_inscribed_ball_stability_3D (hX : MeasurableSet X)
    {k ε q θ δ τ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (horth : ⟪p₁, p₂⟫ = 0)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    {η₁ η₂ : LInfR3 X}
    (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q)
    (hsmall : Real.sqrt (ε ^ 3 / (24 * k)) * measBound k X * schurNonlinearFactor3D q ≤ θ)
    (htail : ‖contrastExtL2 hX hR hXsub (η₁ - η₂) -
      spectralProj (ball ((k / (2 * Real.pi)) • (p₁ - p₂))
        ((k / (2 * Real.pi)) * (ε / 4))) measurableSet_ball
        (contrastExtL2 hX hR hXsub (η₁ - η₂))‖ ≤ τ)
    (hdata : ∀ ω ∈ unitCap3D p₁ ε, ∀ θ₀ ∈ unitCap3D p₂ ε, ∀ p : R3,
      ‖p‖ = 1 → ⟪θ₀, p⟫ = 0 →
      ‖emFarFieldE k hX hR hXsub η₁ ω θ₀ (ofReal3 p) -
        emFarFieldE k hX hR hXsub η₂ ω θ₀ (ofReal3 p)‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      (1 - θ)⁻¹ * Real.sqrt ((Real.sqrt (ε ^ 3 / (24 * k)) * δ) ^ 2 + τ ^ 2) :=
  tight_orthCaps_inscribed_ball_stability_3D hX hR hk hXsub hp₁ hp₂ horth hε0 hε1
    hq0 hq1 hθ0 hθ1 hδ hτ h₁ h₂ hsmall htail fun ω hω θ₀ hθ₀ =>
      norm_emFarField_shared_pol_scalar_le k hX hR hXsub η₁ η₂ fun p hp hθp =>
        hdata ω hω θ₀ hθ₀ p hp hθp

/-- Concrete 3 GHz microwave benchmark (`λ = 0.1` m ⇒ `k = 20π ∈ (30, 63)`), plus visible-wedge
noise factor `< 2 × 10⁻⁵` at `k = 60, ε = 1/2, δ = 10⁻³`. -/
theorem maxwell_microwave_3GHz_wavelength_benchmark :
    (30 : ℝ) < wavenumberOfWavelength (1 / 10 : ℝ) ∧
    wavenumberOfWavelength (1 / 10 : ℝ) < 63 ∧
    Real.sqrt ((1 / 2 : ℝ) ^ 3 / (24 * 60)) * (1 / 1000 : ℝ) < 2 / 100000 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wavenumberOfWavelength; linarith [Real.pi_gt_three]
  · unfold wavenumberOfWavelength; linarith [Real.pi_lt_d2]
  · have harg : (1 / 2 : ℝ) ^ 3 / (24 * 60) < (2 / 100 : ℝ) ^ 2 := by norm_num
    have hrt : Real.sqrt ((1 / 2 : ℝ) ^ 3 / (24 * 60)) < 2 / 100 := by
      have hsq : Real.sqrt ((2 / 100 : ℝ) ^ 2) = 2 / 100 := Real.sqrt_sq (by norm_num)
      rw [← hsq]
      exact Real.sqrt_lt_sqrt (by norm_num) harg
    linarith only [hrt]

end VectorMaxwellTomographyStability3D

/-! ## Section 4: Capstone -/

section Capstone

/-- **AH14 Capstone:** bundles (1) 3D vector calculus and incident transverse Maxwell plane wave,
(2) EM far-field transversality, Silver–Müller relation, and Lorentz reciprocity,
(3) dual-polarization H/V exact scalar recovery and unit-gain noise transfer,
(4) passive EM uniqueness and Wave-2 Schur-Born Sobolev stability, and
(5) partial-direction orthogonal-cap vector EM visible-wedge stability. -/
theorem vector_maxwell_scattering_3D_capstone :
    (∀ {E : R3 → C3} (_ : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i)) (x : R3),
      div3 (curl3 E) x = 0 ∧
      curl3 (curl3 E) x = grad3 (div3 E) x - vecLaplacian3 E x) ∧
    (∀ {k : ℝ} {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ω : R3} (_ : ‖ω‖ = 1)
      (θ : R3) (p : C3),
      cDot (ofReal3 ω) (emFarFieldE k hX hR hXsub η ω θ p) = 0 ∧
      ‖emFarFieldH k hX hR hXsub η ω θ p‖ = ‖emFarFieldE k hX hR hXsub η ω θ p‖) ∧
    (∀ {k : ℝ} {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ω θ p₁ p₂ : R3}
      (_ : ‖ω‖ = 1) (_ : ‖θ‖ = 1) (_ : ‖p₁‖ = 1) (_ : ‖p₂‖ = 1)
      (_ : ⟪θ, p₁⟫ = 0) (_ : ⟪θ, p₂⟫ = 0) (_ : ⟪p₁, p₂⟫ = 0),
      dualPolCombine ω θ p₁ p₂
        (emFarFieldE k hX hR hXsub η ω θ (ofReal3 p₁))
        (emFarFieldE k hX hR hXsub η ω θ (ofReal3 p₂)) =
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω) ∧
    (∀ {X : Set R3} {k R L : ℝ} (_ : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (_ : 2 * R < L)
      (η₁ η₂ : LInfR3 X) (_ : IsPassive η₁) (_ : IsPassive η₂),
      (∀ ω θ p : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖p‖ = 1 → ⟪θ, p⟫ = 0 →
        emFarFieldE k hX hR hXsub η₁ ω θ (ofReal3 p) =
          emFarFieldE k hX hR hXsub η₂ ω θ (ofReal3 p)) →
      η₁ = η₂) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R k ε q θ δ τ : ℝ}
      (hR : 0 < R) (_ : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
      {p₁ p₂ : R3} (_ : ‖p₁‖ = 1) (_ : ‖p₂‖ = 1) (_ : ⟪p₁, p₂⟫ = 0)
      (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 ≤ q) (_ : q < 1) (_ : 0 ≤ θ) (_ : θ < 1)
      (_ : 0 ≤ δ) (_ : 0 ≤ τ) {η₁ η₂ : LInfR3 X},
      tightElemContrastLip3D k R * ‖η₁‖ ≤ q →
      tightElemContrastLip3D k R * ‖η₂‖ ≤ q →
      Real.sqrt (ε ^ 3 / (24 * k)) * measBound k X * schurNonlinearFactor3D q ≤ θ →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂) -
        spectralProj (ball ((k / (2 * Real.pi)) • (p₁ - p₂))
          ((k / (2 * Real.pi)) * (ε / 4))) measurableSet_ball
          (contrastExtL2 hX hR hXsub (η₁ - η₂))‖ ≤ τ →
      (∀ ω ∈ unitCap3D p₁ ε, ∀ θ₀ ∈ unitCap3D p₂ ε, ∀ p : R3,
        ‖p‖ = 1 → ⟪θ₀, p⟫ = 0 →
        ‖emFarFieldE k hX hR hXsub η₁ ω θ₀ (ofReal3 p) -
          emFarFieldE k hX hR hXsub η₂ ω θ₀ (ofReal3 p)‖ ≤ δ) →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        (1 - θ)⁻¹ * Real.sqrt ((Real.sqrt (ε ^ 3 / (24 * k)) * δ) ^ 2 + τ ^ 2)) :=
  ⟨fun hE x => ⟨div3_curl3_eq_zero hE x, curl3_curl3_eq_grad3_div3_sub_laplacian hE x⟩,
   fun hX _ hR hXsub η _ hω θ p =>
     ⟨emFarFieldE_transverse _ hX hR hXsub η hω θ p,
      (emFarField_silverMuller _ hX hR hXsub η hω θ p).2⟩,
   fun hX _ hR hXsub η _ _ _ _ hω hθ hp₁ hp₂ hθ1 hθ2 h12 =>
     dualPolCombine_emFarFieldE _ hX hR hXsub η hω hθ hp₁ hp₂ hθ1 hθ2 h12,
   fun hk hX hR hXsub hRL η₁ η₂ hp₁ hp₂ hd =>
     maxwell_farField_uniqueness_3D hk hX hR hXsub hRL η₁ η₂ hp₁ hp₂ hd,
   fun hX _ _ _ _ _ _ _ hR hk hXsub _ _ hp₁ hp₂ horth hε0 hε1 hq0 hq1 hθ0 hθ1 hδ hτ
     _ _ h₁ h₂ hsm htail hd =>
     maxwell_orthCaps_inscribed_ball_stability_3D hX hR hk hXsub hp₁ hp₂ horth hε0 hε1
       hq0 hq1 hθ0 hθ1 hδ hτ h₁ h₂ hsm htail hd⟩

end Capstone

end MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
