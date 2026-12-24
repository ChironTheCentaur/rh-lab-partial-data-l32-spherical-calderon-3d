/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D
public import MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D

/-!
# Inhomogeneous 3D Maxwell PDE, box Stratton–Chu identity, and TE/TM `(ε, μ)` separation (AH17)

Tier-2 vector 3D Maxwell electromagnetic scattering built additively on `AH14`
(`VectorMaxwellScattering3D`), `BoxGreensAlessandriniDtN`, `AH11` (`PartialDirectionBornWedge3D`),
and `AH16` (`TightLabScatteringBoundsWave3_3D`):

1. **`InhomogeneousMaxwellPDE3D`:**
   - Scalar/vector product rules (`partDeriv3_mul`, `partDeriv3_inv`, `div3_smul`, `curl3_smul`)
     and the Poynting divergence identity `div3_cross3`.
   - Inhomogeneous time-harmonic Maxwell system `∇ × E = i k μ H`, `∇ × H = -i k ε E`:
     `inhom_maxwell_div_D_eq_zero`, `inhom_maxwell_div_B_eq_zero`, `inhom_maxwell_div_E_eq`,
     `inhom_maxwell_curl_inv_mu_curl`, and the exact inhomogeneous vector Helmholtz PDE
     `inhom_maxwell_vectorHelmholtz_3D`.
2. **`BoxDivergenceAndMaxwellAlessandrini3D`:**
   - `boxDivFlux3D` and the 3D box divergence theorem `box_divergence_theorem_3D` for `C¹` fields.
   - `maxwell_poynting_div_identity`, the exact 3D box Maxwell–Alessandrini / Stratton–Chu
     identity `box_maxwell_alessandrini_identity_3D`, and `box_maxwell_lorentz_reciprocity_3D`.
3. **`BistaticTETMSeparationEpsMu3D`:**
   - Born Maxwell electric far field `bornMaxwellFarFieldE` combining electric and magnetic
     contrasts `(f_ε, f_μ)`.
   - First Kerker zero-backscattering (`kerker_backscatter_vanishing_3D`) and second Kerker
     zero-forward-scattering (`kerker_forward_vanishing_3D`) theorems.
   - Bistatic TE/TM projections (`teSignal`, `tmSignal`), exact algebraic inversion
     (`extractEpsFourier`, `extractMuFourier`) for `|⟪ω, θ⟫| < 1`, and noise transfer
     `4π / (k² (1 - |c|)) · δ`.
   - Uniform orthogonal-cap separation (`joint_epsMu_orthCaps_born_stability_3D`) and
     non-collinear bistatic shell full-aperture `(ε, μ)` Born–Sobolev stability
     (`joint_epsMu_fullAperture_born_sobolev_3D`) using explicit `cgoFrame` wavevectors.
4. **`Capstone`:** 4-clause `vector_maxwell_inhomogeneous_3D_capstone`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D

open MeasureTheory Filter Topology Metric Set Real FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (contrastExt memLp_two_contrastExt cgoFrame cgoFrame_inner_one cgoFrame_inner_two)
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
  (boxCube measurableSet_boxCube boxPoint boxPoint_eq_add_smul hasDerivAt_boxPoint
    dirDeriv integrableOn_boxSetND_of_continuous integral_boxSetND_eq_iterated)
open MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D
  (unitCap3D ball_subset_ewaldWedge3D_orthCaps)
open MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (boxSetND measurableSet_boxSetND)

/-! ## Section 1: Inhomogeneous Maxwell product rules, Poynting identity, and vector Helmholtz -/

section InhomogeneousMaxwellPDE3D

theorem partDeriv3_mul {f g : R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv3 j (fun y => f y * g y) x =
      partDeriv3 j f x * g x + f x * partDeriv3 j g x := by
  unfold partDeriv3
  rw [fderiv_fun_mul hf hg]
  simp [add_comm, mul_comm]

theorem partDeriv3_inv {f : R3 → ℂ} {x : R3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    partDeriv3 j (fun y => (f y)⁻¹) x = -(f x ^ 2)⁻¹ * partDeriv3 j f x := by
  have h1 : HasFDerivAt (fun y : R3 => (f y)⁻¹) _ x :=
    ((hasDerivAt_inv hfx).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  unfold partDeriv3
  rw [h1.fderiv]
  simp [mul_comm]

theorem cDot_sub_left (u v w : C3) : cDot (u - v) w = cDot u w - cDot v w := by
  rw [cDot_comm, cDot_sub_right, cDot_comm w u, cDot_comm w v]

theorem cDot_add_left (u v w : C3) : cDot (u + v) w = cDot u w + cDot v w := by
  rw [cDot_comm, cDot_add_right, cDot_comm w u, cDot_comm w v]

theorem cross3_add_right (u v w : C3) : cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_left (c : ℂ) (u v : C3) : cross3 (c • u) v = c • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cDot_cross3_swap (a b c : C3) : cDot a (cross3 b c) = cDot b (cross3 c a) := by
  simp [cDot, cross3, Fin.sum_univ_three]; ring

/-- Product rule for divergence: `∇ · (φ E) = (∇ φ) · E + φ (∇ · E)`. -/
theorem div3_smul {φ : R3 → ℂ} {E : R3 → C3} {x : R3}
    (hφ : DifferentiableAt ℝ φ x) (hE : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E y i) x) :
    div3 (fun y => φ y • E y) x = cDot (grad3 φ x) (E x) + φ x * div3 E x := by
  simp only [div3, cDot, grad3, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partDeriv3_mul j hφ (hE j)]

/-- Product rule for curl: `∇ × (φ E) = (∇ φ) × E + φ (∇ × E)`. -/
theorem curl3_smul {φ : R3 → ℂ} {E : R3 → C3} {x : R3}
    (hφ : DifferentiableAt ℝ φ x) (hE : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E y i) x) :
    curl3 (fun y => φ y • E y) x = cross3 (grad3 φ x) (E x) + φ x • curl3 E x := by
  ext i; fin_cases i
  · change partDeriv3 1 (fun y => φ y * E y 2) x - partDeriv3 2 (fun y => φ y * E y 1) x =
      (partDeriv3 1 φ x * E x 2 - partDeriv3 2 φ x * E x 1) +
        φ x * (partDeriv3 1 (fun y => E y 2) x - partDeriv3 2 (fun y => E y 1) x)
    rw [partDeriv3_mul 1 hφ (hE 2), partDeriv3_mul 2 hφ (hE 1)]; ring
  · change partDeriv3 2 (fun y => φ y * E y 0) x - partDeriv3 0 (fun y => φ y * E y 2) x =
      (partDeriv3 2 φ x * E x 0 - partDeriv3 0 φ x * E x 2) +
        φ x * (partDeriv3 2 (fun y => E y 0) x - partDeriv3 0 (fun y => E y 2) x)
    rw [partDeriv3_mul 2 hφ (hE 0), partDeriv3_mul 0 hφ (hE 2)]; ring
  · change partDeriv3 0 (fun y => φ y * E y 1) x - partDeriv3 1 (fun y => φ y * E y 0) x =
      (partDeriv3 0 φ x * E x 1 - partDeriv3 1 φ x * E x 0) +
        φ x * (partDeriv3 0 (fun y => E y 1) x - partDeriv3 1 (fun y => E y 0) x)
    rw [partDeriv3_mul 0 hφ (hE 1), partDeriv3_mul 1 hφ (hE 0)]; ring

theorem div3_sub {F G : R3 → C3} {x : R3}
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x)
    (hG : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => G y i) x) :
    div3 (fun y => F y - G y) x = div3 F x - div3 G x := by
  simp only [div3, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => partDeriv3_sub j (hF j) (hG j)

/-- **Poynting divergence identity:** `∇ · (E × H) = H · (∇ × E) - E · (∇ × H)`. -/
theorem div3_cross3 {E H : R3 → C3} {x : R3}
    (hE : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E y i) x)
    (hH : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H y i) x) :
    div3 (fun y => cross3 (E y) (H y)) x =
      cDot (H x) (curl3 E x) - cDot (E x) (curl3 H x) := by
  simp only [div3, Fin.sum_univ_three, cross3, vec3_zero, vec3_one, vec3_two]
  have hmul : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => E y i * H y j) x :=
    fun i j => (hE i).mul (hH j)
  rw [partDeriv3_sub 0 (hmul 1 2) (hmul 2 1),
      partDeriv3_sub 1 (hmul 2 0) (hmul 0 2),
      partDeriv3_sub 2 (hmul 0 1) (hmul 1 0),
      partDeriv3_mul 0 (hE 1) (hH 2), partDeriv3_mul 0 (hE 2) (hH 1),
      partDeriv3_mul 1 (hE 2) (hH 0), partDeriv3_mul 1 (hE 0) (hH 2),
      partDeriv3_mul 2 (hE 0) (hH 1), partDeriv3_mul 2 (hE 1) (hH 0)]
  simp only [cDot, Fin.sum_univ_three, curl3, vec3_zero, vec3_one, vec3_two]
  ring

private theorem div3_const_smul' (c : ℂ) {F : R3 → C3} {x : R3}
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x) :
    div3 (fun y => c • F y) x = c * div3 F x := by
  simp only [div3, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => partDeriv3_const_mul c j (hF j)

private theorem curl3_const_smul' (c : ℂ) {F : R3 → C3} {x : R3}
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

private theorem ik_mul_neg_ik (k : ℝ) :
    Complex.I * (k : ℂ) * -(Complex.I * (k : ℂ)) = (k : ℂ) ^ 2 := by
  calc Complex.I * (k : ℂ) * -(Complex.I * (k : ℂ))
      = -(Complex.I ^ 2) * (k : ℂ) ^ 2 := by ring
    _ = (k : ℂ) ^ 2 := by rw [Complex.I_sq]; ring

/-- Inhomogeneous Gauss's law for electric flux: `∇ · (ε E) = 0` for `k ≠ 0`. -/
theorem inhom_maxwell_div_D_eq_zero {k : ℝ} (hk : k ≠ 0) {ε : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hH : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => H y i))
    (hD : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => (ε y • E y) i) x)
    (hampere : curl3 H = fun y => (-(Complex.I * (k : ℂ))) • (ε y • E y)) :
    div3 (fun y => ε y • E y) x = 0 := by
  have h0 : div3 (curl3 H) x = 0 := div3_curl3_eq_zero hH x
  rw [hampere, div3_const_smul' _ hD] at h0
  have hc : -(Complex.I * (k : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- Inhomogeneous Gauss's law for magnetic flux: `∇ · (μ H) = 0` for `k ≠ 0`. -/
theorem inhom_maxwell_div_B_eq_zero {k : ℝ} (hk : k ≠ 0) {μ : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hE : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i))
    (hB : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => (μ y • H y) i) x)
    (hfaraday : curl3 E = fun y => (Complex.I * (k : ℂ)) • (μ y • H y)) :
    div3 (fun y => μ y • H y) x = 0 := by
  have h0 : div3 (curl3 E) x = 0 := div3_curl3_eq_zero hE x
  rw [hfaraday, div3_const_smul' _ hB] at h0
  have hc : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- From `∇ · (ε E) = 0`, `∇ · E = -ε⁻¹ (∇ ε) · E`. -/
theorem inhom_maxwell_div_E_eq {ε : R3 → ℂ} {E : R3 → C3} {x : R3}
    (hε : DifferentiableAt ℝ ε x) (hεx : ε x ≠ 0)
    (hE : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E y i) x)
    (hdivD : div3 (fun y => ε y • E y) x = 0) :
    div3 E x = -(ε x)⁻¹ * cDot (grad3 ε x) (E x) := by
  rw [div3_smul hε hE] at hdivD
  have hmul : ε x * div3 E x = -cDot (grad3 ε x) (E x) := eq_neg_of_add_eq_zero_right hdivD
  calc div3 E x = (ε x)⁻¹ * (ε x * div3 E x) := by rw [← mul_assoc, inv_mul_cancel₀ hεx, one_mul]
    _ = -(ε x)⁻¹ * cDot (grad3 ε x) (E x) := by rw [hmul]; ring

/-- Eliminating `H` from inhomogeneous Maxwell gives `∇ × (μ⁻¹ ∇ × E) = k² ε E`. -/
theorem inhom_maxwell_curl_inv_mu_curl {k : ℝ} {ε μ : R3 → ℂ} {E H : R3 → C3} {x : R3}
    (hμne : ∀ y : R3, μ y ≠ 0)
    (hH : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H y i) x)
    (hfaraday : curl3 E = fun y => (Complex.I * (k : ℂ)) • (μ y • H y))
    (hampere : curl3 H x = (-(Complex.I * (k : ℂ))) • (ε x • E x)) :
    curl3 (fun y => (μ y)⁻¹ • curl3 E y) x = (k : ℂ) ^ 2 • (ε x • E x) := by
  have heq : (fun y => (μ y)⁻¹ • curl3 E y) = fun y => (Complex.I * (k : ℂ)) • H y := by
    ext y i
    simp only [hfaraday, PiLp.smul_apply, smul_eq_mul]
    have hμy := hμne y
    field_simp [hμy]
  rw [heq, curl3_const_smul' _ hH, hampere, smul_smul, ik_mul_neg_ik]

/-- **Exact inhomogeneous 3D vector Helmholtz PDE** for spatially varying `(ε, μ)`:
`Δ E + k² ε μ E + ∇ (ε⁻¹ (∇ ε) · E) + (μ⁻¹ ∇ μ) × (∇ × E) = 0`. -/
theorem inhom_maxwell_vectorHelmholtz_3D {k : ℝ} (hk : k ≠ 0) {ε μ : R3 → ℂ}
    {E H : R3 → C3} {x : R3}
    (hεd : ∀ y : R3, DifferentiableAt ℝ ε y) (hεne : ∀ y : R3, ε y ≠ 0)
    (hμd : DifferentiableAt ℝ μ x) (hμne : ∀ y : R3, μ y ≠ 0)
    (hE : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i))
    (hH : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => H y i))
    (hfaraday : curl3 E = fun y => (Complex.I * (k : ℂ)) • (μ y • H y))
    (hampere : curl3 H = fun y => (-(Complex.I * (k : ℂ))) • (ε y • E y)) :
    vecLaplacian3 E x + ((k : ℂ) ^ 2 * (ε x * μ x)) • E x +
        grad3 (fun y => (ε y)⁻¹ * cDot (grad3 ε y) (E y)) x +
        cross3 ((μ x)⁻¹ • grad3 μ x) (curl3 E x) = 0 := by
  have hcurlE_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => curl3 E y i) x := by
    have hfd : ∀ i j : Fin 3, DifferentiableAt ℝ (partDeriv3 j (fun y => E y i)) x := fun i j =>
      (((hE i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
        (differentiableAt_const (e3 j))
    intro i; fin_cases i
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  have hdivE_fun : div3 E = fun y => -((ε y)⁻¹ * cDot (grad3 ε y) (E y)) := by
    ext y
    have hEy : ∀ i : Fin 3, DifferentiableAt ℝ (fun z => E z i) y :=
      fun i => (hE i).differentiable (by norm_num) y
    have hDy : ∀ i : Fin 3, DifferentiableAt ℝ (fun z => (ε z • E z) i) y :=
      fun i => (hεd y).mul (hEy i)
    have hdD := inhom_maxwell_div_D_eq_zero hk hH hDy hampere
    rw [inhom_maxwell_div_E_eq (hεd y) (hεne y) hEy hdD]; ring
  have hgrad_neg : grad3 (div3 E) x = -grad3 (fun y => (ε y)⁻¹ * cDot (grad3 ε y) (E y)) x := by
    ext j
    change partDeriv3 j (div3 E) x = -partDeriv3 j (fun y => (ε y)⁻¹ * cDot (grad3 ε y) (E y)) x
    rw [hdivE_fun]; unfold partDeriv3; rw [fderiv_fun_neg]; simp
  have hgrad_inv : grad3 (fun y => (μ y)⁻¹) x = (-(μ x ^ 2)⁻¹) • grad3 μ x := by
    ext j
    exact partDeriv3_inv j hμd (hμne x)
  have hstep := inhom_maxwell_curl_inv_mu_curl hμne
    (fun i => (hH i).differentiable (by norm_num) x) hfaraday (congrFun hampere x)
  have hμinv_d : DifferentiableAt ℝ (fun y => (μ y)⁻¹) x := hμd.inv (hμne x)
  rw [curl3_smul hμinv_d hcurlE_d, hgrad_inv, curl3_curl3_eq_grad3_div3_sub_laplacian hE x,
      hgrad_neg] at hstep
  have hsmul := congrArg (fun v : C3 => μ x • v) hstep
  have hμx := hμne x
  ext i
  have hi := congrArg (fun v : C3 => v i) hsmul
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul, cross3_smul_left] at hi ⊢
  have hμ_inv1 : μ x * (μ x)⁻¹ = 1 := mul_inv_cancel₀ hμx
  have hμ_inv2 : μ x * -(μ x ^ 2)⁻¹ = -(μ x)⁻¹ := by field_simp [hμx]
  linear_combination -hi -
    (grad3 (fun y => (ε y)⁻¹ * cDot (grad3 ε y) (E y)) x i + vecLaplacian3 E x i) * hμ_inv1 +
    cross3 (grad3 μ x) (curl3 E x) i * hμ_inv2

end InhomogeneousMaxwellPDE3D

/-! ## Section 2: 3D box divergence theorem and Maxwell–Alessandrini / Stratton–Chu identity -/

section BoxDivergenceAndMaxwellAlessandrini3D

/-- Boundary outward normal flux `∫_{∂Q_L} F · ν dS` on the axis-aligned 3D cube `Q_L`. -/
def boxDivFlux3D (L : ℝ) (F : R3 → C3) : ℂ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L,
    (F (boxPoint e3 j (L / 2) y) j - F (boxPoint e3 j (-L / 2) y) j)

/-- **3D box divergence theorem** for `C¹` vector fields `F : ℝ³ → ℂ³` on `Q_L` (`L > 0`). -/
theorem box_divergence_theorem_3D {L : ℝ} (hL : 0 < L) {F : R3 → C3}
    (hF : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => F y i)) :
    ∫ x in boxSetND e3 L, div3 F x = boxDivFlux3D L F := by
  have hcont_j : ∀ j : Fin 3, Continuous (partDeriv3 j (fun y => F y j)) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      ((hF j).continuous_fderiv one_ne_zero)
  have hint_j : ∀ j : Fin 3, IntegrableOn (partDeriv3 j (fun y => F y j)) (boxSetND e3 L) volume :=
    fun j => integrableOn_boxSetND_of_continuous e3 L (hcont_j j)
  unfold div3 boxDivFlux3D
  rw [integral_finsetSum _ fun j _ => hint_j j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_boxSetND_eq_iterated e3 hL j (hcont_j j)]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s : ℝ => F (boxPoint e3 j s y) j)
        (partDeriv3 j (fun z => F z j) (boxPoint e3 j t y)) t := fun t _ => by
    have hd : HasFDerivAt (fun z => F z j) (fderiv ℝ (fun z => F z j) (boxPoint e3 j t y))
        (boxPoint e3 j t y) := ((hF j).differentiable one_ne_zero _).hasFDerivAt
    exact hd.comp_hasDerivAt t (hasDerivAt_boxPoint e3 j y t)
  have hbp : Continuous (fun t : ℝ => boxPoint e3 j t y) := by
    have hfun : (fun t : ℝ => boxPoint e3 j t y) = fun t => boxPoint e3 j 0 y + t • e3 j :=
      funext fun t => boxPoint_eq_add_smul e3 j t y
    rw [hfun]; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hcont_j j).comp hbp).intervalIntegrable _ _)

/-- **Pointwise Maxwell–Poynting divergence identity** between two media `(ε₁, μ₁)` and `(ε₂, μ₂)`.
-/
theorem maxwell_poynting_div_identity {k : ℝ} {ε₁ μ₁ ε₂ μ₂ : R3 → ℂ}
    {E₁ H₁ E₂ H₂ : R3 → C3} {x : R3}
    (hE₁ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E₁ y i) x)
    (hH₁ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H₁ y i) x)
    (hE₂ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => E₂ y i) x)
    (hH₂ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => H₂ y i) x)
    (hf₁ : curl3 E₁ x = (Complex.I * (k : ℂ)) • (μ₁ x • H₁ x))
    (ha₁ : curl3 H₁ x = (-(Complex.I * (k : ℂ))) • (ε₁ x • E₁ x))
    (hf₂ : curl3 E₂ x = (Complex.I * (k : ℂ)) • (μ₂ x • H₂ x))
    (ha₂ : curl3 H₂ x = (-(Complex.I * (k : ℂ))) • (ε₂ x • E₂ x)) :
    div3 (fun y => cross3 (E₁ y) (H₂ y) - cross3 (E₂ y) (H₁ y)) x =
      Complex.I * (k : ℂ) *
        ((μ₁ x - μ₂ x) * cDot (H₁ x) (H₂ x) + (ε₂ x - ε₁ x) * cDot (E₁ x) (E₂ x)) := by
  have hcr₁ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => cross3 (E₁ y) (H₂ y) i) x := by
    intro i; fin_cases i
    · exact ((hE₁ 1).mul (hH₂ 2)).sub ((hE₁ 2).mul (hH₂ 1))
    · exact ((hE₁ 2).mul (hH₂ 0)).sub ((hE₁ 0).mul (hH₂ 2))
    · exact ((hE₁ 0).mul (hH₂ 1)).sub ((hE₁ 1).mul (hH₂ 0))
  have hcr₂ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => cross3 (E₂ y) (H₁ y) i) x := by
    intro i; fin_cases i
    · exact ((hE₂ 1).mul (hH₁ 2)).sub ((hE₂ 2).mul (hH₁ 1))
    · exact ((hE₂ 2).mul (hH₁ 0)).sub ((hE₂ 0).mul (hH₁ 2))
    · exact ((hE₂ 0).mul (hH₁ 1)).sub ((hE₂ 1).mul (hH₁ 0))
  rw [div3_sub hcr₁ hcr₂, div3_cross3 hE₁ hH₂, div3_cross3 hE₂ hH₁, hf₁, ha₂, hf₂, ha₁]
  simp only [cDot_smul_right]
  rw [cDot_comm (H₂ x) (H₁ x), cDot_comm (E₂ x) (E₁ x)]
  ring

private theorem contDiff_cross3_c1 {E H : R3 → C3}
    (hE : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => E y i))
    (hH : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => H y i)) :
    ∀ i : Fin 3, ContDiff ℝ 1 (fun y => cross3 (E y) (H y) i) := by
  intro i; fin_cases i
  · exact ((hE 1).mul (hH 2)).sub ((hE 2).mul (hH 1))
  · exact ((hE 2).mul (hH 0)).sub ((hE 0).mul (hH 2))
  · exact ((hE 0).mul (hH 1)).sub ((hE 1).mul (hH 0))

/-- **3D box Maxwell–Alessandrini / Stratton–Chu integral identity:** relates the boundary
tangential Cauchy-data pairing on `∂Q_L` directly to the volume contrast pairing of `(ε, μ)`. -/
theorem box_maxwell_alessandrini_identity_3D {k L : ℝ} (hL : 0 < L)
    {ε₁ μ₁ ε₂ μ₂ : R3 → ℂ} {E₁ H₁ E₂ H₂ : R3 → C3}
    (hE₁ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₁ y i))
    (hH₁ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₁ y i))
    (hE₂ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₂ y i))
    (hH₂ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₂ y i))
    (hf₁ : ∀ x, curl3 E₁ x = (Complex.I * (k : ℂ)) • (μ₁ x • H₁ x))
    (ha₁ : ∀ x, curl3 H₁ x = (-(Complex.I * (k : ℂ))) • (ε₁ x • E₁ x))
    (hf₂ : ∀ x, curl3 E₂ x = (Complex.I * (k : ℂ)) • (μ₂ x • H₂ x))
    (ha₂ : ∀ x, curl3 H₂ x = (-(Complex.I * (k : ℂ))) • (ε₂ x • E₂ x)) :
    boxDivFlux3D L (fun y => cross3 (E₁ y) (H₂ y) - cross3 (E₂ y) (H₁ y)) =
      ∫ x in boxSetND e3 L,
        Complex.I * (k : ℂ) *
          ((μ₁ x - μ₂ x) * cDot (H₁ x) (H₂ x) + (ε₂ x - ε₁ x) * cDot (E₁ x) (E₂ x)) := by
  have hF : ∀ i : Fin 3,
      ContDiff ℝ 1 (fun y => (cross3 (E₁ y) (H₂ y) - cross3 (E₂ y) (H₁ y)) i) :=
    fun i => (contDiff_cross3_c1 hE₁ hH₂ i).sub (contDiff_cross3_c1 hE₂ hH₁ i)
  rw [← box_divergence_theorem_3D hL hF]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
  exact maxwell_poynting_div_identity
    (fun i => (hE₁ i).differentiable one_ne_zero x)
    (fun i => (hH₁ i).differentiable one_ne_zero x)
    (fun i => (hE₂ i).differentiable one_ne_zero x)
    (fun i => (hH₂ i).differentiable one_ne_zero x) (hf₁ x) (ha₁ x) (hf₂ x) (ha₂ x)

/-- **3D box Lorentz reciprocity:** for two solutions in the same medium `(ε, μ)`, the boundary
Stratton–Chu flux `∫_{∂Q_L} (E₁ × H₂ - E₂ × H₁) · ν dS` vanishes identically. -/
theorem box_maxwell_lorentz_reciprocity_3D {k L : ℝ} (hL : 0 < L)
    {ε μ : R3 → ℂ} {E₁ H₁ E₂ H₂ : R3 → C3}
    (hE₁ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₁ y i))
    (hH₁ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₁ y i))
    (hE₂ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₂ y i))
    (hH₂ : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₂ y i))
    (hf₁ : ∀ x, curl3 E₁ x = (Complex.I * (k : ℂ)) • (μ x • H₁ x))
    (ha₁ : ∀ x, curl3 H₁ x = (-(Complex.I * (k : ℂ))) • (ε x • E₁ x))
    (hf₂ : ∀ x, curl3 E₂ x = (Complex.I * (k : ℂ)) • (μ x • H₂ x))
    (ha₂ : ∀ x, curl3 H₂ x = (-(Complex.I * (k : ℂ))) • (ε x • E₂ x)) :
    boxDivFlux3D L (fun y => cross3 (E₁ y) (H₂ y) - cross3 (E₂ y) (H₁ y)) = 0 := by
  rw [box_maxwell_alessandrini_identity_3D hL hE₁ hH₁ hE₂ hH₂ hf₁ ha₁ hf₂ ha₂]
  simp

end BoxDivergenceAndMaxwellAlessandrini3D

/-! ## Section 3: Bistatic TE/TM `(ε, μ)` separation, Kerker conditions, and stability -/

section BistaticTETMSeparationEpsMu3D

/-- Born Maxwell electric far-field pattern for joint permittivity/permeability Fourier transforms
`(f_ε, f_μ)`:
`E_∞(ω, θ, p) = (k² / 4π) (f_ε(ζ) P_ω p - f_μ(ζ) ω × (θ × p))`, `ζ = (k / 2π) (ω - θ)`. -/
def bornMaxwellFarFieldE (k : ℝ) (f_ε f_μ : R3 → ℂ) (ω θ : R3) (p : C3) : C3 :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
    (f_ε ((k / (2 * Real.pi)) • (ω - θ)) • transverseProj ω p -
      f_μ ((k / (2 * Real.pi)) • (ω - θ)) • cross3 (ofReal3 ω) (cross3 (ofReal3 θ) p))

/-- **First Kerker condition (zero backscattering):** at `ω = -θ`, `f_ε = f_μ`, and transverse `p`,
the Born Maxwell electric far field vanishes identically. -/
theorem kerker_backscatter_vanishing_3D (k : ℝ) (f_ε f_μ : R3 → ℂ) {θ : R3} (hθ : ‖θ‖ = 1)
    {p : C3} (hp : cDot (ofReal3 θ) p = 0)
    (hker : f_ε ((k / (2 * Real.pi)) • (-θ - θ)) = f_μ ((k / (2 * Real.pi)) • (-θ - θ))) :
    bornMaxwellFarFieldE k f_ε f_μ (-θ) θ p = 0 := by
  have hneg : ofReal3 (-θ) = -ofReal3 θ := by ext i; simp [ofReal3]
  have hproj : transverseProj (-θ) p = p := by
    refine transverseProj_eq_self_of_orth ?_
    rw [hneg, show -ofReal3 θ = (-1 : ℂ) • ofReal3 θ by simp, cDot_smul_left, hp, mul_zero]
  have hcr : cross3 (ofReal3 (-θ)) (cross3 (ofReal3 θ) p) = p := by
    rw [hneg, show -ofReal3 θ = (-1 : ℂ) • ofReal3 θ by simp, cross3_smul_left,
        cross3_bac_cab, cDot_ofReal3_self, hθ, hp]
    ext i; simp
  unfold bornMaxwellFarFieldE
  rw [hproj, hcr, hker]
  ext i; simp

/-- **Second Kerker condition (zero forward scattering):** at `ω = θ`, `f_ε = -f_μ`, and
transverse `p`, the Born Maxwell electric far field vanishes identically. -/
theorem kerker_forward_vanishing_3D (k : ℝ) (f_ε f_μ : R3 → ℂ) {θ : R3} (hθ : ‖θ‖ = 1)
    {p : C3} (hp : cDot (ofReal3 θ) p = 0)
    (hker : f_ε ((k / (2 * Real.pi)) • (θ - θ)) = -f_μ ((k / (2 * Real.pi)) • (θ - θ))) :
    bornMaxwellFarFieldE k f_ε f_μ θ θ p = 0 := by
  have hproj : transverseProj θ p = p := transverseProj_eq_self_of_orth hp
  have hcr : cross3 (ofReal3 θ) (cross3 (ofReal3 θ) p) = -p := by
    rw [cross3_bac_cab, cDot_ofReal3_self, hθ, hp]; simp
  unfold bornMaxwellFarFieldE
  rw [hproj, hcr, hker]
  simp

/-- TE polarization detector: project `E` onto the scattering-plane normal `n`. -/
def teSignal (n : R3) (E : C3) : ℂ := cDot (ofReal3 n) E

/-- TM polarization detector: project `E` onto `ω × n`. -/
def tmSignal (ω n : R3) (E : C3) : ℂ := cDot (cross3 (ofReal3 ω) (ofReal3 n)) E

/-- Exact TE readout: `(k² / 4π) (f_ε(ζ) + ⟪ω, θ⟫ f_μ(ζ))`. -/
theorem teSignal_bornMaxwellFarFieldE (k : ℝ) (f_ε f_μ : R3 → ℂ) {ω θ n : R3}
    (hn : ‖n‖ = 1) (hnω : ⟪n, ω⟫ = 0) (hnθ : ⟪n, θ⟫ = 0) :
    teSignal n (bornMaxwellFarFieldE k f_ε f_μ ω θ (ofReal3 n)) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        (f_ε ((k / (2 * Real.pi)) • (ω - θ)) +
          ((⟪ω, θ⟫ : ℝ) : ℂ) * f_μ ((k / (2 * Real.pi)) • (ω - θ))) := by
  have hωn : cDot (ofReal3 ω) (ofReal3 n) = 0 := by
    rw [cDot_ofReal3_ofReal3, real_inner_comm, hnω]; simp
  have hproj : transverseProj ω (ofReal3 n) = ofReal3 n := transverseProj_eq_self_of_orth hωn
  have hnn : cDot (ofReal3 n) (ofReal3 n) = 1 := by rw [cDot_ofReal3_self, hn]; simp
  have hterm2 : cDot (ofReal3 n) (cross3 (ofReal3 ω) (cross3 (ofReal3 θ) (ofReal3 n))) =
      -((⟪ω, θ⟫ : ℝ) : ℂ) := by
    have hωn_r : ⟪ω, n⟫ = 0 := by rwa [real_inner_comm]
    rw [cross3_bac_cab, cDot_sub_right, cDot_smul_right, cDot_smul_right,
        cDot_ofReal3_ofReal3 ω n, hωn_r,
        cDot_ofReal3_ofReal3 ω θ, cDot_ofReal3_ofReal3 n θ, hnθ, hnn]
    simp
  unfold teSignal bornMaxwellFarFieldE
  rw [hproj, cDot_smul_right, cDot_sub_right, cDot_smul_right, cDot_smul_right, hnn, hterm2]
  ring

/-- Exact TM readout: `(k² / 4π) (⟪ω, θ⟫ f_ε(ζ) + f_μ(ζ))`. -/
theorem tmSignal_bornMaxwellFarFieldE (k : ℝ) (f_ε f_μ : R3 → ℂ) {ω θ n : R3}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hn : ‖n‖ = 1) (hnω : ⟪n, ω⟫ = 0) (hnθ : ⟪n, θ⟫ = 0) :
    tmSignal ω n (bornMaxwellFarFieldE k f_ε f_μ ω θ (cross3 (ofReal3 θ) (ofReal3 n))) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        (((⟪ω, θ⟫ : ℝ) : ℂ) * f_ε ((k / (2 * Real.pi)) • (ω - θ)) +
          f_μ ((k / (2 * Real.pi)) • (ω - θ))) := by
  have hθn : cDot (ofReal3 θ) (ofReal3 n) = 0 := by
    rw [cDot_ofReal3_ofReal3, real_inner_comm, hnθ]; simp
  have hωn : cDot (ofReal3 ω) (ofReal3 n) = 0 := by
    rw [cDot_ofReal3_ofReal3, real_inner_comm, hnω]; simp
  have hnθc : cDot (ofReal3 n) (ofReal3 θ) = 0 := by
    rw [cDot_ofReal3_ofReal3, hnθ]; simp
  have hnωc : cDot (ofReal3 n) (ofReal3 ω) = 0 := by
    rw [cDot_ofReal3_ofReal3, hnω]; simp
  have hnn : cDot (ofReal3 n) (ofReal3 n) = 1 := by rw [cDot_ofReal3_self, hn]; simp
  have hωω : cDot (ofReal3 ω) (ofReal3 ω) = 1 := by rw [cDot_ofReal3_self, hω]; simp
  have hθθ : cDot (ofReal3 θ) (ofReal3 θ) = 1 := by rw [cDot_ofReal3_self, hθ]; simp
  have hcross1 : cDot (cross3 (ofReal3 ω) (ofReal3 n))
      (transverseProj ω (cross3 (ofReal3 θ) (ofReal3 n))) = ((⟪ω, θ⟫ : ℝ) : ℂ) := by
    rw [transverseProj_apply, cDot_sub_right, cDot_smul_right,
        cDot_comm (cross3 (ofReal3 ω) (ofReal3 n)) (ofReal3 ω),
        cDot_cross3_left (ofReal3 ω) (ofReal3 n), mul_zero, sub_zero]
    rw [cDot_comm, cDot_cross3_swap, cross3_bac_cab, cDot_sub_right, cDot_smul_right,
        cDot_smul_right, cDot_ofReal3_ofReal3 ω θ, hnn, hnθc]
    simp
  have hcross2 : cDot (cross3 (ofReal3 ω) (ofReal3 n))
      (cross3 (ofReal3 ω) (cross3 (ofReal3 θ) (cross3 (ofReal3 θ) (ofReal3 n)))) = -1 := by
    have hθcr : cross3 (ofReal3 θ) (cross3 (ofReal3 θ) (ofReal3 n)) = -ofReal3 n := by
      rw [cross3_bac_cab, hθn, hθθ]; ext i; simp
    have hneg_cr : cross3 (ofReal3 ω) (-ofReal3 n) = -cross3 (ofReal3 ω) (ofReal3 n) := by
      rw [show -ofReal3 n = (-1 : ℂ) • ofReal3 n by simp, cross3_smul_right]; ext i; simp
    have hself : cDot (cross3 (ofReal3 ω) (ofReal3 n)) (cross3 (ofReal3 ω) (ofReal3 n)) = 1 := by
      have hωn_r : ⟪ω, n⟫ = 0 := by rwa [real_inner_comm]
      rw [cDot_cross3_swap, cross3_bac_cab, cDot_sub_right, cDot_smul_right, cDot_smul_right,
          hnn, cDot_ofReal3_ofReal3 ω n, hωn_r, hωω, hnωc]
      simp
    rw [hθcr, hneg_cr, show -cross3 (ofReal3 ω) (ofReal3 n) =
        (-1 : ℂ) • cross3 (ofReal3 ω) (ofReal3 n) by simp, cDot_smul_right, hself]
    ring
  unfold tmSignal bornMaxwellFarFieldE
  rw [cDot_smul_right, cDot_sub_right, cDot_smul_right, cDot_smul_right, hcross1, hcross2]
  ring

/-- Algebraic TE/TM extractor for the permittivity Fourier coefficient `f_ε(ζ)`. -/
def extractEpsFourier (k c : ℝ) (sTE sTM : ℂ) : ℂ :=
  ((4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) : ℝ) : ℂ) * (sTE - (c : ℂ) * sTM)

/-- Algebraic TE/TM extractor for the permeability Fourier coefficient `f_μ(ζ)`. -/
def extractMuFourier (k c : ℝ) (sTE sTM : ℂ) : ℂ :=
  ((4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) : ℝ) : ℂ) * (sTM - (c : ℂ) * sTE)

theorem extractEpsFourier_exact {k c : ℝ} (hk : k ≠ 0) (hc : |c| < 1) (f_ε f_μ : ℂ) :
    extractEpsFourier k c
        (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * (f_ε + (c : ℂ) * f_μ))
        (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ((c : ℂ) * f_ε + f_μ)) = f_ε := by
  have h1c : 1 - c ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hc]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1cc : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1c
  unfold extractEpsFourier
  push_cast
  field_simp [hkc, hπc, h1cc]
  ring

theorem extractMuFourier_exact {k c : ℝ} (hk : k ≠ 0) (hc : |c| < 1) (f_ε f_μ : ℂ) :
    extractMuFourier k c
        (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * (f_ε + (c : ℂ) * f_μ))
        (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ((c : ℂ) * f_ε + f_μ)) = f_μ := by
  have h1c : 1 - c ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hc]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1cc : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1c
  unfold extractMuFourier
  push_cast
  field_simp [hkc, hπc, h1cc]
  ring

/-- Sharp TE/TM noise amplification for `ε`: `4π / (k² (1 - |c|)) · δ`. -/
theorem norm_extractEpsFourier_sub_le {k c δ : ℝ} (hk : 0 < k) (hc : |c| < 1) (_hδ : 0 ≤ δ)
    {sTE₁ sTE₂ sTM₁ sTM₂ : ℂ} (hTE : ‖sTE₁ - sTE₂‖ ≤ δ) (hTM : ‖sTM₁ - sTM₂‖ ≤ δ) :
    ‖extractEpsFourier k c sTE₁ sTM₁ - extractEpsFourier k c sTE₂ sTM₂‖ ≤
      4 * Real.pi / (k ^ 2 * (1 - |c|)) * δ := by
  have hπ := Real.pi_pos
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.mp hc]
  have h1ac : 0 < 1 - |c| := by linarith
  have hfac : 0 < 4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) := by positivity
  have hdiff : extractEpsFourier k c sTE₁ sTM₁ - extractEpsFourier k c sTE₂ sTM₂ =
      ((4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) : ℝ) : ℂ) *
        ((sTE₁ - sTE₂) - (c : ℂ) * (sTM₁ - sTM₂)) := by
    unfold extractEpsFourier; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac.le]
  have hlin : ‖(sTE₁ - sTE₂) - (c : ℂ) * (sTM₁ - sTM₂)‖ ≤ (1 + |c|) * δ := by
    calc ‖(sTE₁ - sTE₂) - (c : ℂ) * (sTM₁ - sTM₂)‖
        ≤ ‖sTE₁ - sTE₂‖ + ‖(c : ℂ) * (sTM₁ - sTM₂)‖ := norm_sub_le _ _
      _ = ‖sTE₁ - sTE₂‖ + |c| * ‖sTM₁ - sTM₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ δ + |c| * δ := by gcongr
      _ = (1 + |c|) * δ := by ring
  calc 4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) * ‖(sTE₁ - sTE₂) - (c : ℂ) * (sTM₁ - sTM₂)‖
      ≤ 4 * Real.pi / (k ^ 2 * (1 - c ^ 2)) * ((1 + |c|) * δ) := by gcongr
    _ = 4 * Real.pi / (k ^ 2 * (1 - |c|)) * δ := by
        have hsq : 1 - c ^ 2 = (1 - |c|) * (1 + |c|) := by rw [← sq_abs c]; ring
        have hp : 0 < 1 + |c| := by positivity
        rw [hsq]; field_simp [hk.ne', h1ac.ne', hp.ne']

/-- Sharp TE/TM noise amplification for `μ`: `4π / (k² (1 - |c|)) · δ`. -/
theorem norm_extractMuFourier_sub_le {k c δ : ℝ} (hk : 0 < k) (hc : |c| < 1) (hδ : 0 ≤ δ)
    {sTE₁ sTE₂ sTM₁ sTM₂ : ℂ} (hTE : ‖sTE₁ - sTE₂‖ ≤ δ) (hTM : ‖sTM₁ - sTM₂‖ ≤ δ) :
    ‖extractMuFourier k c sTE₁ sTM₁ - extractMuFourier k c sTE₂ sTM₂‖ ≤
      4 * Real.pi / (k ^ 2 * (1 - |c|)) * δ := by
  have heq1 : extractMuFourier k c sTE₁ sTM₁ = extractEpsFourier k c sTM₁ sTE₁ := rfl
  have heq2 : extractMuFourier k c sTE₂ sTM₂ = extractEpsFourier k c sTM₂ sTE₂ := rfl
  rw [heq1, heq2]
  exact norm_extractEpsFourier_sub_le hk hc hδ hTM hTE

/-- On orthogonal unit caps of radius `ε`, `|⟪ω, θ⟫| < 2 ε`. -/
theorem abs_inner_lt_of_orthCaps {p₁ p₂ ω θ : R3} (hp₁ : ‖p₁‖ = 1) (_hp₂ : ‖p₂‖ = 1)
    (horth : ⟪p₁, p₂⟫ = 0) {ε : ℝ} (_hε : 0 < ε) (hω : ω ∈ unitCap3D p₁ ε)
    (hθ : θ ∈ unitCap3D p₂ ε) : |⟪ω, θ⟫| < 2 * ε := by
  have hdecomp : ⟪ω, θ⟫ = ⟪ω - p₁, θ⟫ + ⟪p₁, θ - p₂⟫ + ⟪p₁, p₂⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hdecomp, horth, add_zero]
  have h1 : |⟪ω - p₁, θ⟫| ≤ ‖ω - p₁‖ * ‖θ‖ := abs_real_inner_le_norm _ _
  have h2 : |⟪p₁, θ - p₂⟫| ≤ ‖p₁‖ * ‖θ - p₂‖ := abs_real_inner_le_norm _ _
  have hd1 : ‖ω - p₁‖ < ε := by rw [← dist_eq_norm]; exact hω.2
  have hd2 : ‖θ - p₂‖ < ε := by rw [← dist_eq_norm]; exact hθ.2
  rw [hθ.1, mul_one] at h1
  rw [hp₁, one_mul] at h2
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Joint `(ε, μ)` orthogonal-cap Born–Fourier stability (3D):** pointwise separation on the
inscribed ball `B = ball ((k / 2π) (p₁ - p₂)) ((k / 2π) (ε / 4))` with noise factor
`4π / (k² (1 - 2ε)) · δ` and `L²` band-tail stability `√(ε³ / (24 k)) / (1 - 2ε) · δ`. -/
theorem joint_epsMu_orthCaps_born_stability_3D {k ε δ τ_ε τ_μ : ℝ} (hk : 0 < k)
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (horth : ⟪p₁, p₂⟫ = 0)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hδ : 0 ≤ δ) (_hτε : 0 ≤ τ_ε) (_hτμ : 0 ≤ τ_μ)
    (f_ε₁ f_μ₁ f_ε₂ f_μ₂ : R3 → ℂ)
    (hdata : ∀ ω ∈ unitCap3D p₁ ε, ∀ θ ∈ unitCap3D p₂ ε,
      ∃ n : R3, ‖n‖ = 1 ∧ ⟪n, ω⟫ = 0 ∧ ⟪n, θ⟫ = 0 ∧
        ‖teSignal n (bornMaxwellFarFieldE k f_ε₁ f_μ₁ ω θ (ofReal3 n)) -
          teSignal n (bornMaxwellFarFieldE k f_ε₂ f_μ₂ ω θ (ofReal3 n))‖ ≤ δ ∧
        ‖tmSignal ω n (bornMaxwellFarFieldE k f_ε₁ f_μ₁ ω θ
            (cross3 (ofReal3 θ) (ofReal3 n))) -
          tmSignal ω n (bornMaxwellFarFieldE k f_ε₂ f_μ₂ ω θ
            (cross3 (ofReal3 θ) (ofReal3 n)))‖ ≤ δ)
    (hBε_int : IntegrableOn (fun ζ : R3 => ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2)
      (ball ((k / (2 * Real.pi)) • (p₁ - p₂)) ((k / (2 * Real.pi)) * (ε / 4))) volume)
    (hBμ_int : IntegrableOn (fun ζ : R3 => ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2)
      (ball ((k / (2 * Real.pi)) • (p₁ - p₂)) ((k / (2 * Real.pi)) * (ε / 4))) volume)
    (hε_int : Integrable (fun ζ : R3 => ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2) volume)
    (hμ_int : Integrable (fun ζ : R3 => ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2) volume)
    (htail_ε : ∫ ζ in (ball ((k / (2 * Real.pi)) • (p₁ - p₂))
      ((k / (2 * Real.pi)) * (ε / 4)))ᶜ, ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2 ≤ τ_ε ^ 2)
    (htail_μ : ∫ ζ in (ball ((k / (2 * Real.pi)) • (p₁ - p₂))
      ((k / (2 * Real.pi)) * (ε / 4)))ᶜ, ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2 ≤ τ_μ ^ 2) :
    let E := 4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ
    Real.sqrt (∫ ζ : R3, ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2) ≤
      Real.sqrt ((Real.sqrt (ε ^ 3 / (24 * k)) / (1 - 2 * ε) * δ) ^ 2 + τ_ε ^ 2) ∧
    Real.sqrt (∫ ζ : R3, ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2) ≤
      Real.sqrt ((Real.sqrt (ε ^ 3 / (24 * k)) / (1 - 2 * ε) * δ) ^ 2 + τ_μ ^ 2) ∧
    (∀ ζ ∈ ball ((k / (2 * Real.pi)) • (p₁ - p₂)) ((k / (2 * Real.pi)) * (ε / 4)),
      ‖f_ε₁ ζ - f_ε₂ ζ‖ ≤ E ∧ ‖f_μ₁ ζ - f_μ₂ ζ‖ ≤ E) := by
  set B := ball ((k / (2 * Real.pi)) • (p₁ - p₂)) ((k / (2 * Real.pi)) * (ε / 4))
  have hπ := Real.pi_pos
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hBsub := ball_subset_ewaldWedge3D_orthCaps hp₁ hp₂ horth hk hε0 (by linarith : ε ≤ 1)
  have hpw : ∀ ζ ∈ B,
      ‖f_ε₁ ζ - f_ε₂ ζ‖ ≤ 4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ ∧
      ‖f_μ₁ ζ - f_μ₂ ζ‖ ≤ 4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ := by
    intro ζ hζ
    obtain ⟨ω, hω, θ, hθ, rfl⟩ := hBsub hζ
    obtain ⟨n, hn, hnω, hnθ, hTE, hTM⟩ := hdata ω hω θ hθ
    have hcab : |⟪ω, θ⟫| < 2 * ε := abs_inner_lt_of_orthCaps hp₁ hp₂ horth hε0 hω hθ
    have hc1 : |⟪ω, θ⟫| < 1 := by linarith
    have hmono : 4 * Real.pi / (k ^ 2 * (1 - |⟪ω, θ⟫|)) * δ ≤
        4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ := by
      have h1a : 0 < 1 - |⟪ω, θ⟫| := by linarith
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hδ
    have he1 := teSignal_bornMaxwellFarFieldE k f_ε₁ f_μ₁ hn hnω hnθ
    have he2 := teSignal_bornMaxwellFarFieldE k f_ε₂ f_μ₂ hn hnω hnθ
    have hm1 := tmSignal_bornMaxwellFarFieldE k f_ε₁ f_μ₁ hω.1 hθ.1 hn hnω hnθ
    have hm2 := tmSignal_bornMaxwellFarFieldE k f_ε₂ f_μ₂ hω.1 hθ.1 hn hnω hnθ
    refine ⟨?_, ?_⟩
    · have hrec₁ := extractEpsFourier_exact hk.ne' hc1
        (f_ε₁ ((k / (2 * Real.pi)) • (ω - θ))) (f_μ₁ ((k / (2 * Real.pi)) • (ω - θ)))
      have hrec₂ := extractEpsFourier_exact hk.ne' hc1
        (f_ε₂ ((k / (2 * Real.pi)) • (ω - θ))) (f_μ₂ ((k / (2 * Real.pi)) • (ω - θ)))
      rw [← he1, ← hm1] at hrec₁; rw [← he2, ← hm2] at hrec₂
      rw [← hrec₁, ← hrec₂]
      exact (norm_extractEpsFourier_sub_le hk hc1 hδ hTE hTM).trans hmono
    · have hrec₁ := extractMuFourier_exact hk.ne' hc1
        (f_ε₁ ((k / (2 * Real.pi)) • (ω - θ))) (f_μ₁ ((k / (2 * Real.pi)) • (ω - θ)))
      have hrec₂ := extractMuFourier_exact hk.ne' hc1
        (f_ε₂ ((k / (2 * Real.pi)) • (ω - θ))) (f_μ₂ ((k / (2 * Real.pi)) • (ω - θ)))
      rw [← he1, ← hm1] at hrec₁; rw [← he2, ← hm2] at hrec₂
      rw [← hrec₁, ← hrec₂]
      exact (norm_extractMuFourier_sub_le hk hc1 hδ hTE hTM).trans hmono
  have hvol_eq : (volume B).toReal * (4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) ^ 2 =
      (Real.sqrt (ε ^ 3 / (24 * k)) / (1 - 2 * ε) * δ) ^ 2 := by
    rw [show (Real.sqrt (ε ^ 3 / (24 * k)) / (1 - 2 * ε) * δ) ^ 2 =
        (ε ^ 3 / (24 * k)) / (1 - 2 * ε) ^ 2 * δ ^ 2 by
          rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]]
    rw [volume_ball_R3 _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    field_simp [hπ.ne', hk.ne', h12ε.ne']
    ring
  have hbound_of : ∀ (g : R3 → ℂ) (τ : ℝ), Integrable (fun ζ => ‖g ζ‖ ^ 2) volume →
      IntegrableOn (fun ζ => ‖g ζ‖ ^ 2) B volume →
      (∀ ζ ∈ B, ‖g ζ‖ ≤ 4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) →
      ∫ ζ in Bᶜ, ‖g ζ‖ ^ 2 ≤ τ ^ 2 →
      Real.sqrt (∫ ζ : R3, ‖g ζ‖ ^ 2) ≤
        Real.sqrt ((Real.sqrt (ε ^ 3 / (24 * k)) / (1 - 2 * ε) * δ) ^ 2 + τ ^ 2) := by
    intro g τ hgi hBg hgp hgt
    have hsp : ∫ ζ : R3, ‖g ζ‖ ^ 2 = (∫ ζ in B, ‖g ζ‖ ^ 2) + (∫ ζ in Bᶜ, ‖g ζ‖ ^ 2) :=
      (integral_add_compl measurableSet_ball hgi).symm
    have hB_le : ∫ ζ in B, ‖g ζ‖ ^ 2 ≤
        (volume B).toReal * (4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) ^ 2 := by
      have hc_int : IntegrableOn
          (fun _ : R3 => (4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) ^ 2) B volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      calc ∫ ζ in B, ‖g ζ‖ ^ 2
          ≤ ∫ _ζ in B, (4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) ^ 2 :=
            setIntegral_mono_on hBg hc_int measurableSet_ball fun ζ hζ =>
              pow_le_pow_left₀ (norm_nonneg _) (hgp ζ hζ) 2
        _ = (volume B).toReal * (4 * Real.pi / (k ^ 2 * (1 - 2 * ε)) * δ) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
    refine Real.sqrt_le_sqrt ?_
    rw [hsp, ← hvol_eq]; linarith
  exact ⟨hbound_of (fun ζ => f_ε₁ ζ - f_ε₂ ζ) τ_ε hε_int hBε_int (fun ζ h => (hpw ζ h).1) htail_ε,
    hbound_of (fun ζ => f_μ₁ ζ - f_μ₂ ζ) τ_μ hμ_int hBμ_int (fun ζ h => (hpw ζ h).2) htail_μ,
    hpw⟩

private theorem split_shell_sobolev_L2_bound {r₀ K_max α S_H M_F E : ℝ}
    (hr₀ : 0 < r₀) (hrK : r₀ ≤ K_max) (hα : 0 < α) (g : R3 → ℂ)
    (hg : Integrable (fun ζ : R3 => ‖g ζ‖ ^ 2) volume)
    (hgs : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2 ≤ S_H ^ 2)
    (hgf : ∀ ζ ∈ ball (0 : R3) r₀, ‖g ζ‖ ≤ M_F)
    (hgshell : ∀ ζ : R3, r₀ ≤ ‖ζ‖ → ‖ζ‖ ≤ K_max → ‖g ζ‖ ≤ E) :
    ∫ ζ : R3, ‖g ζ‖ ^ 2 ≤
      4 * Real.pi / 3 * r₀ ^ 3 * M_F ^ 2 +
        4 * Real.pi / 3 * K_max ^ 3 * E ^ 2 +
        K_max ^ (-(2 * α)) * S_H ^ 2 := by
  have hKpos : 0 < K_max := hr₀.trans_le hrK
  set B₀ := ball (0 : R3) r₀
  set BK := closedBall (0 : R3) K_max
  have hsp1 : ∫ ζ : R3, ‖g ζ‖ ^ 2 = (∫ ζ in BK, ‖g ζ‖ ^ 2) + (∫ ζ in BKᶜ, ‖g ζ‖ ^ 2) :=
    (integral_add_compl measurableSet_closedBall hg).symm
  have hBsub : B₀ ⊆ BK := ball_subset_closedBall.trans (closedBall_subset_closedBall hrK)
  have hBK_eq : BK = B₀ ∪ (BK \ B₀) := (Set.union_sdiff_cancel hBsub).symm
  have hsp2 : ∫ ζ in BK, ‖g ζ‖ ^ 2 = (∫ ζ in B₀, ‖g ζ‖ ^ 2) + (∫ ζ in BK \ B₀, ‖g ζ‖ ^ 2) := by
    conv_lhs => rw [hBK_eq]
    exact setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_ball) hg.integrableOn hg.integrableOn
  have hb0 : ∫ ζ in B₀, ‖g ζ‖ ^ 2 ≤ 4 * Real.pi / 3 * r₀ ^ 3 * M_F ^ 2 := by
    calc ∫ ζ in B₀, ‖g ζ‖ ^ 2
        ≤ ∫ _ζ in B₀, M_F ^ 2 :=
          setIntegral_mono_on hg.integrableOn (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun ζ hζ => pow_le_pow_left₀ (norm_nonneg _) (hgf ζ hζ) 2
      _ = 4 * Real.pi / 3 * r₀ ^ 3 * M_F ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_R3 0 hr₀.le,
              ENNReal.toReal_ofReal (by positivity)]
  have hsh : ∫ ζ in BK \ B₀, ‖g ζ‖ ^ 2 ≤ 4 * Real.pi / 3 * K_max ^ 3 * E ^ 2 := by
    have hfin : volume (BK \ B₀) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    calc ∫ ζ in BK \ B₀, ‖g ζ‖ ^ 2
        ≤ ∫ _ζ in BK \ B₀, E ^ 2 :=
          setIntegral_mono_on hg.integrableOn (integrableOn_const (hs := hfin))
            (measurableSet_closedBall.diff measurableSet_ball) fun ζ hζ =>
            pow_le_pow_left₀ (norm_nonneg _)
              (hgshell ζ (not_lt.mp (by simpa [B₀, mem_ball, dist_zero_right] using hζ.2))
                (by simpa [BK, mem_closedBall, dist_zero_right] using hζ.1)) 2
      _ = (volume (BK \ B₀)).toReal * E ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (volume BK).toReal * E ^ 2 :=
          mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))
            (sq_nonneg _)
      _ = 4 * Real.pi / 3 * K_max ^ 3 * E ^ 2 := by
          rw [volume_closedBall_R3 0 hKpos.le, ENNReal.toReal_ofReal (by positivity)]
  have hhi : ∫ ζ in BKᶜ, ‖g ζ‖ ^ 2 ≤ K_max ^ (-(2 * α)) * S_H ^ 2 := by
    have hpw : ∀ ζ ∈ BKᶜ, ‖g ζ‖ ^ 2 ≤ K_max ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2) := by
      intro ζ hζ
      have hgt : K_max < ‖ζ‖ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right] at hζ; linarith
      have hmul : 1 ≤ K_max ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α) := by
        rw [Real.rpow_neg hKpos.le]
        exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hKpos _)).mpr
          (Real.rpow_le_rpow hKpos.le hgt.le (by positivity))
      nlinarith [sq_nonneg ‖g ζ‖]
    calc ∫ ζ in BKᶜ, ‖g ζ‖ ^ 2
        ≤ ∫ ζ in BKᶜ, K_max ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2) :=
          setIntegral_mono_on hg.integrableOn (hgs.const_mul _).integrableOn
            measurableSet_closedBall.compl hpw
      _ = K_max ^ (-(2 * α)) * ∫ ζ in BKᶜ, ‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2 := integral_const_mul _ _
      _ ≤ K_max ^ (-(2 * α)) * ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖g ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hgs (Eventually.of_forall fun _ =>
              mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))
            (Real.rpow_nonneg hKpos.le _)
      _ ≤ K_max ^ (-(2 * α)) * S_H ^ 2 :=
          mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hKpos.le _)
  linarith

/-- **Full-aperture non-collinear bistatic shell joint `(ε, μ)` Born–Sobolev stability (3D):**
for `0 < r₀ ≤ K_max < k / π`, every frequency `ζ` in the shell `r₀ ≤ ‖ζ‖ ≤ K_max` is explicitly
realized via `cgoFrame ζ` with `|⟪ω, θ⟫| ≤ c₀ < 1`, yielding simultaneous `L²` stability for both
`ε` and `μ` modulo only the tiny forward Kerker blind spot `ball 0 r₀`. -/
theorem joint_epsMu_fullAperture_born_sobolev_3D {k r₀ K_max α S_H M_F δ : ℝ}
    (hk : 0 < k) (hr₀ : 0 < r₀) (hrK : r₀ ≤ K_max) (hKk : K_max < k / Real.pi)
    (hα : 0 < α) (_hSH : 0 ≤ S_H) (_hMF : 0 ≤ M_F) (hδ : 0 ≤ δ)
    (f_ε₁ f_μ₁ f_ε₂ f_μ₂ : R3 → ℂ)
    (hdata : ∀ ω θ n : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖n‖ = 1 → ⟪n, ω⟫ = 0 → ⟪n, θ⟫ = 0 →
      ‖teSignal n (bornMaxwellFarFieldE k f_ε₁ f_μ₁ ω θ (ofReal3 n)) -
        teSignal n (bornMaxwellFarFieldE k f_ε₂ f_μ₂ ω θ (ofReal3 n))‖ ≤ δ ∧
      ‖tmSignal ω n (bornMaxwellFarFieldE k f_ε₁ f_μ₁ ω θ
          (cross3 (ofReal3 θ) (ofReal3 n))) -
        tmSignal ω n (bornMaxwellFarFieldE k f_ε₂ f_μ₂ ω θ
          (cross3 (ofReal3 θ) (ofReal3 n)))‖ ≤ δ)
    (hε_int : Integrable (fun ζ : R3 => ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2) volume)
    (hμ_int : Integrable (fun ζ : R3 => ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2) volume)
    (hε_sob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2) volume)
    (hμ_sob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2) volume)
    (hε_sob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2 ≤ S_H ^ 2)
    (hμ_sob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2 ≤ S_H ^ 2)
    (hε_fwd : ∀ ζ ∈ ball (0 : R3) r₀, ‖f_ε₁ ζ - f_ε₂ ζ‖ ≤ M_F)
    (hμ_fwd : ∀ ζ ∈ ball (0 : R3) r₀, ‖f_μ₁ ζ - f_μ₂ ζ‖ ≤ M_F) :
    let c₀ := max (1 - 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2)
      (2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 - 1)
    0 ≤ c₀ ∧ c₀ < 1 ∧
    ∫ ζ : R3, ‖f_ε₁ ζ - f_ε₂ ζ‖ ^ 2 ≤
      4 * Real.pi / 3 * r₀ ^ 3 * M_F ^ 2 +
        4 * Real.pi / 3 * K_max ^ 3 * (4 * Real.pi / (k ^ 2 * (1 - c₀)) * δ) ^ 2 +
        K_max ^ (-(2 * α)) * S_H ^ 2 ∧
    ∫ ζ : R3, ‖f_μ₁ ζ - f_μ₂ ζ‖ ^ 2 ≤
      4 * Real.pi / 3 * r₀ ^ 3 * M_F ^ 2 +
        4 * Real.pi / 3 * K_max ^ 3 * (4 * Real.pi / (k ^ 2 * (1 - c₀)) * δ) ^ 2 +
        K_max ^ (-(2 * α)) * S_H ^ 2 := by
  have hπ := Real.pi_pos
  have hKpos : 0 < K_max := hr₀.trans_le hrK
  set c₀ := max (1 - 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2)
    (2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 - 1) with hc₀def
  have hc₀_lt : c₀ < 1 := by
    refine max_lt ?_ ?_
    · have : 0 < 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2 := by positivity
      linarith
    · have hKπ : Real.pi * K_max < k := by rw [mul_comm]; exact (lt_div_iff₀ hπ).mp hKk
      have hsq : Real.pi ^ 2 * K_max ^ 2 < k ^ 2 := by nlinarith [mul_pos hπ hKpos]
      have : 2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hc₀_nn : 0 ≤ c₀ := by
    have h1 : 1 - 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2 ≤ c₀ := le_max_left _ _
    have h2 : 2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 - 1 ≤ c₀ := le_max_right _ _
    have hle : r₀ ^ 2 ≤ K_max ^ 2 := pow_le_pow_left₀ hr₀.le hrK 2
    have hmono : 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2 ≤ 2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 := by
      gcongr
    linarith
  have h1c₀ : 0 < 1 - c₀ := by linarith
  have hpw_shell : ∀ ζ : R3, r₀ ≤ ‖ζ‖ → ‖ζ‖ ≤ K_max →
      ‖f_ε₁ ζ - f_ε₂ ζ‖ ≤ 4 * Real.pi / (k ^ 2 * (1 - c₀)) * δ ∧
      ‖f_μ₁ ζ - f_μ₂ ζ‖ ≤ 4 * Real.pi / (k ^ 2 * (1 - c₀)) * δ := by
    intro ζ hζlo hζhi
    set u : R3 := (2 * Real.pi / k) • ζ
    have hunorm : ‖u‖ = 2 * Real.pi / k * ‖ζ‖ := by
      simp [u, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi / k)]
    have hu_sq : ‖u‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 / k ^ 2 := by rw [hunorm]; ring
    have hu_lt : ‖u‖ ^ 2 / 4 < 1 := by
      have hKπ : Real.pi * K_max < k := by rw [mul_comm]; exact (lt_div_iff₀ hπ).mp hKk
      have hζsq : ‖ζ‖ ^ 2 ≤ K_max ^ 2 := pow_le_pow_left₀ (by linarith) hζhi 2
      have hπζ : Real.pi ^ 2 * ‖ζ‖ ^ 2 ≤ Real.pi ^ 2 * K_max ^ 2 :=
        mul_le_mul_of_nonneg_left hζsq (sq_nonneg _)
      have hrew : ‖u‖ ^ 2 / 4 = Real.pi ^ 2 * ‖ζ‖ ^ 2 / k ^ 2 := by rw [hu_sq]; ring
      rw [hrew, div_lt_one (by positivity)]
      nlinarith [mul_pos hπ hKpos]
    set t : ℝ := Real.sqrt (1 - ‖u‖ ^ 2 / 4)
    set e₁ : R3 := cgoFrame ζ 1
    set n : R3 := cgoFrame ζ 2
    set ω : R3 := (1 / 2 : ℝ) • u + t • e₁
    set θ : R3 := (-(1 / 2 : ℝ)) • u + t • e₁
    have he₁ : ‖e₁‖ = 1 := (cgoFrame ζ).orthonormal.1 1
    have hn : ‖n‖ = 1 := (cgoFrame ζ).orthonormal.1 2
    have h12 : ⟪e₁, n⟫ = 0 := (cgoFrame ζ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
    have hu1 : ⟪u, e₁⟫ = 0 := by
      rw [real_inner_smul_left, cgoFrame_inner_one, mul_zero]
    have hun : ⟪u, n⟫ = 0 := by
      rw [real_inner_smul_left, cgoFrame_inner_two, mul_zero]
    have hω_norm : ‖ω‖ = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by
        rw [show ω = (1 / 2 : ℝ) • u + t • e₁ from rfl, norm_add_sq_real,
            norm_smul (1 / 2 : ℝ) u, norm_smul t e₁, Real.norm_eq_abs, Real.norm_eq_abs, he₁,
            mul_one, real_inner_smul_left, real_inner_smul_right, hu1, mul_zero, mul_zero, mul_zero,
            add_zero, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
        ring
      nlinarith [norm_nonneg ω]
    have hθ_norm : ‖θ‖ = 1 := by
      have hsq : ‖θ‖ ^ 2 = 1 := by
        rw [show θ = (-(1 / 2 : ℝ)) • u + t • e₁ from rfl, norm_add_sq_real,
            norm_smul (-(1 / 2 : ℝ)) u, norm_smul t e₁, Real.norm_eq_abs, Real.norm_eq_abs, he₁,
            mul_one, real_inner_smul_left, real_inner_smul_right, hu1, mul_zero, mul_zero, mul_zero,
            add_zero, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
        ring
      nlinarith [norm_nonneg θ]
    have hnω : ⟪n, ω⟫ = 0 := by
      rw [real_inner_comm, show ω = (1 / 2 : ℝ) • u + t • e₁ from rfl,
          inner_add_left, real_inner_smul_left u n (1 / 2 : ℝ),
          real_inner_smul_left e₁ n t, hun, h12]
      ring
    have hnθ : ⟪n, θ⟫ = 0 := by
      rw [real_inner_comm, show θ = (-(1 / 2 : ℝ)) • u + t • e₁ from rfl,
          inner_add_left, real_inner_smul_left u n (-(1 / 2 : ℝ)),
          real_inner_smul_left e₁ n t, hun, h12]
      ring
    have hdiff : (k / (2 * Real.pi)) • (ω - θ) = ζ := by
      have hsub : ω - θ = u := by simp only [ω, θ]; module
      rw [hsub]; simp only [u, smul_smul]
      rw [show k / (2 * Real.pi) * (2 * Real.pi / k) = 1 by field_simp [hk.ne', hπ.ne'], one_smul]
    have hinner : ⟪ω, θ⟫ = 1 - 2 * Real.pi ^ 2 * ‖ζ‖ ^ 2 / k ^ 2 := by
      have h1 : ⟪ω, θ⟫ = -(1 / 4 : ℝ) * ‖u‖ ^ 2 + t ^ 2 := by
        have heu : ⟪e₁, u⟫ = 0 := by rwa [real_inner_comm]
        simp only [ω, θ, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul t e₁,
          Real.norm_eq_abs, he₁, mul_one, sq_abs, hu1, heu]
        ring
      rw [h1, Real.sq_sqrt (by linarith), hu_sq]; ring
    have hc_le : |⟪ω, θ⟫| ≤ c₀ := by
      rw [hinner, abs_le]
      have hlo_sq : r₀ ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ hr₀.le hζlo 2
      have hhi_sq : ‖ζ‖ ^ 2 ≤ K_max ^ 2 := pow_le_pow_left₀ (by linarith) hζhi 2
      have h1 : 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2 ≤ 2 * Real.pi ^ 2 * ‖ζ‖ ^ 2 / k ^ 2 := by gcongr
      have h2 : 2 * Real.pi ^ 2 * ‖ζ‖ ^ 2 / k ^ 2 ≤ 2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 := by
        gcongr
      have hmr : 2 * Real.pi ^ 2 * K_max ^ 2 / k ^ 2 - 1 ≤ c₀ := le_max_right _ _
      have hml : 1 - 2 * Real.pi ^ 2 * r₀ ^ 2 / k ^ 2 ≤ c₀ := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    have hc1 : |⟪ω, θ⟫| < 1 := hc_le.trans_lt hc₀_lt
    obtain ⟨hTE, hTM⟩ := hdata ω θ n hω_norm hθ_norm hn hnω hnθ
    have hmono : 4 * Real.pi / (k ^ 2 * (1 - |⟪ω, θ⟫|)) * δ ≤
        4 * Real.pi / (k ^ 2 * (1 - c₀)) * δ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hδ
    have he1 := teSignal_bornMaxwellFarFieldE k f_ε₁ f_μ₁ hn hnω hnθ
    have he2 := teSignal_bornMaxwellFarFieldE k f_ε₂ f_μ₂ hn hnω hnθ
    have hm1 := tmSignal_bornMaxwellFarFieldE k f_ε₁ f_μ₁ hω_norm hθ_norm hn hnω hnθ
    have hm2 := tmSignal_bornMaxwellFarFieldE k f_ε₂ f_μ₂ hω_norm hθ_norm hn hnω hnθ
    rw [hdiff] at he1 he2 hm1 hm2
    refine ⟨?_, ?_⟩
    · have hr₁ := extractEpsFourier_exact hk.ne' hc1 (f_ε₁ ζ) (f_μ₁ ζ)
      have hr₂ := extractEpsFourier_exact hk.ne' hc1 (f_ε₂ ζ) (f_μ₂ ζ)
      rw [← he1, ← hm1] at hr₁; rw [← he2, ← hm2] at hr₂
      rw [← hr₁, ← hr₂]
      exact (norm_extractEpsFourier_sub_le hk hc1 hδ hTE hTM).trans hmono
    · have hr₁ := extractMuFourier_exact hk.ne' hc1 (f_ε₁ ζ) (f_μ₁ ζ)
      have hr₂ := extractMuFourier_exact hk.ne' hc1 (f_ε₂ ζ) (f_μ₂ ζ)
      rw [← he1, ← hm1] at hr₁; rw [← he2, ← hm2] at hr₂
      rw [← hr₁, ← hr₂]
      exact (norm_extractMuFourier_sub_le hk hc1 hδ hTE hTM).trans hmono
  exact ⟨hc₀_nn, hc₀_lt,
    split_shell_sobolev_L2_bound hr₀ hrK hα (fun ζ => f_ε₁ ζ - f_ε₂ ζ) hε_int hε_sob_int hε_sob
      hε_fwd
      (fun ζ hlo hhi => (hpw_shell ζ hlo hhi).1),
    split_shell_sobolev_L2_bound hr₀ hrK hα (fun ζ => f_μ₁ ζ - f_μ₂ ζ) hμ_int hμ_sob_int hμ_sob
      hμ_fwd
      (fun ζ hlo hhi => (hpw_shell ζ hlo hhi).2)⟩

end BistaticTETMSeparationEpsMu3D

/-! ## Section 4: Capstone -/

section Capstone

/-- **AH17 capstone — Inhomogeneous 3D Maxwell scattering, Stratton–Chu identity, and `(ε, μ)`
separation:**
1. Exact inhomogeneous 3D vector Helmholtz PDE with `∇ ε` and `∇ μ` gradient couplings.
2. 3D box Maxwell–Alessandrini / Stratton–Chu boundary-to-volume identity and Lorentz reciprocity.
3. First and second Kerker zero-backscattering / zero-forward-scattering conditions.
4. Sharp bistatic TE/TM `(ε, μ)` inversion and `4π / (k² (1 - |c|)) · δ` noise transfer. -/
theorem vector_maxwell_inhomogeneous_3D_capstone :
    (∀ {k : ℝ}, k ≠ 0 → ∀ {ε μ : R3 → ℂ} {E H : R3 → C3} {x : R3},
      (∀ y : R3, DifferentiableAt ℝ ε y) → (∀ y : R3, ε y ≠ 0) →
      DifferentiableAt ℝ μ x → (∀ y : R3, μ y ≠ 0) →
      (∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i)) →
      (∀ i : Fin 3, ContDiff ℝ 2 (fun y => H y i)) →
      (curl3 E = fun y => (Complex.I * (k : ℂ)) • (μ y • H y)) →
      (curl3 H = fun y => (-(Complex.I * (k : ℂ))) • (ε y • E y)) →
      vecLaplacian3 E x + ((k : ℂ) ^ 2 * (ε x * μ x)) • E x +
        grad3 (fun y => (ε y)⁻¹ * cDot (grad3 ε y) (E y)) x +
        cross3 ((μ x)⁻¹ • grad3 μ x) (curl3 E x) = 0) ∧
    (∀ {k L : ℝ}, 0 < L → ∀ {ε₁ μ₁ ε₂ μ₂ : R3 → ℂ} {E₁ H₁ E₂ H₂ : R3 → C3},
      (∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₁ y i)) →
      (∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₁ y i)) →
      (∀ i : Fin 3, ContDiff ℝ 1 (fun y => E₂ y i)) →
      (∀ i : Fin 3, ContDiff ℝ 1 (fun y => H₂ y i)) →
      (∀ x, curl3 E₁ x = (Complex.I * (k : ℂ)) • (μ₁ x • H₁ x)) →
      (∀ x, curl3 H₁ x = (-(Complex.I * (k : ℂ))) • (ε₁ x • E₁ x)) →
      (∀ x, curl3 E₂ x = (Complex.I * (k : ℂ)) • (μ₂ x • H₂ x)) →
      (∀ x, curl3 H₂ x = (-(Complex.I * (k : ℂ))) • (ε₂ x • E₂ x)) →
      boxDivFlux3D L (fun y => cross3 (E₁ y) (H₂ y) - cross3 (E₂ y) (H₁ y)) =
        ∫ x in boxSetND e3 L,
          Complex.I * (k : ℂ) *
            ((μ₁ x - μ₂ x) * cDot (H₁ x) (H₂ x) + (ε₂ x - ε₁ x) * cDot (E₁ x) (E₂ x))) ∧
    (∀ (k : ℝ) (f_ε f_μ : R3 → ℂ) {θ : R3}, ‖θ‖ = 1 → ∀ {p : C3}, cDot (ofReal3 θ) p = 0 →
      (f_ε ((k / (2 * Real.pi)) • (-θ - θ)) = f_μ ((k / (2 * Real.pi)) • (-θ - θ)) →
        bornMaxwellFarFieldE k f_ε f_μ (-θ) θ p = 0) ∧
      (f_ε ((k / (2 * Real.pi)) • (θ - θ)) = -f_μ ((k / (2 * Real.pi)) • (θ - θ)) →
        bornMaxwellFarFieldE k f_ε f_μ θ θ p = 0)) ∧
    (∀ {k c δ : ℝ}, 0 < k → |c| < 1 → 0 ≤ δ →
      ∀ {sTE₁ sTE₂ sTM₁ sTM₂ : ℂ}, ‖sTE₁ - sTE₂‖ ≤ δ → ‖sTM₁ - sTM₂‖ ≤ δ →
      ‖extractEpsFourier k c sTE₁ sTM₁ - extractEpsFourier k c sTE₂ sTM₂‖ ≤
        4 * Real.pi / (k ^ 2 * (1 - |c|)) * δ ∧
      ‖extractMuFourier k c sTE₁ sTM₁ - extractMuFourier k c sTE₂ sTM₂‖ ≤
        4 * Real.pi / (k ^ 2 * (1 - |c|)) * δ) :=
  ⟨fun hk _ _ _ _ _ hεd hεne hμd hμne hE hH hf ha =>
     inhom_maxwell_vectorHelmholtz_3D hk hεd hεne hμd hμne hE hH hf ha,
   fun hL _ _ _ _ _ _ _ _ hE₁ hH₁ hE₂ hH₂ hf₁ ha₁ hf₂ ha₂ =>
     box_maxwell_alessandrini_identity_3D hL hE₁ hH₁ hE₂ hH₂ hf₁ ha₁ hf₂ ha₂,
   fun k f_ε f_μ _ hθ _ hp =>
     ⟨fun hker => kerker_backscatter_vanishing_3D k f_ε f_μ hθ hp hker,
      fun hker => kerker_forward_vanishing_3D k f_ε f_μ hθ hp hker⟩,
   fun hk hc hδ _ _ _ _ hTE hTM =>
     ⟨norm_extractEpsFourier_sub_le hk hc hδ hTE hTM,
      norm_extractMuFourier_sub_le hk hc hδ hTE hTM⟩⟩

end Capstone

end MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D
