/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
public import MathlibExt.Analysis.Scattering.ElementaryConstants2D
public import MathlibExt.Analysis.Scattering.ElementaryWiring2D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D

/-!
# Calderón Inverse Conductivity / EIT in 3D (`d ≥ 3`) and 2D via the Liouville Transform (AH1)

This module closes the **Calderón inverse conductivity problem** (Electrical Impedance Tomography,
`∇ · (γ ∇u) = 0`) in both `d ≥ 3` (Sylvester–Uhlmann / Alessandrini–Novikov) and `d = 2`
(Bukhgeim), as well as the AC/Helmholtz conductivity equation `∇ · (γ ∇u) + k² γ u = 0`, by reducing
them through the exact Liouville gauge transform `v = √γ · u`, `q = Δ(√γ) / √γ` to the closed-form
Schrödinger/Helmholtz CGO machinery of `BoxGreensAlessandriniDtN`, `FaddeevCGOInversionND`,
`BukhgeimCauchyData2D`, `BukhgeimExplicitThreshold2D`, and `ElementaryConstants2D`.

## Main Results

1. **Exact `d`-Dim Directional Product Rule & Liouville PDE Equivalence (`Section 1`):**
   - `divCondOpND`, `liouvillePotential`, `realCondSqrt`, `liouvillePotentialReal`.
   - `divCondOpND_sq_eq_liouville`, `divCondOpND_real_eq_zero_iff`,
     `divCondOpND_helmholtz_real_eq_zero_iff`, and `divCondOpND_sq_div_eq`.
2. **Conductivity Green's First Identity, Alessandrini Identity & Boundary DtN Transfer
   (`Section 2`):**
   - `boxCondOutwardFluxND`, `box_cond_greens_first_identity_ND`,
     `boxCondOutwardFluxND_symm_of_sol`, `box_cond_alessandrini_identity_ND`.
   - `boxBoundaryFluxND_liouville_eq`, `boxBoundaryFluxND_liouville_unit_boundary`,
     `cgo_calderon_scattering_eq_boxBoundaryFlux_ND`, and
     `norm_calderon_dtn_boxBoundaryFlux_le`.
3. **Exact `d`-Dim Box Poincaré & Liouville Potential-to-Conductivity Stability (`Section 3`):**
   - `intervalIntegral_sq_le_of_vanish`, `box_poincare_ineq_ND`, `sq_integral_mul_le_boxSetND`.
   - `liouville_potential_to_cond_L2_sq_stability_ND`,
     `liouville_potential_to_cond_L2_stability_ND`, and
     `liouville_potential_to_cond_uniqueness_ND`.
4. **DC (`k = 0`) Calderón Sylvester–Uhlmann Uniqueness & Alessandrini–Novikov Log-Stability
   (`d ≥ 3`, `Section 4`):**
   - `calderonCgoTransformND`, `calderonCgoTransformTruncND`, `liouvillePotentialLInf`.
   - `calderon_potential_uniqueness_ND`, `calderon_sylvester_uhlmann_uniqueness_ND`.
   - `elemCalderonConstND`, `noisy_calderon_alessandrini_fourier_stability_ND`,
     `noisy_calderon_alessandrini_potential_L2_ND`, and `calderon_alessandrini_log_stability_ND`.
5. **DC (`k = 0`) 2D Calderón Uniqueness & Elementary Log-Stability via Bukhgeim (`Section 5`):**
   - `divCondOp2D`, `liouvillePotential2D`, `divCondOp2D_real_eq_zero_iff`,
     `liouville_potential_to_cond_L2_sq_stability_2D`.
   - `calderon_bukhgeim_uniqueness_2D`, `elemCalderonThreshold2D`, `elemCalderonConst2D`, and
     `calderon_bukhgeim_log_stability_2D`.
6. **AC/Helmholtz Conductivity Tomography & Unified 7-Clause Capstone (`Section 6`):**
   - `acCondContrastND`, `divCondOpND_helmholtz_contrast_iff`, `acCondContrast2D`,
     `ac_calderon_2D_elem_log_stability`, and `calderon_eit_closed_form_capstone`.

All results depend strictly on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal NNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D
open MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.ElementaryConstants2D

/-! ### Section 1: Exact `d`-dim directional product rule & Liouville PDE equivalence -/

section LiouvilleEquivalence

private theorem cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `dirDeriv b j f` is `C¹` whenever `f` is `C²`. -/
theorem contDiff_dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dirDeriv b j f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp hf1

/-- Directional derivative of a complexified real `C¹` function. -/
theorem dirDeriv_ofReal {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {h : Rd d → ℝ} (hh : ContDiff ℝ 1 h) (x : Rd d) :
    dirDeriv b j (fun y => (h y : ℂ)) x = ((fderiv ℝ h x (b j) : ℝ) : ℂ) := by
  unfold dirDeriv
  have hd : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable one_ne_zero x).hasFDerivAt
  have hc : HasFDerivAt (fun y => (h y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ h x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd
  rw [hc.fderiv]
  rfl

theorem dirDeriv_add {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f g : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv b j (fun y => f y + g y) x = dirDeriv b j f x + dirDeriv b j g x := by
  unfold dirDeriv
  rw [fderiv_fun_add hf hg, add_apply]

theorem dirDeriv_sub {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f g : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv b j (fun y => f y - g y) x = dirDeriv b j f x - dirDeriv b j g x := by
  unfold dirDeriv
  rw [fderiv_fun_sub hf hg, sub_apply]

theorem dirDeriv_const_mul {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (c : ℂ) {f : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) :
    dirDeriv b j (fun y => c * f y) x = c * dirDeriv b j f x := by
  unfold dirDeriv
  rw [fderiv_const_mul hf c, smul_apply, smul_eq_mul]

theorem dirDeriv_mul {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f g : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv b j (fun y => f y * g y) x =
      dirDeriv b j f x * g x + f x * dirDeriv b j g x := by
  unfold dirDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dirDeriv_pow_two {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) :
    dirDeriv b j (fun y => f y ^ 2) x = 2 * f x * dirDeriv b j f x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := funext fun y => sq (f y)
  rw [heq, dirDeriv_mul b j hf hf]
  ring

theorem dirDeriv_dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} (hf : ContDiff ℝ 2 f) (x : Rd d) :
    dirDeriv b j (dirDeriv b j f) x = dirDeriv2 b j f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiable one_ne_zero x).hasFDerivAt
  have heval : HasFDerivAt (dirDeriv b j f)
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x hd_fd
  change fderiv ℝ (dirDeriv b j f) x (b j) = iteratedFDeriv ℝ 2 f x ![b j, b j]
  rw [heval.fderiv, iteratedFDeriv_two_apply]
  simp

theorem dirDeriv2_mul {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f g : Rd d → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Rd d) :
    dirDeriv2 b j (fun y => f y * g y) x =
      dirDeriv2 b j f x * g x + 2 * dirDeriv b j f x * dirDeriv b j g x +
        f x * dirDeriv2 b j g x := by
  have hfg : ContDiff ℝ 2 (fun y => f y * g y) := hf.mul hg
  rw [← dirDeriv_dirDeriv b j hfg x]
  have hfun : dirDeriv b j (fun y => f y * g y) =
      fun y => dirDeriv b j f y * g y + f y * dirDeriv b j g y := funext fun y =>
    dirDeriv_mul b j (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [hfun]
  have hdf : DifferentiableAt ℝ (dirDeriv b j f) x :=
    (contDiff_dirDeriv b j hf).differentiable one_ne_zero x
  have hdg : DifferentiableAt ℝ (dirDeriv b j g) x :=
    (contDiff_dirDeriv b j hg).differentiable one_ne_zero x
  have hfx : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hgx : DifferentiableAt ℝ g x := hg.differentiable (by norm_num) x
  have hadd := dirDeriv_add b j (f := fun y => dirDeriv b j f y * g y)
    (g := fun y => f y * dirDeriv b j g y) (hdf.mul hgx) (hfx.mul hdg)
  rw [hadd, dirDeriv_mul b j hdf hgx, dirDeriv_mul b j hfx hdg,
    dirDeriv_dirDeriv b j hf x, dirDeriv_dirDeriv b j hg x]
  ring

theorem laplacian_mul_ND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {f g : Rd d → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Rd d) :
    laplacian (fun y => f y * g y) x =
      laplacian f x * g x + 2 * ∑ j : Fin d, dirDeriv b j f x * dirDeriv b j g x +
        f x * laplacian g x := by
  rw [laplacian_eq_sum_dirDeriv2 b _ x, laplacian_eq_sum_dirDeriv2 b f x,
    laplacian_eq_sum_dirDeriv2 b g x]
  have hsum : ∑ j : Fin d, dirDeriv2 b j (fun y => f y * g y) x =
      ∑ j : Fin d, (dirDeriv2 b j f x * g x + 2 * dirDeriv b j f x * dirDeriv b j g x +
        f x * dirDeriv2 b j g x) :=
    Finset.sum_congr rfl fun j _ => dirDeriv2_mul b j hf hg x
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.mul_sum]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Divergence-form conductivity elliptic operator `∇ · (γ ∇u)` in orthonormal basis `b`. -/
def divCondOpND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (γ u : Rd d → ℂ)
    (x : Rd d) : ℂ :=
  ∑ j : Fin d, dirDeriv b j (fun y => γ y * dirDeriv b j u y) x

/-- Expanded form `∇ · (γ ∇u) = γ Δu + ∇γ · ∇u`. -/
theorem divCondOpND_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {γ u : Rd d → ℂ} (hγ : ContDiff ℝ 1 γ) (hu : ContDiff ℝ 2 u) (x : Rd d) :
    divCondOpND b γ u x =
      γ x * laplacian u x + ∑ j : Fin d, dirDeriv b j γ x * dirDeriv b j u x := by
  unfold divCondOpND
  have hsum : ∑ j : Fin d, dirDeriv b j (fun y => γ y * dirDeriv b j u y) x =
      ∑ j : Fin d, (dirDeriv b j γ x * dirDeriv b j u x + γ x * dirDeriv2 b j u x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_mul b j (hγ.differentiable one_ne_zero x)
      ((contDiff_dirDeriv b j hu).differentiable one_ne_zero x),
      dirDeriv_dirDeriv b j hu x]
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← laplacian_eq_sum_dirDeriv2 b u x,
    add_comm]

/-- Liouville Schrödinger potential `q = Δs / s` associated to `s = √γ`. -/
def liouvillePotential {d : ℕ} (s : Rd d → ℂ) (x : Rd d) : ℂ :=
  laplacian s x / s x

/-- Complexified square root `√(γ(x))` of a real conductivity field `γ : ℝᵈ → ℝ`. -/
def realCondSqrt {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Real-conductivity Liouville potential `q_γ = Δ(√γ) / √γ`. -/
def liouvillePotentialReal {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  liouvillePotential (realCondSqrt γ) x

theorem contDiff_realCondSqrt {d : ℕ} {γ : Rd d → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) :
    ContDiff ℝ 2 (realCondSqrt γ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hsq : ContDiffAt ℝ 2 Real.sqrt (γ x) := Real.contDiffAt_sqrt (hγpos x).ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hsq.comp x hγ.contDiffAt)

theorem realCondSqrt_sq {d : ℕ} {γ : Rd d → ℝ} (hγpos : ∀ x, 0 < γ x) (x : Rd d) :
    realCondSqrt γ x ^ 2 = (γ x : ℂ) := by
  unfold realCondSqrt
  rw [← Complex.ofReal_pow, Real.sq_sqrt (hγpos x).le]

theorem realCondSqrt_ne_zero {d : ℕ} {γ : Rd d → ℝ} (hγpos : ∀ x, 0 < γ x) (x : Rd d) :
    realCondSqrt γ x ≠ 0 := by
  unfold realCondSqrt
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγpos x)).ne'

theorem liouvillePotentialReal_eq_zero_of_notMem_tsupport {d : ℕ} {γ : Rd d → ℝ} {x : Rd d}
    (hx : x ∉ tsupport (fun y => γ y - 1)) :
    liouvillePotentialReal γ x = 0 := by
  have hev : (fun y => γ y - 1) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hs : realCondSqrt γ =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
    filter_upwards [hev] with y hy
    have hγ1 : γ y = 1 := sub_eq_zero.mp hy
    simp [realCondSqrt, hγ1]
  unfold liouvillePotentialReal liouvillePotential
  rw [(InnerProductSpace.laplacian_congr_nhds hs).eq_of_nhds]
  simp

/-- **Exact Polynomial Liouville Identity (`d ≥ 1`):** for `C²` functions `s, u : ℝᵈ → ℂ`,
`∇ · (s² ∇u) = s Δ(s u) - (Δs) (s u)`. -/
theorem divCondOpND_sq_eq_liouville {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {s u : Rd d → ℂ} (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x : Rd d) :
    divCondOpND b (fun y => s y ^ 2) u x =
      s x * laplacian (fun y => s y * u y) x - laplacian s x * (s x * u x) := by
  have hs1 : ContDiff ℝ 1 (fun y => s y ^ 2) := (hs.pow 2).of_le (by norm_num)
  rw [divCondOpND_eq b hs1 hu x, laplacian_mul_ND b hs hu x]
  have hsum : ∑ j : Fin d, dirDeriv b j (fun y => s y ^ 2) x * dirDeriv b j u x =
      2 * s x * ∑ j : Fin d, dirDeriv b j s x * dirDeriv b j u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_pow_two b j (hs.differentiable (by norm_num) x)]
    ring
  rw [hsum]
  ring

/-- **Exact Liouville PDE Equivalence (`γ = s²`):** `∇ · (s² ∇u) = 0 ↔ Δ(su) - (Δs/s)(su) = 0`. -/
theorem divCondOpND_sq_eq_zero_iff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {s u : Rd d → ℂ} (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) {x : Rd d}
    (hsx : s x ≠ 0) :
    divCondOpND b (fun y => s y ^ 2) u x = 0 ↔
      laplacian (fun y => s y * u y) x + (-liouvillePotential s x) * (s x * u x) = 0 := by
  rw [divCondOpND_sq_eq_liouville b hs hu x]
  have heq : s x * laplacian (fun y => s y * u y) x - laplacian s x * (s x * u x) =
      s x * (laplacian (fun y => s y * u y) x + (-liouvillePotential s x) * (s x * u x)) := by
    unfold liouvillePotential
    field_simp [hsx]
    ring
  rw [heq, mul_eq_zero, or_iff_right hsx]

/-- **Exact Real-Conductivity Liouville PDE Equivalence (`d ≥ 1`):** for `C²` positive `γ` and
`C²` `u`, `∇ · (γ ∇u) = 0 ↔ Δ(√γ · u) + (-Δ(√γ)/√γ)(√γ · u) = 0`. -/
theorem divCondOpND_real_eq_zero_iff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {γ : Rd d → ℝ} {u : Rd d → ℂ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hu : ContDiff ℝ 2 u) (x : Rd d) :
    divCondOpND b (fun y => (γ y : ℂ)) u x = 0 ↔
      laplacian (fun y => realCondSqrt γ y * u y) x +
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) = 0 := by
  have hsq : (fun y => (γ y : ℂ)) = fun y => realCondSqrt γ y ^ 2 :=
    funext fun y => (realCondSqrt_sq hγpos y).symm
  rw [hsq]
  exact divCondOpND_sq_eq_zero_iff b (contDiff_realCondSqrt hγ hγpos) hu
    (realCondSqrt_ne_zero hγpos x)

/-- **AC / Helmholtz Conductivity Liouville Equivalence:** for any wavenumber `k : ℝ`,
`∇ · (γ ∇u) + k² γ u = 0 ↔ (Δ + k²)(√γ · u) + (-q_γ)(√γ · u) = 0`. -/
theorem divCondOpND_helmholtz_real_eq_zero_iff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {γ : Rd d → ℝ} {u : Rd d → ℂ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hu : ContDiff ℝ 2 u) (k : ℝ) (x : Rd d) :
    divCondOpND b (fun y => (γ y : ℂ)) u x + (k : ℂ) ^ 2 * (γ x : ℂ) * u x = 0 ↔
      laplacian (fun y => realCondSqrt γ y * u y) x +
        (k : ℂ) ^ 2 * (realCondSqrt γ x * u x) +
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) = 0 := by
  have hs := contDiff_realCondSqrt hγ hγpos
  have hsx := realCondSqrt_ne_zero hγpos x
  have hsq : (fun y => (γ y : ℂ)) = fun y => realCondSqrt γ y ^ 2 :=
    funext fun y => (realCondSqrt_sq hγpos y).symm
  have hsq_x : (γ x : ℂ) = realCondSqrt γ x ^ 2 := (realCondSqrt_sq hγpos x).symm
  rw [hsq, divCondOpND_sq_eq_liouville b hs hu x, hsq_x]
  have heq : realCondSqrt γ x * laplacian (fun y => realCondSqrt γ y * u y) x -
        laplacian (realCondSqrt γ) x * (realCondSqrt γ x * u x) +
        (k : ℂ) ^ 2 * realCondSqrt γ x ^ 2 * u x =
      realCondSqrt γ x * (laplacian (fun y => realCondSqrt γ y * u y) x +
        (k : ℂ) ^ 2 * (realCondSqrt γ x * u x) +
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x)) := by
    unfold liouvillePotentialReal liouvillePotential
    field_simp [hsx]
    ring
  rw [heq, mul_eq_zero, or_iff_right hsx]

/-- **Quotient Liouville Identity:** for `C²` `s₁, s₂` with `s₂ ≠ 0`,
`∇ · (s₂² ∇(s₁/s₂ - 1)) = s₂ Δs₁ - s₁ Δs₂`. -/
theorem divCondOpND_sq_div_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {s₁ s₂ : Rd d → ℂ} (hs₁ : ContDiff ℝ 2 s₁) (hs₂ : ContDiff ℝ 2 s₂)
    (hs₂ne : ∀ x, s₂ x ≠ 0) (x : Rd d) :
    divCondOpND b (fun y => s₂ y ^ 2) (fun y => s₁ y / s₂ y - 1) x =
      s₂ x * laplacian s₁ x - s₁ x * laplacian s₂ x := by
  have hinv : ContDiff ℝ 2 (fun y => (s₂ y)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro y
    exact (contDiffAt_inv ℝ (hs₂ne y)).comp y hs₂.contDiffAt
  have hu : ContDiff ℝ 2 (fun y => s₁ y / s₂ y - 1) := by
    have heq : (fun y => s₁ y / s₂ y - 1) = fun y => s₁ y * (s₂ y)⁻¹ - 1 := by
      ext y; rw [div_eq_mul_inv]
    rw [heq]; exact (hs₁.mul hinv).sub contDiff_const
  rw [divCondOpND_sq_eq_liouville b hs₂ hu x]
  have hmul : (fun y => s₂ y * (s₁ y / s₂ y - 1)) = fun y => s₁ y - s₂ y := by
    ext y; field_simp [hs₂ne y]
  rw [hmul, show s₂ x * (s₁ x / s₂ x - 1) = s₁ x - s₂ x by field_simp [hs₂ne x]]
  have hlap_sub : laplacian (fun y => s₁ y - s₂ y) x = laplacian s₁ x - laplacian s₂ x := by
    rw [laplacian_eq_sum_dirDeriv2 b _ x, laplacian_eq_sum_dirDeriv2 b s₁ x,
      laplacian_eq_sum_dirDeriv2 b s₂ x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dirDeriv_dirDeriv b j (hs₁.sub hs₂) x]
    have h1 : dirDeriv b j (fun y => s₁ y - s₂ y) =
        fun y => dirDeriv b j s₁ y - dirDeriv b j s₂ y := funext fun y =>
      dirDeriv_sub b j (hs₁.differentiable (by norm_num) y) (hs₂.differentiable (by norm_num) y)
    rw [h1, dirDeriv_sub b j ((contDiff_dirDeriv b j hs₁).differentiable one_ne_zero x)
      ((contDiff_dirDeriv b j hs₂).differentiable one_ne_zero x),
      dirDeriv_dirDeriv b j hs₁ x, dirDeriv_dirDeriv b j hs₂ x]
  rw [hlap_sub]
  ring

theorem divCondOpND_sq_div_eq_potential {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {s₁ s₂ : Rd d → ℂ} (hs₁ : ContDiff ℝ 2 s₁) (hs₂ : ContDiff ℝ 2 s₂)
    (hs₁ne : ∀ x, s₁ x ≠ 0) (hs₂ne : ∀ x, s₂ x ≠ 0) (x : Rd d) :
    divCondOpND b (fun y => s₂ y ^ 2) (fun y => s₁ y / s₂ y - 1) x =
      s₁ x * s₂ x * (liouvillePotential s₁ x - liouvillePotential s₂ x) := by
  rw [divCondOpND_sq_div_eq b hs₁ hs₂ hs₂ne x]
  unfold liouvillePotential
  field_simp [hs₁ne x, hs₂ne x]

end LiouvilleEquivalence

/-! ### Section 2: Conductivity Green's 1st identity, Alessandrini & DtN boundary transfer -/

section ConductivityGreensAndDtN

/-- Outward conductivity conormal flux `∫_{∂Q_L(b)} w · γ ∂_ν u dS` across the `2(m+1)` faces. -/
def boxCondOutwardFluxND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (γ w u : Rd (m + 1) → ℂ) : ℂ :=
  ∑ j : Fin (m + 1), ∫ y in boxCube m L,
    (w (boxPoint b j (L / 2) y) * (γ (boxPoint b j (L / 2) y) *
        dirDeriv b j u (boxPoint b j (L / 2) y)) -
      w (boxPoint b j (-L / 2) y) * (γ (boxPoint b j (-L / 2) y) *
        dirDeriv b j u (boxPoint b j (-L / 2) y)))

/-- **Exact `d`-Dim Conductivity Green's First Identity on `Q_L(b)` (`d = m + 1 ≥ 1`):**
`∫_{Q_L(b)} (w ∇·(γ ∇u) + ∑_j γ (∂_j w)(∂_j u)) dx = ∫_{∂Q_L(b)} w γ ∂_ν u dS`. -/
theorem box_cond_greens_first_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {γ w u : Rd (m + 1) → ℂ} (hγ : ContDiff ℝ 2 γ) (hw : ContDiff ℝ 2 w)
    (hu : ContDiff ℝ 2 u) :
    ∫ x in boxSetND b L,
        (w x * divCondOpND b γ u x +
          ∑ j : Fin (m + 1), γ x * dirDeriv b j w x * dirDeriv b j u x) =
      boxCondOutwardFluxND b L γ w u := by
  have hsum_eq : ∀ x : Rd (m + 1),
      w x * divCondOpND b γ u x +
          ∑ j : Fin (m + 1), γ x * dirDeriv b j w x * dirDeriv b j u x =
        ∑ j : Fin (m + 1),
          (w x * dirDeriv b j (fun y => γ y * dirDeriv b j u y) x +
            dirDeriv b j w x * (γ x * dirDeriv b j u x)) := fun x => by
    unfold divCondOpND
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsum_eq]
  have hcont_j : ∀ j : Fin (m + 1), Continuous (fun x : Rd (m + 1) =>
      w x * dirDeriv b j (fun y => γ y * dirDeriv b j u y) x +
        dirDeriv b j w x * (γ x * dirDeriv b j u x)) := fun j => by
    have hgu : ContDiff ℝ 1 (fun y => γ y * dirDeriv b j u y) :=
      (hγ.of_le (by norm_num)).mul (contDiff_dirDeriv b j hu)
    have hdgu : Continuous (dirDeriv b j (fun y => γ y * dirDeriv b j u y)) :=
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hgu.continuous_fderiv one_ne_zero)
    exact (hw.continuous.mul hdgu).add
      ((continuous_dirDeriv b j hw).mul (hγ.continuous.mul (continuous_dirDeriv b j hu)))
  rw [integral_finsetSum _ fun j _ => integrableOn_boxSetND_of_continuous b L (hcont_j j)]
  unfold boxCondOutwardFluxND
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_boxSetND_eq_iterated b hL j (hcont_j j)]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  let G : Rd (m + 1) → ℂ := fun x => γ x * dirDeriv b j u x
  have hG : ContDiff ℝ 1 G := (hγ.of_le (by norm_num)).mul (contDiff_dirDeriv b j hu)
  let F : ℝ → ℂ := fun t => w (boxPoint b j t y) * G (boxPoint b j t y)
  let F' : ℝ → ℂ := fun t =>
    w (boxPoint b j t y) * dirDeriv b j G (boxPoint b j t y) +
      dirDeriv b j w (boxPoint b j t y) * G (boxPoint b j t y)
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
    have h1 := hasDerivAt_comp_boxPoint b j hw y t
    have h2 : HasDerivAt (fun s : ℝ => G (boxPoint b j s y))
        (dirDeriv b j G (boxPoint b j t y)) t :=
      ((hG.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_boxPoint b j y t)
    convert h1.mul h2 using 1
    dsimp only [F', G]
    ring
  have hbp : Continuous (fun t : ℝ => boxPoint b j t y) := by
    have hfun : (fun t : ℝ => boxPoint b j t y) = fun t => boxPoint b j 0 y + t • b j :=
      funext fun t => boxPoint_eq_add_smul b j t y
    rw [hfun]; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hcont_j j).comp hbp).intervalIntegrable _ _)

/-- **Symmetry of the conductivity Dirichlet-to-Neumann pairing** for solutions of
`∇ · (γ ∇u_i) = 0`. -/
theorem boxCondOutwardFluxND_symm_of_sol {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {γ u₁ u₂ : Rd (m + 1) → ℂ} (hγ : ContDiff ℝ 2 γ) (hu₁ : ContDiff ℝ 2 u₁)
    (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ boxSetND b L, divCondOpND b γ u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND b L, divCondOpND b γ u₂ x = 0) :
    boxCondOutwardFluxND b L γ u₂ u₁ = boxCondOutwardFluxND b L γ u₁ u₂ := by
  rw [← box_cond_greens_first_identity_ND b hL hγ hu₂ hu₁,
    ← box_cond_greens_first_identity_ND b hL hγ hu₁ hu₂]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [hpde₁ x hx, hpde₂ x hx, mul_zero, mul_zero, zero_add, zero_add]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Exact `d`-Dim Conductivity Alessandrini Identity on `Q_L(b)` (`d = m + 1 ≥ 1`):**
for `C²` solutions `∇·(γ₁ ∇u₁) = 0`, `∇·(γ₂ ∇u₂) = 0` on `Q_L(b)`,
`∫_{Q_L} (γ₁ - γ₂) ∇u₁ · ∇u₂ = ∫_{∂Q_L} u₂ γ₁ ∂_ν u₁ - ∫_{∂Q_L} u₁ γ₂ ∂_ν u₂`. -/
theorem box_cond_alessandrini_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {γ₁ γ₂ u₁ u₂ : Rd (m + 1) → ℂ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ boxSetND b L, divCondOpND b γ₁ u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND b L, divCondOpND b γ₂ u₂ x = 0) :
    ∫ x in boxSetND b L,
        (γ₁ x - γ₂ x) * ∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x =
      boxCondOutwardFluxND b L γ₁ u₂ u₁ - boxCondOutwardFluxND b L γ₂ u₁ u₂ := by
  have h1 := box_cond_greens_first_identity_ND b hL hγ₁ hu₂ hu₁
  have h2 := box_cond_greens_first_identity_ND b hL hγ₂ hu₁ hu₂
  have hi1 : IntegrableOn (fun x : Rd (m + 1) =>
      ∑ j : Fin (m + 1), γ₁ x * dirDeriv b j u₂ x * dirDeriv b j u₁ x) (boxSetND b L) volume :=
    integrable_finsetSum _ fun j _ => integrableOn_boxSetND_of_continuous b L
      ((hγ₁.continuous.mul (continuous_dirDeriv b j hu₂)).mul (continuous_dirDeriv b j hu₁))
  have hi2 : IntegrableOn (fun x : Rd (m + 1) =>
      ∑ j : Fin (m + 1), γ₂ x * dirDeriv b j u₁ x * dirDeriv b j u₂ x) (boxSetND b L) volume :=
    integrable_finsetSum _ fun j _ => integrableOn_boxSetND_of_continuous b L
      ((hγ₂.continuous.mul (continuous_dirDeriv b j hu₁)).mul (continuous_dirDeriv b j hu₂))
  have he1 : boxCondOutwardFluxND b L γ₁ u₂ u₁ =
      ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₁ x * dirDeriv b j u₂ x * dirDeriv b j u₁ x := by
    rw [← h1]
    exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => by
      rw [hpde₁ x hx, mul_zero, zero_add]
  have he2 : boxCondOutwardFluxND b L γ₂ u₁ u₂ =
      ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * dirDeriv b j u₁ x * dirDeriv b j u₂ x := by
    rw [← h2]
    exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => by
      rw [hpde₂ x hx, mul_zero, zero_add]
  rw [he1, he2, ← integral_sub hi1 hi2]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Boundary DtN Transfer under Liouville Transform:** if `s₁ = s₂` and `∂_j s₁ = ∂_j s₂`
on all `2(m+1)` faces of `∂Q_L(b)`, the Schrödinger Wronskian of `v_i = s_i u_i` equals the
conductivity DtN flux difference for `γ_i = s_i²`. -/
theorem boxBoundaryFluxND_liouville_eq {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {s₁ s₂ u₁ u₂ : Rd (m + 1) → ℂ} (hs₁ : ContDiff ℝ 2 s₁) (hs₂ : ContDiff ℝ 2 s₂)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hs_eq : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      s₁ (boxPoint b j (L / 2) y) = s₂ (boxPoint b j (L / 2) y) ∧
      s₁ (boxPoint b j (-L / 2) y) = s₂ (boxPoint b j (-L / 2) y))
    (hds_eq : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j s₁ (boxPoint b j (L / 2) y) = dirDeriv b j s₂ (boxPoint b j (L / 2) y) ∧
      dirDeriv b j s₁ (boxPoint b j (-L / 2) y) = dirDeriv b j s₂ (boxPoint b j (-L / 2) y)) :
    boxBoundaryFluxND b L (fun x => s₁ x * u₁ x) (fun x => s₂ x * u₂ x) =
      boxCondOutwardFluxND b L (fun x => s₂ x ^ 2) u₁ u₂ -
        boxCondOutwardFluxND b L (fun x => s₁ x ^ 2) u₂ u₁ := by
  unfold boxBoundaryFluxND boxCondOutwardFluxND
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint1 : IntegrableOn (fun y : Fin m → ℝ =>
      u₁ (boxPoint b j (L / 2) y) * (s₂ (boxPoint b j (L / 2) y) ^ 2 *
          dirDeriv b j u₂ (boxPoint b j (L / 2) y)) -
        u₁ (boxPoint b j (-L / 2) y) * (s₂ (boxPoint b j (-L / 2) y) ^ 2 *
          dirDeriv b j u₂ (boxPoint b j (-L / 2) y))) (boxCube m L) volume := by
    have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hc : Continuous (fun y : Fin m → ℝ =>
        u₁ (boxPoint b j (L / 2) y) * (s₂ (boxPoint b j (L / 2) y) ^ 2 *
            dirDeriv b j u₂ (boxPoint b j (L / 2) y)) -
          u₁ (boxPoint b j (-L / 2) y) * (s₂ (boxPoint b j (-L / 2) y) ^ 2 *
            dirDeriv b j u₂ (boxPoint b j (-L / 2) y))) :=
      (((hu₁.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          (((hs₂.continuous.comp (continuous_boxPoint b j (L / 2))).pow 2).mul
            ((continuous_dirDeriv b j hu₂).comp (continuous_boxPoint b j (L / 2))))).sub
        ((hu₁.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          (((hs₂.continuous.comp (continuous_boxPoint b j (-L / 2))).pow 2).mul
            ((continuous_dirDeriv b j hu₂).comp (continuous_boxPoint b j (-L / 2))))))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  have hint2 : IntegrableOn (fun y : Fin m → ℝ =>
      u₂ (boxPoint b j (L / 2) y) * (s₁ (boxPoint b j (L / 2) y) ^ 2 *
          dirDeriv b j u₁ (boxPoint b j (L / 2) y)) -
        u₂ (boxPoint b j (-L / 2) y) * (s₁ (boxPoint b j (-L / 2) y) ^ 2 *
          dirDeriv b j u₁ (boxPoint b j (-L / 2) y))) (boxCube m L) volume := by
    have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hc : Continuous (fun y : Fin m → ℝ =>
        u₂ (boxPoint b j (L / 2) y) * (s₁ (boxPoint b j (L / 2) y) ^ 2 *
            dirDeriv b j u₁ (boxPoint b j (L / 2) y)) -
          u₂ (boxPoint b j (-L / 2) y) * (s₁ (boxPoint b j (-L / 2) y) ^ 2 *
            dirDeriv b j u₁ (boxPoint b j (-L / 2) y))) :=
      (((hu₂.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          (((hs₁.continuous.comp (continuous_boxPoint b j (L / 2))).pow 2).mul
            ((continuous_dirDeriv b j hu₁).comp (continuous_boxPoint b j (L / 2))))).sub
        ((hu₂.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          (((hs₁.continuous.comp (continuous_boxPoint b j (-L / 2))).pow 2).mul
            ((continuous_dirDeriv b j hu₁).comp (continuous_boxPoint b j (-L / 2))))))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y hy => ?_
  unfold boxFaceWronskian
  have hd_pt : ∀ x,
      dirDeriv b j (fun z => s₁ z * u₁ z) x = dirDeriv b j s₁ x * u₁ x + s₁ x * dirDeriv b j u₁ x ∧
      dirDeriv b j (fun z => s₂ z * u₂ z) x = dirDeriv b j s₂ x * u₂ x + s₂ x * dirDeriv b j u₂ x :=
    fun x => ⟨dirDeriv_mul b j (hs₁.differentiable (by norm_num) x)
        (hu₁.differentiable (by norm_num) x),
      dirDeriv_mul b j (hs₂.differentiable (by norm_num) x) (hu₂.differentiable (by norm_num) x)⟩
  have h1p := (hd_pt (boxPoint b j (L / 2) y)).1
  have h2p := (hd_pt (boxPoint b j (L / 2) y)).2
  have h1n := (hd_pt (boxPoint b j (-L / 2) y)).1
  have h2n := (hd_pt (boxPoint b j (-L / 2) y)).2
  simp only [h1p, h2p, h1n, h2n,
    (hs_eq j y hy).1, (hs_eq j y hy).2, (hds_eq j y hy).1, (hds_eq j y hy).2]
  ring

/-- Boundary Wronskian invariance when `s = 1` and `∂_j s = 0` on `∂Q_L(b)`. -/
theorem boxBoundaryFluxND_liouville_unit_boundary {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {s w u : Rd (m + 1) → ℂ} (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u)
    (hs_one : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      s (boxPoint b j (L / 2) y) = 1 ∧ s (boxPoint b j (-L / 2) y) = 1)
    (hds_zero : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j s (boxPoint b j (L / 2) y) = 0 ∧
      dirDeriv b j s (boxPoint b j (-L / 2) y) = 0) :
    boxBoundaryFluxND b L w (fun x => s x * u x) = boxBoundaryFluxND b L w u := by
  unfold boxBoundaryFluxND
  refine Finset.sum_congr rfl fun j _ => ?_
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y hy => ?_
  unfold boxFaceWronskian
  have h1 := dirDeriv_mul b j (hs.differentiable (by norm_num) (boxPoint b j (L / 2) y))
    (hu.differentiable (by norm_num) (boxPoint b j (L / 2) y))
  have h2 := dirDeriv_mul b j (hs.differentiable (by norm_num) (boxPoint b j (-L / 2) y))
    (hu.differentiable (by norm_num) (boxPoint b j (-L / 2) y))
  have hs1p := (hs_one j y hy).1
  have hs1n := (hs_one j y hy).2
  have hds0p := (hds_zero j y hy).1
  have hds0n := (hds_zero j y hy).2
  simp only [h1, h2, hs1p, hs1n, hds0p, hds0n, zero_mul, zero_add, one_mul]

/-- **Calderón CGO Boundary Representation (`d ≥ 3`):** for a conductivity solution
`∇·(γ ∇u) = 0` on `Q_L` with `γ = 1` and `∂_j(√γ) = 0` on `∂Q_L`, the interior harmonic CGO
scattering integral equals the boundary Wronskian of `u` against `e^{-i ζ₁ · x}`. -/
theorem cgo_calderon_scattering_eq_boxBoundaryFlux_ND {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (s : ℝ) {L : ℝ} (hL : 0 < L)
    {γ : Rd (m + 1) → ℝ} {u : Rd (m + 1) → ℂ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) (hu : ContDiff ℝ 2 u)
    (hs_one : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      realCondSqrt γ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 1 ∧
      realCondSqrt γ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 1)
    (hds_zero : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ) (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 0 ∧
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ)
        (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 0)
    (hpde : ∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
      divCondOpND (cgoFrameND hd ξ) (fun y => (γ y : ℂ)) u x = 0) :
    ∫ x in boxSetND (cgoFrameND hd ξ) L,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) x) *
          liouvillePotentialReal γ x * (realCondSqrt γ x * u x) =
      boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ 0 s))) u := by
  let b := cgoFrameND hd ξ
  have hs := contDiff_realCondSqrt hγ hγpos
  have hv_pde : ∀ x ∈ boxSetND b L,
      laplacian (fun y => realCondSqrt γ y * u y) x + ((0 : ℝ) : ℂ) ^ 2 *
        (realCondSqrt γ x * u x) +
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) = 0 := fun x hx => by
    simp only [Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    exact (divCondOpND_real_eq_zero_iff b hγ hγpos hu x).mp (hpde x hx)
  have hsc := cgo_scattering_eq_neg_boxBoundaryFlux_ND hd ξ 0 s hL (hs.mul hu) hv_pde
  rw [boxBoundaryFluxND_liouville_unit_boundary b L hs hu hs_one hds_zero] at hsc
  have hneg : ∫ x in boxSetND b L,
      Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) x) *
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) =
      -(∫ x in boxSetND b L,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) x) *
          liouvillePotentialReal γ x * (realCondSqrt γ x * u x)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => by ring
  rw [hneg] at hsc
  exact neg_inj.mp hsc

/-- **Calderón DtN Boundary Perturbation Bound (`d ≥ 3`):** if `s₁ = s₂ = 1`, `∂_j s₁ = ∂_j s₂ = 0`,
`u₁ = u₂`, and `‖γ₁ ∂_j u₁ - γ₂ ∂_j u₂‖ ≤ δ_Λ` on all `2(m+1)` faces of `∂Q_L`, the Liouville CGO
boundary flux perturbation is bounded by `2 (m + 1) L^m δ_Λ exp((L / 2) β(ξ, s))`. -/
theorem norm_calderon_dtn_boxBoundaryFlux_le {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (s : ℝ) {L δΛ : ℝ} (hL : 0 < L)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} {u₁ u₂ : Rd (m + 1) → ℂ}
    (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hs₁_one : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      realCondSqrt γ₁ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 1 ∧
      realCondSqrt γ₁ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 1)
    (hs₂_one : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      realCondSqrt γ₂ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 1 ∧
      realCondSqrt γ₂ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 1)
    (hds₁_zero : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ₁) (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 0 ∧
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ₁)
        (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 0)
    (hds₂_zero : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ₂) (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = 0 ∧
      dirDeriv (cgoFrameND hd ξ) j (realCondSqrt γ₂)
        (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = 0)
    (hu_eq : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      u₁ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) = u₂ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) ∧
      u₁ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) = u₂ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y))
    (hdtn : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖(γ₁ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) : ℂ) *
          dirDeriv (cgoFrameND hd ξ) j u₁ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) -
        (γ₂ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) : ℂ) *
          dirDeriv (cgoFrameND hd ξ) j u₂ (boxPoint (cgoFrameND hd ξ) j (L / 2) y)‖ ≤ δΛ ∧
      ‖(γ₁ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) : ℂ) *
          dirDeriv (cgoFrameND hd ξ) j u₁ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) -
        (γ₂ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) : ℂ) *
          dirDeriv (cgoFrameND hd ξ) j u₂ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y)‖ ≤ δΛ) :
    ‖boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ 0 s)))
        (fun x => realCondSqrt γ₁ x * u₁ x - realCondSqrt γ₂ x * u₂ x)‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) * L ^ m * δΛ * Real.exp ((L / 2) * cgoBetaND ξ s) := by
  let b := cgoFrameND hd ξ
  have hs₁ := contDiff_realCondSqrt hγ₁ hγ₁pos
  have hs₂ := contDiff_realCondSqrt hγ₂ hγ₂pos
  have hγ_one : ∀ (γ : Rd (m + 1) → ℝ) (hpos : ∀ x, 0 < γ x) (x : Rd (m + 1)),
      realCondSqrt γ x = 1 → (γ x : ℂ) = 1 := fun γ hpos x hx => by
    rw [← realCondSqrt_sq hpos x, hx, one_pow]
  have hwD : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖realCondSqrt γ₁ (boxPoint b j (L / 2) y) * u₁ (boxPoint b j (L / 2) y) -
        realCondSqrt γ₂ (boxPoint b j (L / 2) y) * u₂ (boxPoint b j (L / 2) y)‖ ≤ 0 ∧
      ‖realCondSqrt γ₁ (boxPoint b j (-L / 2) y) * u₁ (boxPoint b j (-L / 2) y) -
        realCondSqrt γ₂ (boxPoint b j (-L / 2) y) * u₂ (boxPoint b j (-L / 2) y)‖ ≤ 0 := by
    intro j y hy
    constructor
    · dsimp only [b]; rw [(hs₁_one j y hy).1, (hs₂_one j y hy).1, (hu_eq j y hy).1]; simp
    · dsimp only [b]; rw [(hs₁_one j y hy).2, (hs₂_one j y hy).2, (hu_eq j y hy).2]; simp
  have hwN : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv b j (fun x => realCondSqrt γ₁ x * u₁ x - realCondSqrt γ₂ x * u₂ x)
          (boxPoint b j (L / 2) y)‖ ≤ δΛ ∧
      ‖dirDeriv b j (fun x => realCondSqrt γ₁ x * u₁ x - realCondSqrt γ₂ x * u₂ x)
          (boxPoint b j (-L / 2) y)‖ ≤ δΛ := by
    intro j y hy
    constructor
    · rw [dirDeriv_sub b j ((hs₁.mul hu₁).differentiable (by norm_num) _)
          ((hs₂.mul hu₂).differentiable (by norm_num) _),
        dirDeriv_mul b j (hs₁.differentiable (by norm_num) _) (hu₁.differentiable (by norm_num) _),
        dirDeriv_mul b j (hs₂.differentiable (by norm_num) _) (hu₂.differentiable (by norm_num) _),
        (hs₁_one j y hy).1, (hs₂_one j y hy).1, (hds₁_zero j y hy).1, (hds₂_zero j y hy).1]
      have h := (hdtn j y hy).1
      rw [hγ_one γ₁ hγ₁pos _ (hs₁_one j y hy).1, hγ_one γ₂ hγ₂pos _ (hs₂_one j y hy).1] at h
      simpa using h
    · rw [dirDeriv_sub b j ((hs₁.mul hu₁).differentiable (by norm_num) _)
          ((hs₂.mul hu₂).differentiable (by norm_num) _),
        dirDeriv_mul b j (hs₁.differentiable (by norm_num) _) (hu₁.differentiable (by norm_num) _),
        dirDeriv_mul b j (hs₂.differentiable (by norm_num) _) (hu₂.differentiable (by norm_num) _),
        (hs₁_one j y hy).2, (hs₂_one j y hy).2, (hds₁_zero j y hy).2, (hds₂_zero j y hy).2]
      have h := (hdtn j y hy).2
      rw [hγ_one γ₁ hγ₁pos _ (hs₁_one j y hy).2, hγ_one γ₂ hγ₂pos _ (hs₂_one j y hy).2] at h
      simpa using h
  have hmain := norm_cgo_boxBoundaryFluxND_perturbation_le hd ξ 0 s hL hwD hwN
  simpa only [mul_zero, add_zero] using hmain

end ConductivityGreensAndDtN

/-! ### Section 3: Exact `d`-dim box Poincaré & Liouville potential-to-conductivity stability -/

section BoxPoincareAndLiouvilleStability

/-- 1D Poincaré inequality on `[-L/2, L/2]` with Dirichlet boundary conditions `f(±L/2) = 0`:
`∫_{-L/2}^{L/2} f(t)² dt ≤ (L² / 4) ∫_{-L/2}^{L/2} f'(t)² dt`. -/
theorem intervalIntegral_sq_le_of_vanish {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ}
    (hf' : Continuous f') (hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hneg : f (-L / 2) = 0) (hpos : f (L / 2) = 0) :
    ∫ t in (-L / 2)..(L / 2), (f t) ^ 2 ≤ (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (f' t) ^ 2 := by
  have hle : -L / 2 ≤ L / 2 := by linarith
  have hcs : (∫ t in (-L / 2)..(L / 2), |f' t|) ^ 2 ≤
      L * ∫ t in (-L / 2)..(L / 2), (f' t) ^ 2 := by
    let I₁ : ℝ := ∫ t in (-L / 2)..(L / 2), |f' t|
    let I₂ : ℝ := ∫ t in (-L / 2)..(L / 2), (f' t) ^ 2
    let c : ℝ := I₁ / L
    have hnn : 0 ≤ ∫ t in (-L / 2)..(L / 2), (|f' t| - c) ^ 2 :=
      intervalIntegral.integral_nonneg hle fun t _ => sq_nonneg _
    have hexp : ∫ t in (-L / 2)..(L / 2), (|f' t| - c) ^ 2 =
        I₂ - 2 * c * I₁ + c ^ 2 * L := by
      have hi1 : IntervalIntegrable (fun t => (f' t) ^ 2) volume (-L / 2) (L / 2) :=
        (hf'.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => 2 * c * |f' t|) volume (-L / 2) (L / 2) :=
        (hf'.abs.const_mul (2 * c)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume (-L / 2) (L / 2) :=
        intervalIntegrable_const
      have hcongr : (fun t => (|f' t| - c) ^ 2) =
          fun t => ((f' t) ^ 2 - 2 * c * |f' t|) + c ^ 2 := by
        ext t; rw [sub_sq, sq_abs]; ring
      rw [hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I₁, I₂]
      ring
    rw [hexp] at hnn
    have hsimp : I₂ - 2 * c * I₁ + c ^ 2 * L = I₂ - I₁ ^ 2 / L := by
      dsimp only [c]; field_simp [hL.ne']; ring
    rw [hsimp] at hnn
    have h1 : I₁ ^ 2 / L ≤ I₂ := by linarith
    have h2 := (div_le_iff₀ hL).mp h1
    linarith
  have hpt : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      2 * |f t| ≤ ∫ s in (-L / 2)..(L / 2), |f' s| := by
    intro t ht
    have hL1 : f t = ∫ s in (-L / 2)..t, f' s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s (by
          rw [Set.uIcc_of_le ht.1] at hs
          rw [Set.uIcc_of_le hle]
          exact ⟨hs.1, hs.2.trans ht.2⟩))
        (hf'.intervalIntegrable _ _)
      linarith
    have hR1 : -f t = ∫ s in t..(L / 2), f' s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s (by
          rw [Set.uIcc_of_le ht.2] at hs
          rw [Set.uIcc_of_le hle]
          exact ⟨ht.1.trans hs.1, hs.2⟩))
        (hf'.intervalIntegrable _ _)
      linarith
    have h1 : |f t| ≤ ∫ s in (-L / 2)..t, |f' s| := by
      rw [hL1]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
    have h2 : |f t| ≤ ∫ s in t..(L / 2), |f' s| := by
      rw [← abs_neg, hR1]; exact intervalIntegral.abs_integral_le_integral_abs ht.2
    have hsplit : (∫ s in (-L / 2)..t, |f' s|) + (∫ s in t..(L / 2), |f' s|) =
        ∫ s in (-L / 2)..(L / 2), |f' s| :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf'.abs.intervalIntegrable _ _) (hf'.abs.intervalIntegrable _ _)
    linarith
  have hf_cont : ContinuousOn f (Set.Icc (-L / 2) (L / 2)) := fun t ht =>
    (hderiv t (by rwa [Set.uIcc_of_le hle])).continuousAt.continuousWithinAt
  have hsq_pt : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      (f t) ^ 2 ≤ (L / 4) * ∫ s in (-L / 2)..(L / 2), (f' s) ^ 2 := by
    intro t ht
    have h1 : 4 * (f t) ^ 2 ≤ (∫ s in (-L / 2)..(L / 2), |f' s|) ^ 2 := by
      have h2 := hpt t ht
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |f t|) h2 2
      rw [mul_pow, sq_abs] at this
      linarith
    linarith
  have hi_sq : IntervalIntegrable (fun t => (f t) ^ 2) volume (-L / 2) (L / 2) := by
    have hc : ContinuousOn (fun t => (f t) ^ 2) (Set.uIcc (-L / 2) (L / 2)) := by
      rw [Set.uIcc_of_le hle]; exact hf_cont.pow 2
    exact hc.intervalIntegrable
  calc ∫ t in (-L / 2)..(L / 2), (f t) ^ 2
      ≤ ∫ _t in (-L / 2)..(L / 2), (L / 4) * ∫ s in (-L / 2)..(L / 2), (f' s) ^ 2 :=
        intervalIntegral.integral_mono_on hle hi_sq intervalIntegrable_const hsq_pt
    _ = L * ((L / 4) * ∫ s in (-L / 2)..(L / 2), (f' s) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = (L ^ 2 / 4) * ∫ s in (-L / 2)..(L / 2), (f' s) ^ 2 := by ring

private theorem setIntegral_real_eq_iterated_box {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    (j : Fin (m + 1)) {f : Rd (m + 1) → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b L, f x =
      ∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) := by
  have hc := integral_boxSetND_eq_iterated b hL j (Complex.continuous_ofReal.comp hf)
  have h1 := congrArg Complex.re hc
  change (∫ x in boxSetND b L, ((f x : ℝ) : ℂ)).re =
    (∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b j t y) : ℝ) : ℂ)).re at h1
  simp_rw [intervalIntegral.integral_ofReal] at h1
  have hl : (∫ x in boxSetND b L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b L, f x : ℝ) : ℂ) := integral_ofReal
  have hr : (∫ y in boxCube m L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hl, hr, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact h1

/-- **Exact `d`-Dim Box Poincaré Inequality (`d = m + 1 ≥ 1`):** for `C²` real `h` vanishing on
all `2(m+1)` faces of `∂Q_L(b)`,
`∫_{Q_L} h² ≤ (L² / (4 d)) ∫_{Q_L} |∇h|²`. -/
theorem box_poincare_ineq_ND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {h : Rd (m + 1) → ℝ} (hh : ContDiff ℝ 2 h)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      h (boxPoint b j (L / 2) y) = 0 ∧ h (boxPoint b j (-L / 2) y) = 0) :
    ∫ x in boxSetND b L, (h x) ^ 2 ≤
      (L ^ 2 / (4 * ((m + 1 : ℕ) : ℝ))) *
        ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 := by
  have haxis : ∀ j : Fin (m + 1),
      ∫ x in boxSetND b L, (h x) ^ 2 ≤
        (L ^ 2 / 4) * ∫ x in boxSetND b L, (fderiv ℝ h x (b j)) ^ 2 := fun j => by
    have hdf_cont : Continuous (fun x => fderiv ℝ h x (b j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp (hh.continuous_fderiv (by norm_num))
    rw [setIntegral_real_eq_iterated_box b hL j (by fun_prop : Continuous fun x => (h x) ^ 2),
      setIntegral_real_eq_iterated_box b hL j
        (by fun_prop : Continuous fun x => (fderiv ℝ h x (b j)) ^ 2),
      ← integral_const_mul]
    have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hint_lhs : IntegrableOn
        (fun y : Fin m → ℝ => ∫ t in (-L / 2)..(L / 2), (h (boxPoint b j t y)) ^ 2)
        (boxCube m L) volume := by
      have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ => (h (boxPoint b j p.2 p.1)) ^ 2) := by
        have hbp : Continuous (fun p : (Fin m → ℝ) × ℝ => boxPoint b j p.2 p.1) := by
          have h1 : Continuous (fun p : (Fin m → ℝ) × ℝ =>
              j.insertNth (α := fun _ => ℝ) p.2 p.1) := by
            refine continuous_pi fun i => ?_
            refine Fin.succAboveCases j ?_ ?_ i
            · simp only [Fin.insertNth_apply_same]; exact continuous_snd
            · intro k; simp only [Fin.insertNth_apply_succAbove]
              exact (continuous_apply k).comp continuous_fst
          exact b.repr.symm.continuous.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp h1)
        exact (hh.continuous.comp hbp).pow 2
      have hci : Continuous (fun y : Fin m → ℝ =>
          ∫ t in (-L / 2)..(L / 2), (h (boxPoint b j t y)) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _
      exact (hci.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    have hint_rhs : IntegrableOn
        (fun y : Fin m → ℝ =>
          (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (fderiv ℝ h (boxPoint b j t y) (b j)) ^ 2)
        (boxCube m L) volume := by
      have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ =>
          (fderiv ℝ h (boxPoint b j p.2 p.1) (b j)) ^ 2) := by
        have hbp : Continuous (fun p : (Fin m → ℝ) × ℝ => boxPoint b j p.2 p.1) := by
          have h1 : Continuous (fun p : (Fin m → ℝ) × ℝ =>
              j.insertNth (α := fun _ => ℝ) p.2 p.1) := by
            refine continuous_pi fun i => ?_
            refine Fin.succAboveCases j ?_ ?_ i
            · simp only [Fin.insertNth_apply_same]; exact continuous_snd
            · intro k; simp only [Fin.insertNth_apply_succAbove]
              exact (continuous_apply k).comp continuous_fst
          exact b.repr.symm.continuous.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp h1)
        exact (hdf_cont.comp hbp).pow 2
      have hci : Continuous (fun y : Fin m → ℝ =>
          (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (fderiv ℝ h (boxPoint b j t y) (b j)) ^ 2) :=
        continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _)
      exact (hci.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxCube m L) fun y hy => ?_
    have hbp_c : Continuous (fun t : ℝ => boxPoint b j t y) := by
      have hfun : (fun t : ℝ => boxPoint b j t y) = fun t => boxPoint b j 0 y + t • b j :=
        funext fun t => boxPoint_eq_add_smul b j t y
      rw [hfun]; fun_prop
    refine intervalIntegral_sq_le_of_vanish hL (hdf_cont.comp hbp_c) ?_
      (hbdry j y hy).2 (hbdry j y hy).1
    intro t _
    exact ((hh.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_boxPoint b j y t)
  have hsum : ∑ j : Fin (m + 1), ∫ x in boxSetND b L, (h x) ^ 2 ≤
      ∑ j : Fin (m + 1), (L ^ 2 / 4) * ∫ x in boxSetND b L, (fderiv ℝ h x (b j)) ^ 2 :=
    Finset.sum_le_sum fun j _ => haxis j
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin (m + 1) => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin (m + 1) => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)))
  have hint_d : ∀ j : Fin (m + 1),
      IntegrableOn (fun x => (fderiv ℝ h x (b j)) ^ 2) (boxSetND b L) volume := fun j =>
    ((((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
      (hh.continuous_fderiv (by norm_num))).pow 2).continuousOn.integrableOn_compact hK).mono_set
        hsub
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hint_d j] at hsum
  have hdpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc ∫ x in boxSetND b L, (h x) ^ 2
      ≤ ((L ^ 2 / 4) * ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2) /
          ((m + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hdpos]; linarith
    _ = (L ^ 2 / (4 * ((m + 1 : ℕ) : ℝ))) *
          ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 := by
        field_simp [hdpos.ne']

private theorem integrableOn_boxSetND_real_of_continuous {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) {f : Rd d → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-- Cauchy–Schwarz inequality for continuous real functions on `boxSetND b L`. -/
theorem sq_integral_mul_le_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    {f g : Rd d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in boxSetND b L, f x * g x) ^ 2 ≤
      (∫ x in boxSetND b L, (f x) ^ 2) * (∫ x in boxSetND b L, (g x) ^ 2) := by
  set A := ∫ x in boxSetND b L, (f x) ^ 2
  set B := ∫ x in boxSetND b L, f x * g x
  set C := ∫ x in boxSetND b L, (g x) ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have hnn : 0 ≤ ∫ x in boxSetND b L, (t * f x + g x) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
    have hi1 : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L (continuous_const.mul (hf.pow 2))
    have hi2 : IntegrableOn (fun x => (2 * t) * (f x * g x)) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L (continuous_const.mul (hf.mul hg))
    have hi3 : IntegrableOn (fun x => (g x) ^ 2) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L (hg.pow 2)
    have heq : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      ext x; ring
    have hi12 : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x))
        (boxSetND b L) volume := hi1.add hi2
    have hadd1 := integral_add hi12 hi3
    have hadd2 := integral_add hi1 hi2
    rw [heq, hadd1, hadd2, integral_const_mul, integral_const_mul] at hnn
    dsimp only [A, B, C]
    linarith
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := fun hb => by rw [hb] at hlt; norm_num at hlt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hq
    have : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hmul : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA0]; ring
    nlinarith

/-- **Closed-Form Liouville Potential-to-Conductivity `L²` Stability (`d = m + 1 ≥ 1`):**
if `γ₁, γ₂ ∈ C²` satisfy `0 < c_min ≤ γ_i ≤ C_max` on `Q_L(b)` and `γ₁ = γ₂` on `∂Q_L(b)`, then
`∫_{Q_L} (γ₁ - γ₂)² ≤ (L² C_max² / (2 d c_min))² ∫_{Q_L} ‖q₁ - q₂‖²`. -/
theorem liouville_potential_to_cond_L2_sq_stability_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hbnd : ∀ x ∈ boxSetND b L,
      c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      γ₁ (boxPoint b j (L / 2) y) = γ₂ (boxPoint b j (L / 2) y) ∧
      γ₁ (boxPoint b j (-L / 2) y) = γ₂ (boxPoint b j (-L / 2) y)) :
    ∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2 ≤
      (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 *
        ∫ x in boxSetND b L, ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2 := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hc_le
  have hdpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let s₁R : Rd (m + 1) → ℝ := fun x => Real.sqrt (γ₁ x)
  let s₂R : Rd (m + 1) → ℝ := fun x => Real.sqrt (γ₂ x)
  let hR : Rd (m + 1) → ℝ := fun x => s₁R x / s₂R x - 1
  have hs₁R : ContDiff ℝ 2 s₁R := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₁pos x).ne').comp x hγ₁.contDiffAt
  have hs₂R : ContDiff ℝ 2 s₂R := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₂pos x).ne').comp x hγ₂.contDiffAt
  have hs₂R_ne : ∀ x, s₂R x ≠ 0 := fun x => (Real.sqrt_pos.mpr (hγ₂pos x)).ne'
  have hhR : ContDiff ℝ 2 hR := (hs₁R.div hs₂R hs₂R_ne).sub contDiff_const
  have hhR_bdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      hR (boxPoint b j (L / 2) y) = 0 ∧ hR (boxPoint b j (-L / 2) y) = 0 := by
    intro j y hy
    constructor
    · dsimp only [hR, s₁R, s₂R]
      rw [(hbdry j y hy).1, div_self (Real.sqrt_pos.mpr (hγ₂pos _)).ne', sub_self]
    · dsimp only [hR, s₁R, s₂R]
      rw [(hbdry j y hy).2, div_self (Real.sqrt_pos.mpr (hγ₂pos _)).ne', sub_self]
  let s₁ : Rd (m + 1) → ℂ := realCondSqrt γ₁
  let s₂ : Rd (m + 1) → ℂ := realCondSqrt γ₂
  let hC : Rd (m + 1) → ℂ := fun x => (hR x : ℂ)
  have hs₁ : ContDiff ℝ 2 s₁ := contDiff_realCondSqrt hγ₁ hγ₁pos
  have hs₂ : ContDiff ℝ 2 s₂ := contDiff_realCondSqrt hγ₂ hγ₂pos
  have hhC : ContDiff ℝ 2 hC := Complex.ofRealCLM.contDiff.comp hhR
  have hflux_zero : boxCondOutwardFluxND b L (fun x => (γ₂ x : ℂ)) hC hC = 0 := by
    unfold boxCondOutwardFluxND
    refine Finset.sum_eq_zero fun j _ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp only [hC, (hhR_bdry j y hy).1, (hhR_bdry j y hy).2, Complex.ofReal_zero, zero_mul,
      sub_self]
  have hγ₂C : ContDiff ℝ 2 (fun x => (γ₂ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hγ₂
  have hgreen := box_cond_greens_first_identity_ND b hL hγ₂C hhC hhC
  rw [hflux_zero] at hgreen
  have hgre := congrArg Complex.re hgreen
  rw [Complex.zero_re] at hgre
  have hint_eq : ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 =
      -∫ x in boxSetND b L,
        (hR x * (s₁ x * s₂ x *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))).re := by
    have hlhs : (∫ x in boxSetND b L,
        (hC x * divCondOpND b (fun y => (γ₂ y : ℂ)) hC x +
          ∑ j : Fin (m + 1), (γ₂ x : ℂ) * dirDeriv b j hC x * dirDeriv b j hC x)).re =
        ∫ x in boxSetND b L,
          ((hR x * (s₁ x * s₂ x *
              (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))).re +
            ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2) := by
      have hsq2 : (fun y => (γ₂ y : ℂ)) = fun y => s₂ y ^ 2 :=
        funext fun y => (realCondSqrt_sq hγ₂pos y).symm
      have hhc_div : hC = fun y => s₁ y / s₂ y - 1 := by
        ext y; simp [hC, hR, s₁, s₂, s₁R, s₂R, realCondSqrt]
      have hcont_c : Continuous (fun x =>
          hC x * divCondOpND b (fun y => (γ₂ y : ℂ)) hC x +
            ∑ j : Fin (m + 1), (γ₂ x : ℂ) * dirDeriv b j hC x * dirDeriv b j hC x) := by
        have h1 : Continuous (divCondOpND b (fun y => (γ₂ y : ℂ)) hC) := by
          rw [funext (divCondOpND_eq b (hγ₂C.of_le (by norm_num)) hhC)]
          have hlap : Continuous (laplacian hC) := by
            rw [funext (laplacian_eq_sum_dirDeriv2 b hC)]
            exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hhC
          exact ((Complex.continuous_ofReal.comp hγ₂.continuous).mul hlap).add
            (cont_finset_sum _ fun j _ =>
              (continuous_dirDeriv b j (Complex.ofRealCLM.contDiff.comp hγ₂)).mul
                (continuous_dirDeriv b j hhC))
        exact (hhC.continuous.mul h1).add (cont_finset_sum _ fun j _ =>
          ((Complex.continuous_ofReal.comp hγ₂.continuous).mul
            (continuous_dirDeriv b j hhC)).mul (continuous_dirDeriv b j hhC))
      have hre_int := integral_re (integrableOn_boxSetND_of_continuous b L hcont_c)
      rw [show (∫ x in boxSetND b L,
            (hC x * divCondOpND b (fun y => (γ₂ y : ℂ)) hC x +
              ∑ j : Fin (m + 1), (γ₂ x : ℂ) * dirDeriv b j hC x * dirDeriv b j hC x)).re =
          ∫ x in boxSetND b L,
            (hC x * divCondOpND b (fun y => (γ₂ y : ℂ)) hC x +
              ∑ j : Fin (m + 1), (γ₂ x : ℂ) * dirDeriv b j hC x * dirDeriv b j hC x).re
          from hre_int.symm]
      refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
      have hdiv : divCondOpND b (fun y => (γ₂ y : ℂ)) hC x =
          s₁ x * s₂ x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) := by
        rw [hsq2, hhc_div]
        exact divCondOpND_sq_div_eq_potential b hs₁ hs₂ (realCondSqrt_ne_zero hγ₁pos)
          (realCondSqrt_ne_zero hγ₂pos) x
      have hterm : (∑ j : Fin (m + 1), (γ₂ x : ℂ) * dirDeriv b j hC x * dirDeriv b j hC x).re =
          ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dirDeriv_ofReal b j (hhR.of_le (by norm_num)) x]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hdiv, Complex.add_re, hterm]
    rw [hlhs] at hgre
    have hq_cont : Continuous (fun x =>
        (hR x * (s₁ x * s₂ x *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))).re) := by
      have hq1 : Continuous (liouvillePotentialReal γ₁) := by
        unfold liouvillePotentialReal liouvillePotential
        have hl : Continuous (laplacian s₁) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 b s₁)]
          exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₁
        exact hl.div hs₁.continuous (realCondSqrt_ne_zero hγ₁pos)
      have hq2 : Continuous (liouvillePotentialReal γ₂) := by
        unfold liouvillePotentialReal liouvillePotential
        have hl : Continuous (laplacian s₂) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 b s₂)]
          exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₂
        exact hl.div hs₂.continuous (realCondSqrt_ne_zero hγ₂pos)
      exact Complex.continuous_re.comp
        (hhC.continuous.mul ((hs₁.continuous.mul hs₂.continuous).mul (hq1.sub hq2)))
    have hg_cont : Continuous (fun x => ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2) :=
      cont_finset_sum _ fun j _ => hγ₂.continuous.mul
        (((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
          (hhR.continuous_fderiv (by norm_num))).pow 2)
    rw [integral_add (integrableOn_boxSetND_real_of_continuous b L hq_cont)
      (integrableOn_boxSetND_real_of_continuous b L hg_cont)] at hgre
    linarith
  have hq_diff_cont : Continuous (fun x =>
      ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖) := by
    have hq1 : Continuous (liouvillePotentialReal γ₁) := by
      unfold liouvillePotentialReal liouvillePotential
      have hl : Continuous (laplacian s₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b s₁)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₁
      exact hl.div hs₁.continuous (realCondSqrt_ne_zero hγ₁pos)
    have hq2 : Continuous (liouvillePotentialReal γ₂) := by
      unfold liouvillePotentialReal liouvillePotential
      have hl : Continuous (laplacian s₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b s₂)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₂
      exact hl.div hs₂.continuous (realCondSqrt_ne_zero hγ₂pos)
    exact (hq1.sub hq2).norm
  have hgrad_cont : Continuous (fun x => ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2) :=
    cont_finset_sum _ fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
        (hhR.continuous_fderiv (by norm_num))).pow 2
  have hgrad2_cont : Continuous (fun x => ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2) :=
    cont_finset_sum _ fun j _ => hγ₂.continuous.mul
      (((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
        (hhR.continuous_fderiv (by norm_num))).pow 2)
  have hq_int_cont : Continuous (fun x =>
      (hR x * (s₁ x * s₂ x *
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))).re) := by
    have hq1 : Continuous (liouvillePotentialReal γ₁) := by
      unfold liouvillePotentialReal liouvillePotential
      have hl : Continuous (laplacian s₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b s₁)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₁
      exact hl.div hs₁.continuous (realCondSqrt_ne_zero hγ₁pos)
    have hq2 : Continuous (liouvillePotentialReal γ₂) := by
      unfold liouvillePotentialReal liouvillePotential
      have hl : Continuous (laplacian s₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b s₂)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hs₂
      exact hl.div hs₂.continuous (realCondSqrt_ne_zero hγ₂pos)
    exact Complex.continuous_re.comp
      (hhC.continuous.mul ((hs₁.continuous.mul hs₂.continuous).mul (hq1.sub hq2)))
  set Ih := ∫ x in boxSetND b L, (hR x) ^ 2
  set Iq := ∫ x in boxSetND b L,
    ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2
  have hIh_nn : 0 ≤ Ih := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  have hIq_nn : 0 ≤ Iq := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  have hlower : c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih ≤
      ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 := by
    have hpoinc := box_poincare_ineq_ND b hL hhR hhR_bdry
    have h1 : (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih ≤
        ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2 := by
      have hfac : 0 < 4 * ((m + 1 : ℕ) : ℝ) / L ^ 2 := by positivity
      calc (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih
          ≤ (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * ((L ^ 2 / (4 * ((m + 1 : ℕ) : ℝ))) *
              ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2) :=
            mul_le_mul_of_nonneg_left hpoinc hfac.le
        _ = ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2 := by
            field_simp [hL.ne', hdpos.ne']
    have h2 : c_min * ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2 ≤
        ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_boxSetND_real_of_continuous b L (continuous_const.mul hgrad_cont))
        (integrableOn_boxSetND_real_of_continuous b L hgrad2_cont)
        (measurableSet_boxSetND b L) fun x hx => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hbnd x hx).2.2.1 (sq_nonneg _)
    calc c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih
        = c_min * ((4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih) := by ring
      _ ≤ c_min * ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ hR x (b j)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hc_min.le
      _ ≤ ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 := h2
  have hupper : ∫ x in boxSetND b L, ∑ j : Fin (m + 1), γ₂ x * (fderiv ℝ hR x (b j)) ^ 2 ≤
      C_max * ∫ x in boxSetND b L,
        |hR x| * ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ := by
    rw [hint_eq, ← integral_neg, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_boxSetND_real_of_continuous b L hq_int_cont.neg)
      (integrableOn_boxSetND_real_of_continuous b L
        (continuous_const.mul (hhR.continuous.abs.mul hq_diff_cont)))
      (measurableSet_boxSetND b L) fun x hx => ?_
    have hs12 : ‖s₁ x‖ * ‖s₂ x‖ ≤ C_max := by
      have hn1 : ‖s₁ x‖ = Real.sqrt (γ₁ x) := by
        simp [s₁, realCondSqrt, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hn2 : ‖s₂ x‖ = Real.sqrt (γ₂ x) := by
        simp [s₂, realCondSqrt, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hn1, hn2, ← Real.sqrt_mul (hγ₁pos x).le]
      calc Real.sqrt (γ₁ x * γ₂ x)
          ≤ Real.sqrt (C_max * C_max) := Real.sqrt_le_sqrt
            (mul_le_mul (hbnd x hx).2.1 (hbnd x hx).2.2.2 (hγ₂pos x).le hC_pos.le)
        _ = C_max := Real.sqrt_mul_self hC_pos.le
    calc -(hR x * (s₁ x * s₂ x *
            (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))).re
        ≤ ‖(hR x : ℂ) * (s₁ x * s₂ x *
            (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x))‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ = |hR x| * (‖s₁ x‖ * ‖s₂ x‖) *
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ |hR x| * C_max *
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs12 (abs_nonneg _)) (norm_nonneg _)
      _ = C_max * (|hR x| *
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖) := by ring
  have hcs := sq_integral_mul_le_boxSetND b L hhR.continuous.abs hq_diff_cont
  have hsq_abs : (fun x => |hR x| ^ 2) = fun x => (hR x) ^ 2 := funext fun x => sq_abs _
  rw [hsq_abs] at hcs
  have hIh_bound : Ih ≤ (L ^ 2 * C_max / (4 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 * Iq := by
    have hcomb := hlower.trans hupper
    have hnn_l : 0 ≤ c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih := by positivity
    have hsq1 : (c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih) ^ 2 ≤ C_max ^ 2 * (Ih * Iq) := by
      calc (c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * Ih) ^ 2
          ≤ (C_max * ∫ x in boxSetND b L,
              |hR x| * ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖) ^ 2 :=
            pow_le_pow_left₀ hnn_l hcomb 2
        _ = C_max ^ 2 * (∫ x in boxSetND b L,
              |hR x| * ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖) ^ 2 :=
            mul_pow ..
        _ ≤ C_max ^ 2 * (Ih * Iq) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    by_cases hIh0 : Ih = 0
    · rw [hIh0]; positivity
    · have hIh_pos : 0 < Ih := lt_of_le_of_ne hIh_nn (Ne.symm hIh0)
      have hdiv : (c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2)) ^ 2 * Ih ≤ C_max ^ 2 * Iq := by
        nlinarith
      have hpos_k : 0 < (c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2)) ^ 2 := by positivity
      calc Ih ≤ C_max ^ 2 * Iq / (c_min * (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2)) ^ 2 := by
            rw [le_div_iff₀ hpos_k]; linarith
        _ = (L ^ 2 * C_max / (4 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 * Iq := by
            field_simp [hL.ne', hdpos.ne', hc_min.ne']
  have hγ_le_h : ∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2 ≤ (2 * C_max) ^ 2 * Ih := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_boxSetND_real_of_continuous b L ((hγ₁.continuous.sub hγ₂.continuous).pow 2))
      (integrableOn_boxSetND_real_of_continuous b L (continuous_const.mul (hhR.continuous.pow 2)))
      (measurableSet_boxSetND b L) fun x hx => ?_
    have hfac : γ₁ x - γ₂ x = (s₁R x + s₂R x) * s₂R x * hR x := by
      dsimp only [hR, s₁R, s₂R]
      have h1 : Real.sqrt (γ₁ x) ^ 2 = γ₁ x := Real.sq_sqrt (hγ₁pos x).le
      have h2 : Real.sqrt (γ₂ x) ^ 2 = γ₂ x := Real.sq_sqrt (hγ₂pos x).le
      field_simp [(Real.sqrt_pos.mpr (hγ₂pos x)).ne']
      nlinarith
    have hs1_le : s₁R x ≤ Real.sqrt C_max := Real.sqrt_le_sqrt (hbnd x hx).2.1
    have hs2_le : s₂R x ≤ Real.sqrt C_max := Real.sqrt_le_sqrt (hbnd x hx).2.2.2
    have hcoef_le : (s₁R x + s₂R x) * s₂R x ≤ 2 * C_max := by
      calc (s₁R x + s₂R x) * s₂R x
          ≤ (2 * Real.sqrt C_max) * Real.sqrt C_max :=
            mul_le_mul (by linarith) hs2_le (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * C_max := by rw [mul_assoc, Real.mul_self_sqrt hC_pos.le]
    rw [hfac, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hcoef_le 2) (sq_nonneg _)
  calc ∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2
      ≤ (2 * C_max) ^ 2 * Ih := hγ_le_h
    _ ≤ (2 * C_max) ^ 2 * ((L ^ 2 * C_max / (4 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 * Iq) :=
        mul_le_mul_of_nonneg_left hIh_bound (sq_nonneg _)
    _ = (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 * Iq := by
        field_simp [hL.ne', hdpos.ne', hc_min.ne']
        ring

/-- Square-root form of `liouville_potential_to_cond_L2_sq_stability_ND`. -/
theorem liouville_potential_to_cond_L2_stability_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hbnd : ∀ x ∈ boxSetND b L,
      c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      γ₁ (boxPoint b j (L / 2) y) = γ₂ (boxPoint b j (L / 2) y) ∧
      γ₁ (boxPoint b j (-L / 2) y) = γ₂ (boxPoint b j (-L / 2) y)) :
    Real.sqrt (∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2) ≤
      (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) *
        Real.sqrt (∫ x in boxSetND b L,
          ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) := by
  have hsq := liouville_potential_to_cond_L2_sq_stability_ND b hL hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hbnd hbdry
  have hc_nn : 0 ≤ L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min) := by
    have : 0 < C_max := lt_of_lt_of_le hc_min hc_le; positivity
  calc Real.sqrt (∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2)
      ≤ Real.sqrt ((L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) ^ 2 *
          ∫ x in boxSetND b L,
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) *
          Real.sqrt (∫ x in boxSetND b L,
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn]

/-- **Liouville Potential-to-Conductivity Uniqueness (`d = m + 1 ≥ 1`):** matching Liouville
potentials on `Q_L(b)` and matching boundary conductivities on `∂Q_L(b)` imply `γ₁ = γ₂`
everywhere on `Q_L(b)`. -/
theorem liouville_potential_to_cond_uniqueness_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hbnd : ∀ x ∈ boxSetND b L,
      c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      γ₁ (boxPoint b j (L / 2) y) = γ₂ (boxPoint b j (L / 2) y) ∧
      γ₁ (boxPoint b j (-L / 2) y) = γ₂ (boxPoint b j (-L / 2) y))
    (hq_eq : ∀ x ∈ boxSetND b L, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x) :
    ∀ x ∈ boxSetND b L, γ₁ x = γ₂ x := by
  have hsq := liouville_potential_to_cond_L2_sq_stability_ND b hL hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hbnd hbdry
  have hq0 : ∫ x in boxSetND b L,
      ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [hq_eq x hx]
  rw [hq0, mul_zero] at hsq
  have hnn : 0 ≤ ∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  have hint0 : ∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2 = 0 := le_antisymm hsq hnn
  have hae : (fun x => (γ₁ x - γ₂ x) ^ 2) =ᵐ[volume.restrict (boxSetND b L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (integrableOn_boxSetND_real_of_continuous b L
        ((hγ₁.continuous.sub hγ₂.continuous).pow 2))).mp hint0
  let openBox : Set (Rd (m + 1)) := {x | ∀ j : Fin (m + 1), -L / 2 < ⟪b j, x⟫ ∧ ⟪b j, x⟫ < L / 2}
  have hopen : IsOpen openBox := by
    have heq : openBox = ⋂ j : Fin (m + 1), {x | ⟪b j, x⟫ ∈ Set.Ioo (-L / 2) (L / 2)} := by
      ext x; simp [openBox]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_Ioo.preimage (continuous_const.inner continuous_id)
  have hsub_open : openBox ⊆ boxSetND b L := fun x hx j => Set.Ioo_subset_Ioc_self (hx j)
  have hzero_open : ∀ x ∈ openBox, γ₁ x = γ₂ x := by
    intro x hx
    by_contra hne
    have hpos : 0 < (γ₁ x - γ₂ x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (hopen.inter (isOpen_lt continuous_const ((hγ₁.continuous.sub hγ₂.continuous).pow 2))) x
      ⟨hx, hpos⟩
    have hbv : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
    have hzero_ae : ∀ᵐ y ∂volume, y ∈ Metric.ball x r → (γ₁ y - γ₂ y) ^ 2 = 0 := by
      rw [← ae_restrict_iff' measurableSet_ball]
      exact ae_restrict_of_ae_restrict_of_subset
        (fun y hy => hsub_open (hball hy).1) hae
    have hcontra : volume (Metric.ball x r) = 0 := by
      have hempty : ∀ y ∈ Metric.ball x r, (γ₁ y - γ₂ y) ^ 2 ≠ 0 := fun y hy => (hball hy).2.ne'
      have hbad : Metric.ball x r ⊆ {y | ¬(y ∈ Metric.ball x r → (γ₁ y - γ₂ y) ^ 2 = 0)} :=
        fun y hy h => hempty y hy (h hy)
      exact measure_mono_null hbad (ae_iff.mp hzero_ae)
    exact hbv.ne' hcontra
  have hcl_sub : boxSetND b L ⊆ closure openBox := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max (1 / 2) (1 - ε / (2 * (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1)))
    have ht_lt1 : t < 1 := by
      have : 0 < ε / (2 * (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1)) := by positivity
      exact max_lt (by norm_num) (by linarith)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hden_pos : 0 < L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    refine ⟨t • x, fun j => ?_, ?_⟩
    · rw [real_inner_smul_right]
      have hj := hx j
      have hL2 : 0 < L / 2 := by linarith
      constructor
      · nlinarith [hj.1, ht_pos, ht_lt1, hL2]
      · nlinarith [hj.2, ht_pos, ht_lt1, hL2]
    · rw [dist_eq_norm, show x - t • x = (1 - t) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith)]
      have hnx : ‖x‖ ≤ L * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsq_x : ‖x‖ ^ 2 = ∑ j : Fin (m + 1), ⟪b j, x⟫ ^ 2 := by
          rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
        have hle_sum : ∑ j : Fin (m + 1), ⟪b j, x⟫ ^ 2 ≤
            (L * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
          calc ∑ j : Fin (m + 1), ⟪b j, x⟫ ^ 2
              ≤ ∑ _j : Fin (m + 1), L ^ 2 := Finset.sum_le_sum fun j _ => by
                have hj := hx j
                nlinarith [hj.1, hj.2, hL]
            _ = L ^ 2 * ((m + 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        nlinarith [norm_nonneg x, show 0 ≤ L * Real.sqrt ((m + 1 : ℕ) : ℝ) by positivity]
      have h1t : 1 - t ≤ ε / (2 * (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1)) := by
        have : 1 - ε / (2 * (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1)) ≤ t := le_max_right _ _
        linarith
      calc (1 - t) * ‖x‖
          ≤ (ε / (2 * (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1))) *
              (L * Real.sqrt ((m + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul h1t (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hden_pos.ne']
        _ < ε := half_lt_self hε
  intro x hx
  have hcl : IsClosed {y | γ₁ y = γ₂ y} := isClosed_eq hγ₁.continuous hγ₂.continuous
  exact (closure_minimal (fun y hy => hzero_open y hy) hcl) (hcl_sub hx)

end BoxPoincareAndLiouvilleStability

/-! ### Section 4: DC (`k = 0`) Calderón uniqueness & Alessandrini log-stability (`d ≥ 3`) -/

section CalderonCGOND

/-- Harmonic (`k = 0`) Faddeev CGO iteration operator `G_{ζ₂} ∘ M_q` on `L²(𝕋ᵈ)`. -/
def calderonIterOpND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)} (hX : MeasurableSet X)
    (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2TorusND d →L[ℂ] L2TorusND d :=
  faddeevTorusOpND hd ξ 0 hs hL * torusContrastMulCLMND 1 hX q (cgoFrameND hd ξ) hL

theorem norm_calderonIterOpND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖calderonIterOpND hd ξ hX q hs hL‖ ≤ L * ‖q‖ / (2 * Real.pi * s) := by
  unfold calderonIterOpND
  calc ‖faddeevTorusOpND hd ξ 0 hs hL * torusContrastMulCLMND 1 hX q (cgoFrameND hd ξ) hL‖
      ≤ ‖faddeevTorusOpND hd ξ 0 hs hL‖ *
          ‖torusContrastMulCLMND 1 hX q (cgoFrameND hd ξ) hL‖ := norm_mul_le _ _
    _ ≤ (L / (2 * Real.pi * s)) * (1 ^ 2 * ‖q‖) :=
        mul_le_mul (norm_faddeevTorusOpND_le hd ξ 0 hs hL)
          (norm_torusContrastMulCLMND_le 1 hX q (cgoFrameND hd ξ) hL)
          (norm_nonneg _) (by positivity)
    _ = L * ‖q‖ / (2 * Real.pi * s) := by ring

theorem norm_calderonIterOpND_lt_one {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonIterOpND hd ξ hX q hs hL‖ < 1 := by
  refine (norm_calderonIterOpND_le hd ξ hX q hs hL).trans_lt ?_
  rw [div_lt_one (by positivity)]
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big
  linarith

/-- Closed-form DC (`k = 0`) Calderón Faddeev CGO remainder on `L²(𝕋ᵈ)`. -/
def calderonRemainderND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)} (hX : MeasurableSet X)
    (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : L2TorusND d :=
  neumannInverse (calderonIterOpND hd ξ hX q hs hL)
    (faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL))

/-- Finite-`N` truncated DC (`k = 0`) Calderón Faddeev CGO remainder on `L²(𝕋ᵈ)`. -/
def calderonRemainderTruncND {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : L2TorusND d :=
  (∑ n ∈ Finset.range N, calderonIterOpND hd ξ hX q hs hL ^ n)
    (faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL))

theorem calderonRemainderND_solves {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    calderonRemainderND hd ξ hX q hs hL -
        faddeevTorusOpND hd ξ 0 hs hL
          (torusContrastMulCLMND 1 hX q (cgoFrameND hd ξ) hL
            (calderonRemainderND hd ξ hX q hs hL)) =
      faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL) :=
  neumannInverse_solves (norm_calderonIterOpND_lt_one hd ξ hX q hs hL hs_big) _

private theorem norm_calderonSourceRHSND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL)‖ ≤
      L * ‖q‖ / (2 * Real.pi * s) := by
  calc ‖faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL)‖
      ≤ ‖faddeevTorusOpND hd ξ 0 hs hL‖ * ‖torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL‖ :=
        (faddeevTorusOpND hd ξ 0 hs hL).le_opNorm _
    _ ≤ (L / (2 * Real.pi * s)) * (1 ^ 2 * ‖q‖) :=
        mul_le_mul (norm_faddeevTorusOpND_le hd ξ 0 hs hL)
          (norm_torusSourceND_le hd 1 hX q (cgoFrameND hd ξ) hL) (norm_nonneg _) (by positivity)
    _ = L * ‖q‖ / (2 * Real.pi * s) := by ring

theorem norm_calderonRemainderND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonRemainderND hd ξ hX q hs hL‖ ≤ L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖) := by
  set T := calderonIterOpND hd ξ hX q hs hL
  set ρ := L * ‖q‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ ρ := norm_calderonIterOpND_le hd ξ hX q hs hL
  have hden_pos : 0 < 2 * Real.pi * s - L * ‖q‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  have hρ_lt : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hρ_lt
  calc ‖calderonRemainderND hd ξ hX q hs hL‖
      ≤ ‖neumannInverse T‖ *
          ‖faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL)‖ :=
        (neumannInverse T).le_opNorm _
    _ ≤ (1 - ‖T‖)⁻¹ * ρ := mul_le_mul (norm_neumannInverse_le hT_lt)
        (norm_calderonSourceRHSND_le hd ξ hX q hs hL) (norm_nonneg _)
        (inv_nonneg.mpr (sub_pos.mpr hT_lt).le)
    _ ≤ (1 - ρ)⁻¹ * ρ := mul_le_mul_of_nonneg_right
        (inv_anti₀ (sub_pos.mpr hρ_lt) (by linarith)) (by dsimp only [ρ]; positivity)
    _ = L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖) := by
        dsimp only [ρ]; field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

theorem norm_calderonRemainderTruncND_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonRemainderTruncND hd N ξ hX q hs hL‖ ≤ L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖) := by
  set T := calderonIterOpND hd ξ hX q hs hL
  set ρ := L * ‖q‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ ρ := norm_calderonIterOpND_le hd ξ hX q hs hL
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * ‖q‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  have hρ_lt : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hsum_le : ‖∑ n ∈ Finset.range N, T ^ n‖ ≤ (1 - ρ)⁻¹ := by
    calc ‖∑ n ∈ Finset.range N, T ^ n‖
        ≤ ∑ n ∈ Finset.range N, ‖T ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ρ ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          cases n with
          | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
          | succ k =>
              exact (norm_pow_le' T (Nat.succ_pos k)).trans
                (pow_le_pow_left₀ (norm_nonneg T) hT_le (k + 1))
      _ ≤ ∑' n : ℕ, ρ ^ n :=
          (summable_geometric_of_lt_one hρ_nn hρ_lt).sum_le_tsum (Finset.range N)
            (fun _ _ => pow_nonneg hρ_nn _)
      _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ_nn hρ_lt
  calc ‖calderonRemainderTruncND hd N ξ hX q hs hL‖
      ≤ ‖∑ n ∈ Finset.range N, T ^ n‖ *
          ‖faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - ρ)⁻¹ * ρ := mul_le_mul hsum_le
        (norm_calderonSourceRHSND_le hd ξ hX q hs hL) (norm_nonneg _)
        (inv_nonneg.mpr (sub_pos.mpr hρ_lt).le)
    _ = L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖) := by
        dsimp only [ρ]; field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

theorem norm_calderonRemainderND_sub_trunc_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) (q : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonRemainderND hd ξ hX q hs hL - calderonRemainderTruncND hd N ξ hX q hs hL‖ ≤
      (L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖)) * (L * ‖q‖ / (2 * Real.pi * s)) ^ N := by
  set T := calderonIterOpND hd ξ hX q hs hL
  set g := faddeevTorusOpND hd ξ 0 hs hL (torusSourceND hd 1 hX q (cgoFrameND hd ξ) hL)
  set ρ := L * ‖q‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ ρ := norm_calderonIterOpND_le hd ξ hX q hs hL
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * ‖q‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  have hρ_lt : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hρ_lt
  have hdiff : calderonRemainderND hd ξ hX q hs hL - calderonRemainderTruncND hd N ξ hX q hs hL =
      (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := by
    rw [sub_apply]; rfl
  rw [hdiff]
  have hinv_le : (1 - ‖T‖)⁻¹ ≤ (1 - ρ)⁻¹ := inv_anti₀ (sub_pos.mpr hρ_lt) (by linarith)
  have hpow_le : ‖T‖ ^ N ≤ ρ ^ N := pow_le_pow_left₀ (norm_nonneg T) hT_le N
  calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
      ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * ρ :=
        mul_le_mul (norm_neumannInverse_sub_partial_le hT_lt N)
          (norm_calderonSourceRHSND_le hd ξ hX q hs hL) (norm_nonneg _)
          (div_nonneg (pow_nonneg (norm_nonneg T) N) (sub_pos.mpr hT_lt).le)
    _ = (1 - ‖T‖)⁻¹ * ‖T‖ ^ N * ρ := by rw [div_eq_mul_inv, mul_comm (‖T‖ ^ N)]
    _ ≤ (1 - ρ)⁻¹ * ρ ^ N * ρ := by gcongr
    _ = ((1 - ρ)⁻¹ * ρ) * ρ ^ N := by ring
    _ = (L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖)) * ρ ^ N := by
        congr 1; dsimp only [ρ]
        field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

/-- DC (`k = 0`) Calderón CGO transform functional evaluated at remainder `r ∈ L²(𝕋ᵈ)`. -/
def calderonTransformOfRemainderND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (_hX : MeasurableSet X)
    {R : ℝ} (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (_hRL : 2 * R < L) (r : L2TorusND d) : ℂ :=
  ((L ^ d : ℝ) : ℂ) * ∫ τ,
    Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) (torusToBoxND (cgoFrameND hd ξ) L τ)) *
      torusContrastFunND 1 q (cgoFrameND hd ξ) L τ *
      (Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ 0 s) (torusToBoxND (cgoFrameND hd ξ) L τ)) *
        (1 + halfPhaseND hd (cgoFrameND hd ξ) L (torusToBoxND (cgoFrameND hd ξ) L τ) * r τ))
    ∂(torusMeasureND d)

/-- Exact DC (`k = 0`) Calderón Faddeev CGO scattering transform (totalized to `0` for `s ≤ 0`). -/
def calderonCgoTransformND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL
      (calderonRemainderND hd ξ hX q hs (by linarith : 0 < L))
  else 0

/-- Finite-`N` truncated DC (`k = 0`) Calderón Faddeev CGO scattering transform. -/
def calderonCgoTransformTruncND {d : ℕ} (hd : 3 ≤ d) (N : ℕ) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL
      (calderonRemainderTruncND hd N ξ hX q hs (by linarith : 0 < L))
  else 0

private theorem norm_calderonTransformOfRemainderND_sub_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) (r₁ r₂ : L2TorusND d) :
    ‖calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL r₁ -
        calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL r₂‖ ≤
      L ^ d * ‖q‖ * ‖r₁ - r₂‖ := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  let fg : L2TorusND d → UnitAddTorus (Fin d) → ℂ := fun r τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
      torusContrastFunND 1 q b L τ *
      (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ)
  have hT_eq : ∀ r : L2TorusND d,
      calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL r =
        ((L ^ d : ℝ) : ℂ) * ∫ τ, fg r τ ∂(torusMeasureND d) := fun r => by
    unfold calderonTransformOfRemainderND; congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hc := cgoPlaneWaveND_cancel hd ξ 0 s (torusToBoxND b L τ)
    dsimp only [fg]
    calc _ = (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) (torusToBoxND b L τ)) *
            Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ 0 s) (torusToBoxND b L τ))) *
            torusContrastFunND 1 q b L τ *
            (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ) := by ring
      _ = _ := by rw [hc]
  have hexp_norm : ∀ τ : UnitAddTorus (Fin d),
      ‖Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ))‖ = 1 := fun τ => by
    rw [show -Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ) =
        ((-⟪ξ, torusToBoxND b L τ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfg_int : ∀ r : L2TorusND d, Integrable (fg r) (torusMeasureND d) := fun r => by
    have hr_int : Integrable (fun τ => ‖r τ‖) (torusMeasureND d) :=
      ((Lp.memLp r).integrable one_le_two).norm
    have hexp_meas : Measurable (fun τ =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp
            (measurable_torusToBoxND b L))))
    have hmeas : AEStronglyMeasurable (fg r) (torusMeasureND d) :=
      (hexp_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_torusContrastFunND 1 hX q b hL)).mul
        (aestronglyMeasurable_const.add
          (((measurable_halfPhaseND hd b L).comp
            (measurable_torusToBoxND b L)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable r)))
    refine ((integrable_const (1 : ℝ)).add hr_int |>.const_mul (1 ^ 2 * ‖q‖)).mono' hmeas ?_
    filter_upwards [ae_norm_torusContrastFunND_le 1 hX q b hL] with τ hτ
    dsimp only [fg]
    rw [norm_mul, norm_mul, hexp_norm, one_mul]
    have h1 : ‖1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ‖ ≤ 1 + ‖r τ‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, norm_halfPhaseND, one_mul])
    exact mul_le_mul hτ h1 (norm_nonneg _) (by positivity)
  rw [hT_eq r₁, hT_eq r₂, ← mul_sub, ← integral_sub (hfg_int r₁) (hfg_int r₂),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d)]
  have hsub_int : ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖ ≤ ‖q‖ * ‖r₁ - r₂‖ := by
    calc ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖
        ≤ ∫ τ, ‖fg r₁ τ - fg r₂ τ‖ ∂(torusMeasureND d) := norm_integral_le_integral_norm _
      _ ≤ ∫ τ, ‖q‖ * ‖(r₁ - r₂ : L2TorusND d) τ‖ ∂(torusMeasureND d) := by
          refine integral_mono_ae ((hfg_int r₁).sub (hfg_int r₂)).norm
            (((Lp.memLp (r₁ - r₂)).integrable one_le_two).norm.const_mul ‖q‖) ?_
          filter_upwards [ae_norm_torusContrastFunND_le 1 hX q b hL, Lp.coeFn_sub r₁ r₂]
            with τ hτ hsub
          have hfact : fg r₁ τ - fg r₂ τ =
              Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
                torusContrastFunND 1 q b L τ *
                (halfPhaseND hd b L (torusToBoxND b L τ) * (r₁ τ - r₂ τ)) := by
            dsimp only [fg]; ring
          rw [hfact, norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, norm_halfPhaseND, one_mul,
            hsub, Pi.sub_apply]
          have hτ' : ‖torusContrastFunND 1 q b L τ‖ ≤ ‖q‖ := by simpa using hτ
          exact mul_le_mul_of_nonneg_right hτ' (norm_nonneg _)
      _ = ‖q‖ * ∫ τ, ‖(r₁ - r₂ : L2TorusND d) τ‖ ∂(torusMeasureND d) := integral_const_mul _ _
      _ ≤ ‖q‖ * ‖r₁ - r₂‖ :=
          mul_le_mul_of_nonneg_left (integral_norm_le_norm_L2TorusND (r₁ - r₂)) (norm_nonneg q)
  calc L ^ d * ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖
      ≤ L ^ d * (‖q‖ * ‖r₁ - r₂‖) := mul_le_mul_of_nonneg_left hsub_int (by positivity)
    _ = L ^ d * ‖q‖ * ‖r₁ - r₂‖ := by ring

private theorem calderonTransformOfRemainderND_zero {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) :
    calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL 0 =
      𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ) := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  let F : Rd d → ℂ := fun x =>
    Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * contrastExtND X q x
  have hF_meas : AEStronglyMeasurable F ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
    have h1 := (integrable_contrastExtND hX hR hXsub q).aestronglyMeasurable
    have h2 : Measurable (fun x : Rd d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (continuous_const.inner continuous_id).measurable))
    exact (h2.aestronglyMeasurable.mul h1).restrict
  have hint_eq : calderonTransformOfRemainderND hd hX hR hXsub q ξ s hRL 0 =
      ((L ^ d : ℝ) : ℂ) * ∫ τ, F (torusToBoxND b L τ) ∂(torusMeasureND d) := by
    unfold calderonTransformOfRemainderND; congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND d)] with τ h0
    rw [h0, Pi.zero_apply, mul_zero, add_zero, mul_one]
    have hcancel := cgoPlaneWaveND_cancel hd ξ 0 s (torusToBoxND b L τ)
    dsimp only [F, torusContrastFunND, contrastExtND]
    simp only [Complex.ofReal_one, one_pow, one_mul]
    calc _ = (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ 0 s) (torusToBoxND b L τ)) *
            Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ 0 s) (torusToBoxND b L τ))) *
            X.indicator (q : Rd d → ℂ) (torusToBoxND b L τ) := by ring
      _ = _ := by rw [hcancel]
  rw [hint_eq, integral_torusToBoxND b hL hF_meas, Complex.real_smul, ← mul_assoc]
  have hLd : ((L ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL d).ne'
  rw [Complex.ofReal_inv, mul_inv_cancel₀ hLd, one_mul]
  have hbox_univ : ∫ x in boxSetND b L, F x = ∫ x, F x := by
    rw [← integral_indicator (measurableSet_boxSetND b L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hbx : x ∈ boxSetND b L
    · simp [hbx]
    · have hxX : x ∉ X := fun h => hbx (hXbox h)
      simp [hbx, F, contrastExtND, hxX]
  rw [hbox_univ, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [F]
  rw [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h2pi]

theorem norm_calderonCgoTransformND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonCgoTransformND hd hX hR hXsub q ξ s hRL -
        𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖) := by
  have hL : 0 < L := by linarith
  unfold calderonCgoTransformND
  simp only [hs, ↓reduceDIte]
  rw [← calderonTransformOfRemainderND_zero hd hX hR hXsub q ξ s hRL]
  have hd1 := norm_calderonTransformOfRemainderND_sub_le hd hX hR hXsub q ξ s hRL
    (calderonRemainderND hd ξ hX q hs hL) 0
  rw [sub_zero] at hd1
  have hr := norm_calderonRemainderND_le hd ξ hX q hs hL hs_big
  calc _ ≤ L ^ d * ‖q‖ * ‖calderonRemainderND hd ξ hX q hs hL‖ := hd1
    _ ≤ L ^ d * ‖q‖ * (L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖)) := by gcongr
    _ = L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖) := by rw [pow_succ]; ring

theorem norm_calderonCgoTransformTruncND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (q : LInfRd d X) (ξ : Rd d) {s L : ℝ}
    (hs : 0 < s) (hRL : 2 * R < L) (hs_big : L * ‖q‖ / (2 * Real.pi) < s) :
    ‖calderonCgoTransformTruncND hd N hX hR hXsub q ξ s hRL -
        𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖) := by
  have hL : 0 < L := by linarith
  unfold calderonCgoTransformTruncND
  simp only [hs, ↓reduceDIte]
  rw [← calderonTransformOfRemainderND_zero hd hX hR hXsub q ξ s hRL]
  have hd1 := norm_calderonTransformOfRemainderND_sub_le hd hX hR hXsub q ξ s hRL
    (calderonRemainderTruncND hd N ξ hX q hs hL) 0
  rw [sub_zero] at hd1
  have hr := norm_calderonRemainderTruncND_le hd N ξ hX q hs hL hs_big
  calc _ ≤ L ^ d * ‖q‖ * ‖calderonRemainderTruncND hd N ξ hX q hs hL‖ := hd1
    _ ≤ L ^ d * ‖q‖ * (L * ‖q‖ / (2 * Real.pi * s - L * ‖q‖)) := by gcongr
    _ = L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖) := by rw [pow_succ]; ring

theorem tendsto_calderonCgoTransformND_eq_fourier {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (q : LInfRd d X) (ξ : Rd d) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ => calderonCgoTransformND hd hX hR hXsub q ξ s hRL) atTop
      (𝓝 (𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ))) := by
  have hlim : Tendsto (fun s : ℝ =>
      L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖)) atTop (𝓝 0) := by
    have hden : Tendsto (fun s : ℝ => 2 * Real.pi * s - L * ‖q‖) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (max 0 (L * ‖q‖ / (2 * Real.pi)))] with s hs
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs
  have hsbig : L * ‖q‖ / (2 * Real.pi) < s := (le_max_right _ _).trans_lt hs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_calderonCgoTransformND_sub_fourier_le hd hX hR hXsub q ξ hs0 hRL hsbig

/-- Canonical `L^∞(X)` class of the Liouville potential `q_γ = Δ(√γ)/√γ`. -/
def liouvillePotentialLInf {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {γ : Rd d → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x) : LInfRd d X :=
  have hs : ContDiff ℝ 2 (realCondSqrt γ) := contDiff_realCondSqrt hγ hγpos
  have hq_cont : Continuous (liouvillePotentialReal γ) := by
    unfold liouvillePotentialReal liouvillePotential
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 (EuclideanSpace.basisFun (Fin d) ℝ)
        (realCondSqrt γ))]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 _ j hs
    exact hl.div hs.continuous (realCondSqrt_ne_zero hγpos)
  have hmem : MemLp (liouvillePotentialReal γ) ∞ ((volume : Measure (Rd d)).restrict X) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Rd d) R).exists_bound_of_continuousOn
      hq_cont.continuousOn
    refine memLp_top_of_bound hq_cont.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem hX] with x hx
    exact hB x (hXsub hx)
  hmem.toLp (liouvillePotentialReal γ)

/-- **Global `d`-Dim Harmonic (`k = 0`) Calderón Potential Uniqueness (`d ≥ 3`).** -/
theorem calderon_potential_uniqueness_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {L : ℝ} (hRL : 2 * R < L) {q₁ q₂ : LInfRd d X}
    (hdata : ∀ ξ : Rd d, ∀ᶠ s in atTop,
      calderonCgoTransformND hd hX hR hXsub q₁ ξ s hRL =
        calderonCgoTransformND hd hX hR hXsub q₂ ξ s hRL) :
    q₁ = q₂ := by
  have hF_eq : ∀ ζ : Rd d, 𝓕 (contrastExtND X q₁) ζ = 𝓕 (contrastExtND X q₂) ζ := fun ζ => by
    let ξ : Rd d := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have ht1 := tendsto_calderonCgoTransformND_eq_fourier hd hX hR hXsub q₁ ξ hRL
    have ht2 := tendsto_calderonCgoTransformND_eq_fourier hd hX hR hXsub q₂ ξ hRL
    have heq := tendsto_nhds_unique (ht1.congr' (hdata ξ)) ht2
    simpa only [hζ] using heq
  have h1_int := integrable_contrastExtND hX hR hXsub q₁
  have h2_int := integrable_contrastExtND hX hR hXsub q₂
  have h1_L2 := memLp_two_contrastExtND hX hR hXsub q₁
  have h2_L2 := memLp_two_contrastExtND hX hR hXsub q₂
  have hLp_feq : (𝓕 (h1_L2.toLp (contrastExtND X q₁)) : L2R d) =
      𝓕 (h2_L2.toLp (contrastExtND X q₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h1_int h1_L2, fourier_ae_eq_L2_Rd h2_int h2_L2]
      with ζ h1 h2
    rw [← h1, ← h2, hF_eq ζ]
  have hLp_eq := (Lp.fourierTransformₗᵢ (Rd d) ℂ).injective hLp_feq
  have hae_vol : contrastExtND X q₁ =ᵐ[volume] contrastExtND X q₂ := by
    filter_upwards [h1_L2.coeFn_toLp, h2_L2.coeFn_toLp, (Lp.ext_iff.mp hLp_eq)]
      with x hx1 hx2 hxeq
    rw [← hx1, ← hx2, hxeq]
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem hX] with x hx hxX
  simpa only [contrastExtND, Set.indicator_of_mem hxX] using hx

/-- **Noisy DC (`k = 0`) Alessandrini–Novikov Fourier Stability (`d ≥ 3`).** -/
theorem noisy_calderon_alessandrini_fourier_stability_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {M : ℝ} (hM : 0 ≤ M) {q : LInfRd d X} (hq : ‖q‖ ≤ M) (ξ : Rd d)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L 1 M c R) {T_tilde : ℂ}
    (hnoise : ‖T_tilde - calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub
        q ξ (alessandriniSchedule c R δ) hRL‖ ≤
      δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    ‖T_tilde - 𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      (2 + 2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
  let s := alessandriniSchedule c R δ
  let N := alessandriniTruncOrder δ
  have hL : 0 < L := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (k := 1) hL hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2; rw [one_div, Real.log_inv]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hlog_ge_M : 2 * c * R * L * M / Real.pi ≤ Real.log (1 / δ) := by
    have h1 : alessandriniThreshold L 1 M c R ≤
        Real.exp (-(2 * c * R * L * M / Real.pi)) := by
      unfold alessandriniThreshold
      apply Real.exp_le_exp.mpr
      have heq : 2 * c * R * (L * (1 : ℝ) ^ 2 * M / Real.pi) = 2 * c * R * L * M / Real.pi := by
        ring
      linarith
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2; rw [one_div, Real.log_inv]; linarith
  have hs_pos : 0 < s := by dsimp only [s, alessandriniSchedule]; positivity
  have hM_le_pis : L * M ≤ Real.pi * s := by
    have h1 : Real.pi * s = Real.pi * Real.log (1 / δ) / (2 * c * R) := by
      dsimp only [s, alessandriniSchedule]; ring
    rw [h1, le_div_iff₀ (by positivity : 0 < 2 * c * R)]
    have h2 := (div_le_iff₀ hpi).mp hlog_ge_M
    nlinarith
  have hq_le_pis : L * ‖q‖ ≤ Real.pi * s :=
    (mul_le_mul_of_nonneg_left hq hL.le).trans hM_le_pis
  have hs_big : L * ‖q‖ / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity)]; linarith [mul_pos hpi hs_pos]
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * ‖q‖ := by linarith
  have hinv_s : s⁻¹ = 2 * c * R * (Real.log (1 / δ))⁻¹ := by
    dsimp only [s, alessandriniSchedule]; field_simp [hc.ne', hR.ne', hlog_pos.ne']
  have hexp_noise : δ * Real.exp (c * R * s) ≤ 2 * (Real.log (1 / δ))⁻¹ := by
    have harg : c * R * s = Real.log (1 / δ) / 2 := by
      dsimp only [s, alessandriniSchedule]; field_simp [hc.ne', hR.ne']
    have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hprod : δ * Real.exp (c * R * s) = Real.exp (-(Real.log (1 / δ) / 2)) := by
      rw [harg]
      conv_lhs => arg 1; rw [hδ_eq]
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod, Real.exp_neg]
    have hlin : Real.log (1 / δ) / 2 ≤ Real.exp (Real.log (1 / δ) / 2) := by
      linarith [Real.add_one_le_exp (Real.log (1 / δ) / 2)]
    calc (Real.exp (Real.log (1 / δ) / 2))⁻¹ ≤ (Real.log (1 / δ) / 2)⁻¹ :=
          inv_anti₀ (by positivity) hlin
      _ = 2 * (Real.log (1 / δ))⁻¹ := by field_simp [hlog_pos.ne']
  have hrem_le : L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖) ≤
      (2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
    calc L ^ (d + 1) * ‖q‖ ^ 2 / (2 * Real.pi * s - L * ‖q‖)
        ≤ L ^ (d + 1) * M ^ 2 / (Real.pi * s) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (L ^ (d + 1) * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs_pos.ne']
      _ = (2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
          rw [hinv_s]; ring
  have htri : T_tilde - 𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ) =
      (T_tilde - calderonCgoTransformTruncND hd N hX hR hXsub q ξ s hRL) +
      (calderonCgoTransformTruncND hd N hX hR hXsub q ξ s hRL -
        𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ)) := by ring
  rw [htri]
  calc _ ≤ ‖T_tilde - calderonCgoTransformTruncND hd N hX hR hXsub q ξ s hRL‖ +
          ‖calderonCgoTransformTruncND hd N hX hR hXsub q ξ s hRL -
            𝓕 (contrastExtND X q) ((2 * Real.pi)⁻¹ • ξ)‖ := norm_add_le _ _
    _ ≤ 2 * (Real.log (1 / δ))⁻¹ +
          (2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ :=
        add_le_add (hnoise.trans hexp_noise)
          ((norm_calderonCgoTransformTruncND_sub_fourier_le hd N hX hR hXsub q ξ hs_pos hRL
            hs_big).trans hrem_le)
    _ = (2 + 2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by ring

/-- **Noisy DC (`k = 0`) Alessandrini–Novikov `L²(ℝᵈ)` Potential Recovery (`d ≥ 3`).** -/
theorem noisy_calderon_alessandrini_potential_L2_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {q : LInfRd d X} (hq : ‖q‖ ≤ M)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L 1 M c R)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : Rd d → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub q
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
    let F_noisy : Rd d → ℂ := fun ζ => T_tilde ((2 * Real.pi) • ζ)
    let q_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub q).toLp (contrastExtND X q)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
        (volume : Measure (Rd d)),
      ‖cgoBandlimitedReconND ρ F_noisy hmem - q_L2‖ ≤
        (Real.sqrt (unitBallVol d) * (2 + 2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
  dsimp only
  have hL : 0 < L := by linarith
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (k := 1) hL hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2; rw [one_div, Real.log_inv]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  let ε₀ : ℝ := (Real.log (1 / δ))⁻¹
  have hε₀ : 0 < ε₀ := inv_pos.mpr hlog_pos
  let ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
  have hρ_eq : ρ = ε₀ ^ (-(2 / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, ε₀]; rw [Real.rpow_neg (by positivity), Real.inv_rpow hlog_pos.le, inv_inv]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
  let F_noisy : Rd d → ℂ := fun ζ => T_tilde ((2 * Real.pi) • ζ)
  let C_F : ℝ := 2 + 2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    hT_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Rd d)) (by positivity))
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖F_noisy ζ - 𝓕 (contrastExtND X q) ζ‖ ≤ C_F * ε₀ := fun ζ hζ => by
    have h1 := noisy_calderon_alessandrini_fourier_stability_ND hd hX hR hXsub hM hq
      ((2 * Real.pi) • ζ) hRL hc hδ0 hδ_le (hnoise ζ hζ)
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel, F_noisy, C_F, ε₀] using h1
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub q hρ
    (mul_nonneg hCF_nn hε₀.le) hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
  let q_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub q).toLp (contrastExtND X q)
  let Pq : L2R d := spectralProj (Metric.closedBall (0 : Rd d) ρ) hball q_L2
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub q hρ
    (mul_nonneg hCF_nn hε₀.le) hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub q hα hSH hρ
    hsob_int hsob_le
  have hbal := optimal_cutoff_balance_ND d (A := Real.sqrt (unitBallVol d) * C_F) (B := S_H)
    hα hε₀
  have hrate : ε₀ ^ (2 * α / (2 * α + (d : ℝ))) =
      (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ε₀]; rw [Real.rpow_neg hlog_pos.le, Real.inv_rpow hlog_pos.le]
  calc ‖cgoBandlimitedReconND ρ F_noisy hmem - q_L2‖
      = ‖(cgoBandlimitedReconND ρ F_noisy hmem - Pq) - (q_L2 - Pq)‖ := by congr 1; abel
    _ ≤ ‖cgoBandlimitedReconND ρ F_noisy hmem - Pq‖ + ‖q_L2 - Pq‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (unitBallVol d) * (C_F * ε₀) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = (Real.sqrt (unitBallVol d) * C_F) * ε₀ *
          (ε₀ ^ (-(2 / (2 * α + (d : ℝ))))) ^ ((d : ℝ) / 2) +
          S_H / (ε₀ ^ (-(2 / (2 * α + (d : ℝ))))) ^ α := by rw [← hρ_eq]; ring
    _ = (Real.sqrt (unitBallVol d) * C_F + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
        dsimp only at hbal
        rw [hbal, hrate]

/-- Elementary closed-form constant for `d`-dim Calderón Alessandrini–Novikov log-stability. -/
def elemCalderonConstND (d : ℕ) (L R c M S_H c_min C_max : ℝ) : ℝ :=
  (L ^ 2 * C_max ^ 2 / ((d : ℝ) * c_min)) *
    (Real.sqrt (unitBallVol d) * (2 + 2 * c * R * L ^ (d + 1) * M ^ 2 / Real.pi) + S_H)

/-- **Global `d`-Dim Calderón–Sylvester–Uhlmann Uniqueness (`d ≥ 3`).**
If two positive `C²` conductivities `γ₁, γ₂` agree with `1` outside `X ⊆ closedBall 0 R`, are
bounded in `[c_min, C_max]`, and have matching high-`s` harmonic CGO transforms for every `ξ ∈ ℝᵈ`,
then `γ₁ = γ₂` everywhere on `ℝᵈ`. -/
theorem calderon_sylvester_uhlmann_uniqueness_ND {m : ℕ} (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    {q₁ q₂ : LInfRd (m + 1) X}
    (hq₁_ae : (q₁ : Rd (m + 1) → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₁)
    (hq₂_ae : (q₂ : Rd (m + 1) → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₂)
    (hdata : ∀ ξ : Rd (m + 1), ∀ᶠ s in atTop,
      calderonCgoTransformND hd hX hR hXsub q₁ ξ s hRL =
        calderonCgoTransformND hd hX hR hXsub q₂ ξ s hRL) :
    γ₁ = γ₂ := by
  have hq_eq : q₁ = q₂ := calderon_potential_uniqueness_ND hd hX hR hXsub hRL hdata
  have hae_X : liouvillePotentialReal γ₁ =ᵐ[volume.restrict X] liouvillePotentialReal γ₂ :=
    hq₁_ae.symm.trans ((by rw [hq_eq] : (q₁ : Rd (m + 1) → ℂ) =ᵐ[volume.restrict X] q₂).trans
      hq₂_ae)
  have hae_vol : liouvillePotentialReal γ₁ =ᵐ[volume] liouvillePotentialReal γ₂ := by
    filter_upwards [(ae_restrict_iff' hX).mp hae_X] with x hx
    by_cases hxX : x ∈ X
    · exact hx hxX
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₁ h)),
        liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₂ h))]
  have hcont_q : ∀ {γ : Rd (m + 1) → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hpos => by
    unfold liouvillePotentialReal liouvillePotential
    have hs := contDiff_realCondSqrt hγ hpos
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
        (realCondSqrt γ))]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 _ j hs
    exact hl.div hs.continuous (realCondSqrt_ne_zero hpos)
  have hq_pt : ∀ x, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x :=
    congrFun ((hcont_q hγ₁ hγ₁pos).ae_eq_iff_eq volume (hcont_q hγ₂ hγ₂pos) |>.mp hae_vol)
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hbox_eq : ∀ x ∈ boxSetND b L, γ₁ x = γ₂ x :=
    liouville_potential_to_cond_uniqueness_ND b (by linarith) hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
      (fun x _ => hbnd x)
      (fun j y hy => by
        have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b j t y ∉ X := fun t ht hxX => by
          have hc := (closedBall_subset_boxSetND hRL b (hXsub hxX)) j
          have hball := hXsub hxX
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          have hinner : |⟪b j, boxPoint b j t y⟫| ≤ R := by
            calc |⟪b j, boxPoint b j t y⟫| ≤ ‖b j‖ * ‖boxPoint b j t y‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ 1 * R := by
                rw [b.orthonormal.1 j]; exact mul_le_mul_of_nonneg_left hball zero_le_one
              _ = R := one_mul R
          rw [boxPoint_inner_same, ht] at hinner
          linarith
        have h1 : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b j t y) = γ₂ (boxPoint b j t y) :=
          fun t ht => by
            have hn := hnot t ht
            have e1 : γ₁ (boxPoint b j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun x => γ₁ x - 1) fun h => hn (hsupp₁ h)
            have e2 : γ₂ (boxPoint b j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun x => γ₂ x - 1) fun h => hn (hsupp₂ h)
            linarith
        exact ⟨h1 (L / 2) (abs_of_pos (by linarith)),
          h1 (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
      (fun x _ => hq_pt x)
  funext x
  by_cases hx : x ∈ boxSetND b L
  · exact hbox_eq x hx
  · have hxX : x ∉ X := fun h => hx (closedBall_subset_boxSetND hRL b (hXsub h))
    have e1 : γ₁ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => γ₁ y - 1) fun h => hxX (hsupp₁ h)
    have e2 : γ₂ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => γ₂ y - 1) fun h => hxX (hsupp₂ h)
    linarith

/-- **Global `d`-Dim Calderón–Alessandrini–Novikov Closed-Form Logarithmic Stability (`d ≥ 3`).**
For positive `C²` conductivities `γ₁, γ₂` supported (as `γ_i - 1`) in `X ⊆ closedBall 0 R` with
bounds `[c_min, C_max]`, Liouville potential norms `‖q_i‖_∞ ≤ M`, and `H^α` energy `≤ S_H²`, if
their truncated harmonic CGO transforms are within `δ exp(c R s_δ)` on the Sobolev ball
`‖ζ‖ ≤ (log(1/δ))^{2/(2α+d)}` for `δ ∈ (0, alessandriniThreshold L 1 M c R]`, then
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ elemCalderonConstND d L R c M S_H c_min C_max (log(1/δ))^{-2α/(2α+d)}`. -/
theorem calderon_alessandrini_log_stability_ND {m : ℕ} (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L c M α S_H c_min C_max δ : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) (hRL : 2 * R < L)
    (hc : 0 < c) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L 1 M c R)
    {γ₁ γ₂ : Rd (m + 1) → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd : ∀ x ∈ boxSetND (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) L,
      c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    {q₁ q₂ : LInfRd (m + 1) X} (hq₁_le : ‖q₁‖ ≤ M) (hq₂_le : ‖q₂‖ ≤ M)
    (hq₁_ae : (q₁ : Rd (m + 1) → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₁)
    (hq₂_ae : (q₂ : Rd (m + 1) → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₂)
    (hsob₁_int : Integrable (fun ζ : Rd (m + 1) =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd (m + 1) =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT₂_meas : AEStronglyMeasurable (fun ξ : Rd (m + 1) =>
      calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub q₂ ξ
        (alessandriniSchedule c R δ) hRL) volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd (m + 1))
        ((Real.log (1 / δ)) ^ (2 / (2 * α + ((m + 1 : ℕ) : ℝ)))),
      ‖calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub q₂
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL -
        calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub q₁
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    Real.sqrt (∫ x in boxSetND (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) L,
        (γ₁ x - γ₂ x) ^ 2) ≤
      elemCalderonConstND (m + 1) L R c M S_H c_min C_max *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + ((m + 1 : ℕ) : ℝ)))) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hL : 0 < L := by linarith
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hc_le
  have hdpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let T₂ : Rd (m + 1) → ℂ := fun ξ =>
    calderonCgoTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub q₂ ξ
      (alessandriniSchedule c R δ) hRL
  obtain ⟨hmem₁, hrec₁⟩ := noisy_calderon_alessandrini_potential_L2_ND hd hX hR hXsub hM hα hSH
    hq₁_le hRL hc hδ0 hδ_le hsob₁_int hsob₁_le hT₂_meas hnoise
  obtain ⟨hmem₂, hrec₂⟩ := noisy_calderon_alessandrini_potential_L2_ND hd hX hR hXsub hM hα hSH
    hq₂_le hRL hc hδ0 hδ_le hsob₂_int hsob₂_le hT₂_meas (fun ζ _ => by
      simp only [sub_self, norm_zero]; positivity)
  let ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + ((m + 1 : ℕ) : ℝ)))
  let F_noisy : Rd (m + 1) → ℂ := fun ζ => T₂ ((2 * Real.pi) • ζ)
  let q₁L2 : L2R (m + 1) := (memLp_two_contrastExtND hX hR hXsub q₁).toLp (contrastExtND X q₁)
  let q₂L2 : L2R (m + 1) := (memLp_two_contrastExtND hX hR hXsub q₂).toLp (contrastExtND X q₂)
  let C₀ : ℝ := Real.sqrt (unitBallVol (m + 1)) *
    (2 + 2 * c * R * L ^ (m + 1 + 1) * M ^ 2 / Real.pi) + S_H
  let rate : ℝ := (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + ((m + 1 : ℕ) : ℝ))))
  have hq_L2_le : ‖q₁L2 - q₂L2‖ ≤ 2 * C₀ * rate := by
    have hsplit : q₁L2 - q₂L2 =
        (cgoBandlimitedReconND ρ F_noisy hmem₂ - q₂L2) -
        (cgoBandlimitedReconND ρ F_noisy hmem₁ - q₁L2) := by
      have : cgoBandlimitedReconND ρ F_noisy hmem₂ = cgoBandlimitedReconND ρ F_noisy hmem₁ := by
        unfold cgoBandlimitedReconND; congr 1
      rw [this]; abel
    rw [hsplit]
    calc _ ≤ ‖cgoBandlimitedReconND ρ F_noisy hmem₂ - q₂L2‖ +
            ‖cgoBandlimitedReconND ρ F_noisy hmem₁ - q₁L2‖ := norm_sub_le _ _
      _ ≤ C₀ * rate + C₀ * rate := add_le_add hrec₂ hrec₁
      _ = 2 * C₀ * rate := by ring
  have hq_int_le : Real.sqrt (∫ x in boxSetND b L,
      ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) ≤ ‖q₁L2 - q₂L2‖ := by
    have hae_q : ∀ᵐ x ∂volume,
        liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x =
          ((q₁L2 - q₂L2 : L2R (m + 1)) : Rd (m + 1) → ℂ) x := by
      have h1_ext : contrastExtND X q₁ =ᵐ[volume] liouvillePotentialReal γ₁ := by
        filter_upwards [(ae_restrict_iff' hX).mp hq₁_ae] with x hx
        by_cases hxX : x ∈ X
        · simpa [contrastExtND, hxX] using hx hxX
        · simp [contrastExtND, hxX,
            liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₁ h))]
      have h2_ext : contrastExtND X q₂ =ᵐ[volume] liouvillePotentialReal γ₂ := by
        filter_upwards [(ae_restrict_iff' hX).mp hq₂_ae] with x hx
        by_cases hxX : x ∈ X
        · simpa [contrastExtND, hxX] using hx hxX
        · simp [contrastExtND, hxX,
            liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₂ h))]
      filter_upwards [Lp.coeFn_sub q₁L2 q₂L2,
        (memLp_two_contrastExtND hX hR hXsub q₁).coeFn_toLp,
        (memLp_two_contrastExtND hX hR hXsub q₂).coeFn_toLp, h1_ext, h2_ext]
        with x hsub hx1 hx2 he1 he2
      rw [hsub, Pi.sub_apply, hx1, hx2, he1, he2]
    have hsq_le : ∫ x in boxSetND b L,
        ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2 ≤ ‖q₁L2 - q₂L2‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hcongr : ∫ x in boxSetND b L,
          ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2 =
          ∫ x in boxSetND b L, ‖((q₁L2 - q₂L2 : L2R (m + 1)) : Rd (m + 1) → ℂ) x‖ ^ 2 :=
        integral_congr_ae (ae_restrict_of_ae (hae_q.mono fun x hx => by dsimp only; rw [hx]))
      rw [hcongr]
      exact setIntegral_le_integral ((Lp.memLp (q₁L2 - q₂L2)).norm.integrable_sq)
        (Eventually.of_forall fun _ => sq_nonneg _)
    calc Real.sqrt (∫ x in boxSetND b L,
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2)
        ≤ Real.sqrt (‖q₁L2 - q₂L2‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = ‖q₁L2 - q₂L2‖ := Real.sqrt_sq (norm_nonneg _)
  have hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      γ₁ (boxPoint b j (L / 2) y) = γ₂ (boxPoint b j (L / 2) y) ∧
      γ₁ (boxPoint b j (-L / 2) y) = γ₂ (boxPoint b j (-L / 2) y) := by
    intro j y _
    have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b j t y ∉ X := fun t ht hxX => by
      have hball := hXsub hxX
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hinner : |⟪b j, boxPoint b j t y⟫| ≤ R :=
        (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 j, one_mul]; exact hball)
      rw [boxPoint_inner_same, ht] at hinner
      linarith
    have h1 : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b j t y) = γ₂ (boxPoint b j t y) := fun t ht => by
      have hn := hnot t ht
      have e1 : γ₁ (boxPoint b j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => γ₁ x - 1) fun h => hn (hsupp₁ h)
      have e2 : γ₂ (boxPoint b j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => γ₂ x - 1) fun h => hn (hsupp₂ h)
      linarith
    exact ⟨h1 (L / 2) (abs_of_pos (by linarith)),
      h1 (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hpoinc := liouville_potential_to_cond_L2_stability_ND b hL hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hbnd hbdry
  calc Real.sqrt (∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2)
      ≤ (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) *
          Real.sqrt (∫ x in boxSetND b L,
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) := hpoinc
    _ ≤ (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) * (2 * C₀ * rate) :=
        mul_le_mul_of_nonneg_left (hq_int_le.trans hq_L2_le) (by positivity)
    _ = elemCalderonConstND (m + 1) L R c M S_H c_min C_max * rate := by
        unfold elemCalderonConstND; dsimp only [C₀]
        field_simp [hdpos.ne', hc_min.ne']

end CalderonCGOND

/-! ### Section 5: DC (`k = 0`) 2D Calderón uniqueness & elementary log-stability via Bukhgeim -/

section Calderon2D

/-- 2D divergence-form conductivity operator `∇ · (γ ∇u)` on `ℂ`, transported via `toR2`. -/
def divCondOp2D (γ u : ℂ → ℂ) (z : ℂ) : ℂ :=
  divCondOpND (EuclideanSpace.basisFun (Fin 2) ℝ) (γ ∘ toR2.symm) (u ∘ toR2.symm) (toR2 z)

/-- 2D Calderón Liouville potential `V_γ = -Δ(√γ)/√γ` on `ℂ` (matching `(Δ + V) v = 0`). -/
def liouvillePotential2D (γ : ℂ → ℝ) (z : ℂ) : ℂ :=
  -(Δ (fun w => ((Real.sqrt (γ w) : ℝ) : ℂ)) z / ((Real.sqrt (γ z) : ℝ) : ℂ))

private theorem liouvillePotential2D_eq_neg_real {γ : ℂ → ℝ} (z : ℂ) :
    liouvillePotential2D γ z = -liouvillePotentialReal (γ ∘ toR2.symm) (toR2 z) := by
  unfold liouvillePotential2D liouvillePotentialReal liouvillePotential
  congr 1
  have h1 : realCondSqrt (γ ∘ toR2.symm) ∘ toR2 = fun w => ((Real.sqrt (γ w) : ℝ) : ℂ) := by
    ext w; simp [realCondSqrt]
  have hlap := laplacian_comp_linearIsometryEquiv toR2 (realCondSqrt (γ ∘ toR2.symm)) z
  rw [h1] at hlap
  rw [hlap]
  simp [realCondSqrt]

/-- **2D Liouville PDE Equivalence:** `∇ · (γ ∇u) = 0 ↔ Δ(√γ · u) + V_γ (√γ · u) = 0` on `ℂ`. -/
theorem divCondOp2D_real_eq_zero_iff {γ : ℂ → ℝ} {u : ℂ → ℂ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ z, 0 < γ z) (hu : ContDiff ℝ 2 u) (z : ℂ) :
    divCondOp2D (fun w => (γ w : ℂ)) u z = 0 ↔
      Δ (fun w => ((Real.sqrt (γ w) : ℝ) : ℂ) * u w) z +
        liouvillePotential2D γ z * (((Real.sqrt (γ z) : ℝ) : ℂ) * u z) = 0 := by
  unfold divCondOp2D
  have hγ' : ContDiff ℝ 2 (γ ∘ toR2.symm) := hγ.comp toR2.symm.contDiff
  have hu' : ContDiff ℝ 2 (u ∘ toR2.symm) := hu.comp toR2.symm.contDiff
  have hpos' : ∀ x, 0 < (γ ∘ toR2.symm) x := fun x => hγpos (toR2.symm x)
  change divCondOpND (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun y => ((γ ∘ toR2.symm) y : ℂ)) (u ∘ toR2.symm) (toR2 z) = 0 ↔ _
  rw [divCondOpND_real_eq_zero_iff (EuclideanSpace.basisFun (Fin 2) ℝ) hγ' hpos' hu' (toR2 z)]
  have hlap := laplacian_comp_linearIsometryEquiv toR2
    (fun y => realCondSqrt (γ ∘ toR2.symm) y * (u ∘ toR2.symm) y) z
  have hcomp : (fun y => realCondSqrt (γ ∘ toR2.symm) y * (u ∘ toR2.symm) y) ∘ toR2 =
      fun w => ((Real.sqrt (γ w) : ℝ) : ℂ) * u w := by
    ext w; simp [realCondSqrt]
  rw [hcomp] at hlap
  rw [← hlap, liouvillePotential2D_eq_neg_real]
  simp [realCondSqrt]

/-- **2D Liouville Potential-to-Conductivity `L²` Stability on `ℂ`:**
`∫_ℂ (γ₁ - γ₂)² ≤ (ρ² C_max² / c_min)² ∫_ℂ ‖V₁ - V₂‖²`. -/
theorem liouville_potential_to_cond_L2_sq_stability_2D {ρ c_min C_max : ℝ}
    (hρ : 0 < ρ) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : ℂ → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ z, 0 < γ₁ z) (hγ₂pos : ∀ z, 0 < γ₂ z)
    (hsupp₁ : tsupport (fun z => γ₁ z - 1) ⊆ disc ρ)
    (hsupp₂ : tsupport (fun z => γ₂ z - 1) ⊆ disc ρ)
    (hbnd : ∀ z, c_min ≤ γ₁ z ∧ γ₁ z ≤ C_max ∧ c_min ≤ γ₂ z ∧ γ₂ z ≤ C_max) :
    ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 ≤
      (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
        ∫ z : ℂ, ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let g₁ := γ₁ ∘ toR2.symm
  let g₂ := γ₂ ∘ toR2.symm
  have hg₁ : ContDiff ℝ 2 g₁ := hγ₁.comp toR2.symm.contDiff
  have hg₂ : ContDiff ℝ 2 g₂ := hγ₂.comp toR2.symm.contDiff
  have hdisc_box : ∀ x : Rd 2, ‖x‖ < ρ → x ∈ boxSetND b (2 * ρ) := fun x hx j => by
    have hi : |⟪b j, x⟫| < ρ := by
      calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [b.orthonormal.1 j, one_mul]
        _ < ρ := hx
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  have hbdry : ∀ (j : Fin 2) (y : Fin 1 → ℝ), y ∈ boxCube 1 (2 * ρ) →
      g₁ (boxPoint b j (2 * ρ / 2) y) = g₂ (boxPoint b j (2 * ρ / 2) y) ∧
      g₁ (boxPoint b j (-(2 * ρ) / 2) y) = g₂ (boxPoint b j (-(2 * ρ) / 2) y) := by
    intro j y _
    have hnot : ∀ t : ℝ, |t| = ρ → toR2.symm (boxPoint b j t y) ∉ disc ρ := fun t ht hm => by
      rw [disc, Metric.mem_ball, dist_zero_right, norm_toR2_symm] at hm
      have hi : |⟪b j, boxPoint b j t y⟫| ≤ ‖boxPoint b j t y‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 j, one_mul])
      rw [boxPoint_inner_same, ht] at hi
      linarith
    have h1 : ∀ t : ℝ, |t| = ρ → g₁ (boxPoint b j t y) = g₂ (boxPoint b j t y) := fun t ht => by
      have hn := hnot t ht
      have e1 : γ₁ (toR2.symm (boxPoint b j t y)) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) fun h => hn (hsupp₁ h)
      have e2 : γ₂ (toR2.symm (boxPoint b j t y)) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) fun h => hn (hsupp₂ h)
      dsimp only [g₁, g₂, Function.comp_apply]; linarith
    exact ⟨h1 (2 * ρ / 2) (by rw [show 2 * ρ / 2 = ρ by ring, abs_of_pos hρ]),
      h1 (-(2 * ρ) / 2) (by rw [show -(2 * ρ) / 2 = -ρ by ring, abs_neg, abs_of_pos hρ])⟩
  have hmain := liouville_potential_to_cond_L2_sq_stability_ND (m := 1) b (by linarith : 0 < 2 * ρ)
    hc_min hc_le hg₁ hg₂ (fun x => hγ₁pos _) (fun x => hγ₂pos _) (fun x _ => hbnd _) hbdry
  have hconst : (2 * ρ) ^ 2 * C_max ^ 2 / (2 * ((1 + 1 : ℕ) : ℝ) * c_min) =
      ρ ^ 2 * C_max ^ 2 / c_min := by push_cast; ring
  rw [hconst] at hmain
  have hlhs : ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 = ∫ x in boxSetND b (2 * ρ), (g₁ x - g₂ x) ^ 2 := by
    have h1 : ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 = ∫ x : Rd 2, (g₁ x - g₂ x) ^ 2 := by
      have hmp := measurePreserving_toR2.integral_comp toR2.toHomeomorph.measurableEmbedding
        (fun x : Rd 2 => (g₁ x - g₂ x) ^ 2)
      simpa only [g₁, g₂, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hmp
    rw [h1, ← integral_indicator (measurableSet_boxSetND b (2 * ρ))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b (2 * ρ)
    · simp [hx]
    · have hge : ρ ≤ ‖x‖ := by
        by_contra hlt; push Not at hlt; exact hx (hdisc_box x hlt)
      have hn : toR2.symm x ∉ disc ρ := by
        rw [disc, Metric.mem_ball, dist_zero_right, norm_toR2_symm]; linarith
      have e1 : γ₁ (toR2.symm x) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) fun h => hn (hsupp₁ h)
      have e2 : γ₂ (toR2.symm x) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) fun h => hn (hsupp₂ h)
      simp [hx, g₁, g₂, show γ₁ (toR2.symm x) - γ₂ (toR2.symm x) = 0 by linarith]
  have hrhs : ∫ x in boxSetND b (2 * ρ),
      ‖liouvillePotentialReal g₁ x - liouvillePotentialReal g₂ x‖ ^ 2 =
      ∫ z : ℂ, ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 := by
    have hmp := measurePreserving_toR2.integral_comp toR2.toHomeomorph.measurableEmbedding
      (fun x : Rd 2 => ‖liouvillePotentialReal g₁ x - liouvillePotentialReal g₂ x‖ ^ 2)
    have h1 : ∫ x in boxSetND b (2 * ρ),
        ‖liouvillePotentialReal g₁ x - liouvillePotentialReal g₂ x‖ ^ 2 =
        ∫ x : Rd 2, ‖liouvillePotentialReal g₁ x - liouvillePotentialReal g₂ x‖ ^ 2 := by
      rw [← integral_indicator (measurableSet_boxSetND b (2 * ρ))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ boxSetND b (2 * ρ)
      · simp [hx]
      · have hge : ρ ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt; exact hx (hdisc_box x hlt)
        have hn : toR2.symm x ∉ disc ρ := by
          rw [disc, Metric.mem_ball, dist_zero_right, norm_toR2_symm]; linarith
        have hns1 : x ∉ tsupport (fun y => g₁ y - 1) := fun h => hn (by
          have hmem : toR2.symm x ∈ tsupport (fun z => γ₁ z - 1) := by
            have := tsupport_comp_subset_preimage (fun z => γ₁ z - 1) toR2.symm.continuous
            exact this h
          exact hsupp₁ hmem)
        have hns2 : x ∉ tsupport (fun y => g₂ y - 1) := fun h => hn (by
          have hmem : toR2.symm x ∈ tsupport (fun z => γ₂ z - 1) := by
            have := tsupport_comp_subset_preimage (fun z => γ₂ z - 1) toR2.symm.continuous
            exact this h
          exact hsupp₂ hmem)
        simp [hx, liouvillePotentialReal_eq_zero_of_notMem_tsupport hns1,
          liouvillePotentialReal_eq_zero_of_notMem_tsupport hns2]
    rw [h1, ← hmp]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e1 := liouvillePotential2D_eq_neg_real (γ := γ₁) z
    have e2 := liouvillePotential2D_eq_neg_real (γ := γ₂) z
    dsimp only
    rw [e1, e2, show -liouvillePotentialReal g₁ (toR2 z) - -liouvillePotentialReal g₂ (toR2 z) =
        -(liouvillePotentialReal g₁ (toR2 z) - liouvillePotentialReal g₂ (toR2 z)) by ring,
      norm_neg]
  rw [hlhs, ← hrhs]
  exact hmain

/-- **2D Calderón Uniqueness via Bukhgeim (Lipschitz Liouville Potentials).** -/
theorem calderon_bukhgeim_uniqueness_2D {ρ c_min C_max : ℝ}
    (hρ : 0 < ρ) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : ℂ → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ z, 0 < γ₁ z) (hγ₂pos : ∀ z, 0 < γ₂ z)
    (hsupp₁ : tsupport (fun z => γ₁ z - 1) ⊆ disc ρ)
    (hsupp₂ : tsupport (fun z => γ₂ z - 1) ⊆ disc ρ)
    (hbnd : ∀ z, c_min ≤ γ₁ z ∧ γ₁ z ≤ C_max ∧ c_min ≤ γ₂ z ∧ γ₂ z ≤ C_max)
    (hV₁ : IsLipc ρ (liouvillePotential2D γ₁)) (hV₂ : IsLipc ρ (liouvillePotential2D γ₂))
    (hdata : ExteriorDataSubset ρ (liouvillePotential2D γ₁) (liouvillePotential2D γ₂)) :
    γ₁ = γ₂ := by
  have hVeq : liouvillePotential2D γ₁ = liouvillePotential2D γ₂ :=
    eq_of_exteriorDataSubset_of_isLipc hρ hV₁ hV₂ hdata
  have hsq := liouville_potential_to_cond_L2_sq_stability_2D hρ hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
    hsupp₁ hsupp₂ hbnd
  rw [hVeq] at hsq
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero] at hsq
  have hcont : Continuous (fun z => (γ₁ z - γ₂ z) ^ 2) := (hγ₁.continuous.sub hγ₂.continuous).pow 2
  have hcs : HasCompactSupport (fun z => (γ₁ z - γ₂ z) ^ 2) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
      have hn : z ∉ disc ρ := fun h => hz (Metric.ball_subset_closedBall h)
      have e1 : γ₁ z - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) fun h => hn (hsupp₁ h)
      have e2 : γ₂ z - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) fun h => hn (hsupp₂ h)
      simp [show γ₁ z - γ₂ z = 0 by linarith]
  have hint0 : ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 = 0 :=
    le_antisymm hsq (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (hcont.integrable_of_hasCompactSupport hcs)).mp hint0
  have h0 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  funext z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun h0 z))

theorem cgoThreshold_le_elem {ρ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    cgoThreshold ρ M ≤ elemCgoThreshold ρ M := by
  unfold cgoThreshold elemCgoThreshold
  refine max_le_max_left 1 ?_
  have ht := thresholdConst_le_elem hρ
  have ht0 := thresholdConst_nonneg hρ
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 11

/-- Elementary noise threshold for 2D Calderón–Bukhgeim log-stability. -/
def elemCalderonThreshold2D (ρ M c : ℝ) : ℝ :=
  Real.exp (-2 * c * elemCgoThreshold ρ M)

/-- Elementary closed-form constant for 2D Calderón–Bukhgeim log-stability. -/
def elemCalderonConst2D (ρ C M c c_min C_max : ℝ) : ℝ :=
  (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
    (32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 +
      64 * Real.pi * ρ ^ 3 * (2 * C) ^ 2 / Real.sqrt (2 / Real.pi)) *
    (2 * c) ^ (2 / 11 : ℝ)

/-- **2D Calderón–Bukhgeim Elementary Closed-Form Log-Stability:**
`∫_ℂ (γ₁ - γ₂)² ≤ elemCalderonConst2D ρ C M c c_min C_max · (log(1/δ))^{-(2/11)}`. -/
theorem calderon_bukhgeim_log_stability_2D {ρ c c_min C_max δ : ℝ} (C M : ℝ≥0)
    (hρ : 0 < ρ) (hc : 0 < c) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : ℂ → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ z, 0 < γ₁ z) (hγ₂pos : ∀ z, 0 < γ₂ z)
    (hsupp₁ : tsupport (fun z => γ₁ z - 1) ⊆ disc ρ)
    (hsupp₂ : tsupport (fun z => γ₂ z - 1) ⊆ disc ρ)
    (hbnd : ∀ z, c_min ≤ γ₁ z ∧ γ₁ z ≤ C_max ∧ c_min ≤ γ₂ z ∧ γ₂ z ≤ C_max)
    (hV₁ : IsLipB ρ C M (liouvillePotential2D γ₁))
    (hV₂ : IsLipB ρ C M (liouvillePotential2D γ₂))
    (hδ0 : 0 < δ) (hδ_le : δ ≤ elemCalderonThreshold2D ρ M c)
    (hpair : let τ := Real.log (1 / δ) / (2 * c)
      let h1m := hV₁.lipschitz.continuous.measurable
      let hW := (hV₂.conj).lipschitz.continuous.measurable
      ∀ z₀ : ℂ, |z₀.re| ≤ ρ → |z₀.im| ≤ ρ → ∃ r₁ r₂ : Lp ℂ 2 (μD ρ),
        r₁ = cgoOp h1m hV₁.bound ρ z₀ τ (oneLp ρ + r₁) ∧
        r₂ = cgoOp hW hV₂.conj.bound ρ z₀ (-τ) (oneLp ρ + r₂) ∧
        ‖∫ z, (liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z) *
            bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ‖ ≤
          δ * Real.exp (c * τ)) :
    ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 ≤
      elemCalderonConst2D ρ C M c c_min C_max * (Real.log (1 / δ)) ^ (-(2 / 11 : ℝ)) := by
  let τ : ℝ := Real.log (1 / δ) / (2 * c)
  have hlog_ge : 2 * c * elemCgoThreshold ρ M ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ0 hδ_le
    unfold elemCalderonThreshold2D at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hτ_ge_elem : elemCgoThreshold ρ M ≤ τ := by
    dsimp only [τ]; rw [le_div_iff₀ (by positivity : 0 < 2 * c)]; linarith
  have hτ_ge_cgo : cgoThreshold ρ M ≤ τ :=
    (cgoThreshold_le_elem hρ.le M.2).trans hτ_ge_elem
  have hτ1 : 1 ≤ τ := (one_le_cgoThreshold ρ M).trans hτ_ge_cgo
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hlog_pos : 0 < Real.log (1 / δ) := by
    dsimp only [τ] at hτ0; linarith [(div_pos_iff_of_pos_right (by positivity : 0 < 2 * c)).mp hτ0]
  have hη_le : δ * Real.exp (c * τ) ≤ (2 / c ^ 2) * τ ^ (-(12 / 11 : ℝ)) := by
    have hδ_eq : δ = Real.exp (-(2 * c * τ)) := by
      have h1 : 2 * c * τ = Real.log (1 / δ) := by dsimp only [τ]; field_simp [hc.ne']
      rw [h1, one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hprod : δ * Real.exp (c * τ) = Real.exp (-(c * τ)) := by
      rw [hδ_eq, ← Real.exp_add]; congr 1; ring
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hτ0.le) 3
    have hquad : (c * τ) ^ 2 / 2 ≤ Real.exp (c * τ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      have : 0 ≤ c * τ := by positivity
      norm_num at hsum
      linarith
    have hpow : τ ^ (-(2 : ℝ)) ≤ τ ^ (-(12 / 11 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by norm_num)
    rw [hprod, Real.exp_neg]
    calc (Real.exp (c * τ))⁻¹ ≤ ((c * τ) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hquad
      _ = (2 / c ^ 2) * (τ ^ 2)⁻¹ := by field_simp [hc.ne', hτ0.ne']
      _ = (2 / c ^ 2) * τ ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hτ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (2 / c ^ 2) * τ ^ (-(12 / 11 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hbukh := integral_norm_sq_le_of_pairing_explicit hρ C M
    (liouvillePotential2D γ₁) (liouvillePotential2D γ₂) hV₁ hV₂
    hV₁.lipschitz.continuous.measurable hV₁.bound
    hV₂.conj.lipschitz.continuous.measurable hV₂.conj.bound τ hτ_ge_cgo (δ * Real.exp (c * τ)) hpair
  have hD_le := pairConst_le_elem hρ.le C M.2
  have hD0 : 0 ≤ pairConst ρ C M := pairConst_nonneg hρ.le C M.2
  have hV_sq : ∫ z : ℂ, ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 ≤
      (32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 +
        64 * Real.pi * ρ ^ 3 * (2 * (C : ℝ)) ^ 2 / Real.sqrt (2 / Real.pi)) *
        τ ^ (-(2 / 11 : ℝ)) := by
    have hterm1 : 8 * ρ ^ 2 *
        (2 * τ / Real.pi * (δ * Real.exp (c * τ) + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)))) ^ 2 ≤
        32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 *
          τ ^ (-(2 / 11 : ℝ)) := by
      have hinner : δ * Real.exp (c * τ) + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)) ≤
          (2 / c ^ 2 + elemPairConst ρ C M) * τ ^ (-(12 / 11 : ℝ)) := by
        have hD_pow := mul_le_mul_of_nonneg_right hD_le (Real.rpow_nonneg hτ0.le (-(12 / 11 : ℝ)))
        rw [add_mul]
        exact add_le_add hη_le hD_pow
      have hpow_mul : (τ * τ ^ (-(12 / 11 : ℝ))) ^ 2 = τ ^ (-(2 / 11 : ℝ)) := by
        rw [← Real.rpow_one_add' hτ0.le (by norm_num : (1 : ℝ) + -(12 / 11) ≠ 0),
          ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
        norm_num
      have hnn_in : 0 ≤ δ * Real.exp (c * τ) + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)) := by
        positivity
      calc 8 * ρ ^ 2 * (2 * τ / Real.pi *
              (δ * Real.exp (c * τ) + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)))) ^ 2
          ≤ 8 * ρ ^ 2 * (2 * τ / Real.pi *
              ((2 / c ^ 2 + elemPairConst ρ C M) * τ ^ (-(12 / 11 : ℝ)))) ^ 2 := by
            gcongr
        _ = 32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 *
              (τ * τ ^ (-(12 / 11 : ℝ))) ^ 2 := by ring
        _ = 32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 *
              τ ^ (-(2 / 11 : ℝ)) := by rw [hpow_mul]
    have hterm2 : 64 * Real.pi * ρ ^ 3 * ((C + C : ℝ≥0) : ℝ) ^ 2 / Real.sqrt (2 / Real.pi) /
        Real.sqrt τ ≤
        64 * Real.pi * ρ ^ 3 * (2 * (C : ℝ)) ^ 2 / Real.sqrt (2 / Real.pi) *
          τ ^ (-(2 / 11 : ℝ)) := by
      have hC2 : ((C + C : ℝ≥0) : ℝ) = 2 * (C : ℝ) := by push_cast; ring
      have hsq : (Real.sqrt τ)⁻¹ ≤ τ ^ (-(2 / 11 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ0.le]
        exact Real.rpow_le_rpow_of_exponent_le hτ1 (by norm_num)
      rw [hC2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hτ_rate : τ ^ (-(2 / 11 : ℝ)) =
      (2 * c) ^ (2 / 11 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 11 : ℝ)) := by
    dsimp only [τ]
    rw [Real.div_rpow hlog_pos.le (by positivity : 0 ≤ 2 * c), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : 0 ≤ 2 * c), neg_neg, mul_comm]
  have hpoinc := liouville_potential_to_cond_L2_sq_stability_2D hρ hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hsupp₁ hsupp₂ hbnd
  calc ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2
      ≤ (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
          ∫ z : ℂ, ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 := hpoinc
    _ ≤ (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
          ((32 * ρ ^ 2 / Real.pi ^ 2 * (2 / c ^ 2 + elemPairConst ρ C M) ^ 2 +
            64 * Real.pi * ρ ^ 3 * (2 * (C : ℝ)) ^ 2 / Real.sqrt (2 / Real.pi)) *
            τ ^ (-(2 / 11 : ℝ))) := mul_le_mul_of_nonneg_left hV_sq (sq_nonneg _)
    _ = elemCalderonConst2D ρ C M c c_min C_max * (Real.log (1 / δ)) ^ (-(2 / 11 : ℝ)) := by
        rw [hτ_rate]; unfold elemCalderonConst2D; ring

end Calderon2D

/-! ### Section 6: AC / Helmholtz conductivity tomography & unified 7-clause capstone -/

section ACCalderonAndCapstone

/-- Effective `d`-dim Helmholtz contrast `η_γ(x) = -(k²)⁻¹ q_γ(x)` for AC conductivity EIT. -/
def acCondContrastND {d : ℕ} (k : ℝ) (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  -((k ^ 2 : ℝ) : ℂ)⁻¹ * liouvillePotentialReal γ x

/-- **AC / Helmholtz Conductivity-to-Contrast Equivalence (`d ≥ 1`, `k ≠ 0`):**
`∇·(γ ∇u) + k² γ u = 0 ↔ Δ(√γ · u) + k² (1 + η_γ)(√γ · u) = 0`. -/
theorem divCondOpND_helmholtz_contrast_iff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {k : ℝ} (hk : k ≠ 0) {γ : Rd d → ℝ} {u : Rd d → ℂ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) (hu : ContDiff ℝ 2 u) (x : Rd d) :
    divCondOpND b (fun y => (γ y : ℂ)) u x + (k : ℂ) ^ 2 * (γ x : ℂ) * u x = 0 ↔
      laplacian (fun y => realCondSqrt γ y * u y) x +
        (k : ℂ) ^ 2 * (1 + acCondContrastND k γ x) * (realCondSqrt γ x * u x) = 0 := by
  rw [divCondOpND_helmholtz_real_eq_zero_iff b hγ hγpos hu k x]
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk)
  have heq : (k : ℂ) ^ 2 * (1 + acCondContrastND k γ x) * (realCondSqrt γ x * u x) =
      (k : ℂ) ^ 2 * (realCondSqrt γ x * u x) +
        (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) := by
    unfold acCondContrastND
    field_simp [hk2]
    push_cast
    ring
  rw [heq, add_assoc]

/-- Effective 2D Helmholtz contrast `η_γ(z) = (k²)⁻¹ V_γ(z)` for AC conductivity tomography. -/
def acCondContrast2D (k : ℝ) (γ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ)⁻¹ * liouvillePotential2D γ z

/-- **2D AC / Helmholtz Conductivity Elementary Closed-Form Log-Stability:** wires
`ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary` through the Liouville
potential-to-conductivity stability bound. -/
theorem ac_calderon_2D_elem_log_stability {k ρ c_min C_max δ : ℝ} (L M : ℝ≥0)
    (hk : 0 < k) (hρ : 0 < ρ) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : ℂ → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ z, 0 < γ₁ z) (hγ₂pos : ∀ z, 0 < γ₂ z)
    (hsupp₁ : tsupport (fun z => γ₁ z - 1) ⊆ disc ρ)
    (hsupp₂ : tsupport (fun z => γ₂ z - 1) ⊆ disc ρ)
    (hbnd : ∀ z, c_min ≤ γ₁ z ∧ γ₁ z ≤ C_max ∧ c_min ≤ γ₂ z ∧ γ₂ z ≤ C_max)
    (hη₁ : IsLipc ρ (acCondContrast2D k γ₁)) (hη₂ : IsLipc ρ (acCondContrast2D k γ₂))
    (hL₁ : LipschitzWith L (acCondContrast2D k γ₁))
    (hL₂ : LipschitzWith L (acCondContrast2D k γ₂))
    (hM₁ : ∀ z, ‖acCondContrast2D k γ₁ z‖ ≤ M) (hM₂ : ∀ z, ‖acCondContrast2D k γ₂ z‖ ≤ M)
    (hp₁ : ∀ z, 0 ≤ (acCondContrast2D k γ₁ z).im) (hp₂ : ∀ z, 0 ≤ (acCondContrast2D k γ₂ z).im)
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M)
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k (contrastLp ρ (acCondContrast2D k γ₁))
          (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
            (contrastLp ρ (acCondContrast2D k γ₁)) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ (acCondContrast2D k γ₂))
          (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
            (contrastLp ρ (acCondContrast2D k γ₂)) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
        δ) :
    ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2 ≤
      (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 * k ^ 4 *
        elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hk2_ne : ((k ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos hk 2).ne'
  have hscale : ∀ z : ℂ,
      ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 =
        k ^ 4 * ‖acCondContrast2D k γ₁ z - acCondContrast2D k γ₂ z‖ ^ 2 := fun z => by
    have heq : liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z =
        ((k ^ 2 : ℝ) : ℂ) * (acCondContrast2D k γ₁ z - acCondContrast2D k γ₂ z) := by
      unfold acCondContrast2D; field_simp [hk2_ne]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hk 2).le, mul_pow]
    ring
  have hpoinc := liouville_potential_to_cond_L2_sq_stability_2D hρ hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hsupp₁ hsupp₂ hbnd
  have helem := integral_norm_sq_sub_le_log_rate_elementary hk hρ L M hη₁ hη₂ hL₁ hL₂ hM₁ hM₂
    hp₁ hp₂ hδ hδ₀ hdata
  calc ∫ z : ℂ, (γ₁ z - γ₂ z) ^ 2
      ≤ (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
          ∫ z : ℂ, ‖liouvillePotential2D γ₁ z - liouvillePotential2D γ₂ z‖ ^ 2 := hpoinc
    _ = (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
          (k ^ 4 * ∫ z : ℂ, ‖acCondContrast2D k γ₁ z - acCondContrast2D k γ₂ z‖ ^ 2) := by
        simp_rw [hscale, integral_const_mul]
    _ ≤ (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 *
          (k ^ 4 * (elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left helem (by positivity)) (sq_nonneg _)
    _ = (ρ ^ 2 * C_max ^ 2 / c_min) ^ 2 * k ^ 4 *
          elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by ring

/-- **Unified 7-Clause Calderón Inverse Conductivity / EIT Closed-Form Capstone (`d ≥ 3` & 2D):**
1. Exact DC and AC Liouville PDE equivalences (`∇·(γ ∇u) = 0`, `∇·(γ ∇u) + k² γ u = 0`).
2. Exact conductivity Alessandrini identity & boundary DtN transfer under Liouville transform.
3. Closed-form `d`-dim Liouville potential-to-conductivity `L²` stability and uniqueness.
4. Global DC `d ≥ 3` Calderón–Sylvester–Uhlmann uniqueness.
5. Global DC `d ≥ 3` Calderón–Alessandrini–Novikov closed-form logarithmic stability.
6. Global DC 2D Calderón–Bukhgeim uniqueness.
7. Elementary closed-form 2D DC Calderón–Bukhgeim and 2D AC Helmholtz EIT log-stability. -/
theorem calderon_eit_closed_form_capstone :
    (∀ {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {γ : Rd d → ℝ} {u : Rd d → ℂ},
      ContDiff ℝ 2 γ → (∀ x, 0 < γ x) → ContDiff ℝ 2 u → ∀ x : Rd d,
      (divCondOpND b (fun y => (γ y : ℂ)) u x = 0 ↔
        laplacian (fun y => realCondSqrt γ y * u y) x +
          (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) = 0) ∧
      (∀ k : ℝ, divCondOpND b (fun y => (γ y : ℂ)) u x + (k : ℂ) ^ 2 * (γ x : ℂ) * u x = 0 ↔
        laplacian (fun y => realCondSqrt γ y * u y) x +
          (k : ℂ) ^ 2 * (realCondSqrt γ x * u x) +
          (-liouvillePotentialReal γ x) * (realCondSqrt γ x * u x) = 0)) ∧
    (∀ {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ}, 0 < L →
      (∀ {γ₁ γ₂ u₁ u₂ : Rd (m + 1) → ℂ}, ContDiff ℝ 2 γ₁ → ContDiff ℝ 2 γ₂ →
        ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
        (∀ x ∈ boxSetND b L, divCondOpND b γ₁ u₁ x = 0) →
        (∀ x ∈ boxSetND b L, divCondOpND b γ₂ u₂ x = 0) →
        ∫ x in boxSetND b L,
            (γ₁ x - γ₂ x) * ∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x =
          boxCondOutwardFluxND b L γ₁ u₂ u₁ - boxCondOutwardFluxND b L γ₂ u₁ u₂) ∧
      (∀ {s₁ s₂ u₁ u₂ : Rd (m + 1) → ℂ}, ContDiff ℝ 2 s₁ → ContDiff ℝ 2 s₂ →
        ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
        (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
          s₁ (boxPoint b j (L / 2) y) = s₂ (boxPoint b j (L / 2) y) ∧
          s₁ (boxPoint b j (-L / 2) y) = s₂ (boxPoint b j (-L / 2) y)) →
        (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
          dirDeriv b j s₁ (boxPoint b j (L / 2) y) = dirDeriv b j s₂ (boxPoint b j (L / 2) y) ∧
          dirDeriv b j s₁ (boxPoint b j (-L / 2) y) =
            dirDeriv b j s₂ (boxPoint b j (-L / 2) y)) →
        boxBoundaryFluxND b L (fun x => s₁ x * u₁ x) (fun x => s₂ x * u₂ x) =
          boxCondOutwardFluxND b L (fun x => s₂ x ^ 2) u₁ u₂ -
            boxCondOutwardFluxND b L (fun x => s₁ x ^ 2) u₂ u₁)) ∧
    (∀ {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ},
      0 < L → 0 < c_min → c_min ≤ C_max →
      ∀ {γ₁ γ₂ : Rd (m + 1) → ℝ}, ContDiff ℝ 2 γ₁ → ContDiff ℝ 2 γ₂ →
      (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
      (∀ x ∈ boxSetND b L, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) →
      (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
        γ₁ (boxPoint b j (L / 2) y) = γ₂ (boxPoint b j (L / 2) y) ∧
        γ₁ (boxPoint b j (-L / 2) y) = γ₂ (boxPoint b j (-L / 2) y)) →
      (Real.sqrt (∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2) ≤
        (L ^ 2 * C_max ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * c_min)) *
          Real.sqrt (∫ x in boxSetND b L,
            ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2)) ∧
      ((∀ x ∈ boxSetND b L, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x) →
        ∀ x ∈ boxSetND b L, γ₁ x = γ₂ x)) ∧
    type_of% @calderon_sylvester_uhlmann_uniqueness_ND ∧
    type_of% @calderon_alessandrini_log_stability_ND ∧
    type_of% @calderon_bukhgeim_uniqueness_2D ∧
    (type_of% @calderon_bukhgeim_log_stability_2D ∧
      type_of% @ac_calderon_2D_elem_log_stability) :=
  ⟨fun {_} b {_ _} hγ hγpos hu x =>
    ⟨divCondOpND_real_eq_zero_iff b hγ hγpos hu x,
     fun k => divCondOpND_helmholtz_real_eq_zero_iff b hγ hγpos hu k x⟩,
   fun {_} b {_} hL =>
    ⟨fun {_ _ _ _} hγ₁ hγ₂ hu₁ hu₂ hp1 hp2 =>
        box_cond_alessandrini_identity_ND b hL hγ₁ hγ₂ hu₁ hu₂ hp1 hp2,
     fun {_ _ _ _} hs₁ hs₂ hu₁ hu₂ hse hdse =>
        boxBoundaryFluxND_liouville_eq b _ hs₁ hs₂ hu₁ hu₂ hse hdse⟩,
   fun {_} b {_ _ _} hL hcm hcl {_ _} hγ₁ hγ₂ hp₁ hp₂ hbnd hbdry =>
    ⟨liouville_potential_to_cond_L2_stability_ND b hL hcm hcl hγ₁ hγ₂ hp₁ hp₂ hbnd hbdry,
     fun hq => liouville_potential_to_cond_uniqueness_ND b hL hcm hcl hγ₁ hγ₂ hp₁ hp₂ hbnd hbdry
       hq⟩,
   @calderon_sylvester_uhlmann_uniqueness_ND,
   @calderon_alessandrini_log_stability_ND,
   @calderon_bukhgeim_uniqueness_2D,
   ⟨@calderon_bukhgeim_log_stability_2D, @ac_calderon_2D_elem_log_stability⟩⟩

end ACCalderonAndCapstone

end MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
