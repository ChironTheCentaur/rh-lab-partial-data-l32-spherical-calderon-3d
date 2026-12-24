/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D

/-!
# AH80 rung 7c, R5 piece T2: the Schrödinger form under a Kelvin inversion (ℝ³)

With `T = kelvinH1` (piece T1), `k = R / ‖y - a‖`, `q̃ = k⁴ · q ∘ I`:

* **potential term:** `∫_{I⁻¹Ω} q̃ (T u)₀ (T v)₀ = ∫_Ω q u₀ v₀`;
* **gradient term on `H¹₀`:** `⟪∇ T u, ∇ T v⟫_{I⁻¹Ω} = ⟪∇ u, ∇ v⟫_Ω` when `u ∈ H10Dom Ω`.

Both rest on the pointwise jet identity `grad_pointwise` (with `w = (y - a)/‖y - a‖²`)
```
  ∇ũ · ∇ṽ = (R/r)⁶ ⟨g, h⟩ - (ũ ∇ṽ · w + ṽ ∇ũ · w + ũ ṽ |w|²),
```
whose bracket integrates to zero against `H¹₀` by the weak-derivative identity of `T v`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin kelvin_ne norm_kelvin_sub contDiffAt_kelvin contDiffAt_kAmp
    kelvinD fderiv_kelvin_apply kAmp_sq_mul_norm_sq)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (ibpTestVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — The pointwise jet identity -/

section Pointwise

variable {a : E3} {R : ℝ}

/-- `w(y) = (y - a) / ‖y - a‖²`, coordinate `j`; `∇k = -k w`. -/
def wv (a y : E3) (j : Fin 3) : ℝ := kAmp a y ^ 2 * (y - a) j

/-- `sU = ⟨g, y - a⟩`. -/
def sJ (a y : E3) (U : EuclideanSpace ℝ (Fin 4)) : ℝ := ∑ i : Fin 3, U i.succ * (y - a) i

theorem mulJet_pullJet_zero (U : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    mulJet a R (pullJet a R U y) y 0 = R * kAmp a y * U 0 := by
  simp [mulJet, pullJet, kel]

theorem mulJet_pullJet_succ {y : E3} (hy : y ≠ a) (U : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    mulJet a R (pullJet a R U y) y j.succ = R * kAmp a y ^ 3 *
      (R ^ 2 * U j.succ - (2 * R ^ 2 * kAmp a y ^ 2 * sJ a y U + U 0) * (y - a) j) := by
  simp only [mulJet, pullJet, PiLp.toLp_apply, Fin.cases_zero, Fin.cases_succ, gradVec_kel hy,
    kel, kelvinD, sJ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.sum_univ_three, conj_trivial]
  fin_cases j <;> simp <;> ring

/-- **Pointwise gradient identity.** For `y ≠ a`, `Ũ = G_y U`, `Ṽ = G_y V`:
`∇ũ · ∇ṽ = (R/r)⁶ ⟨g, h⟩ - Σⱼ (ũ ∂ⱼṽ wⱼ + ṽ ∂ⱼũ wⱼ + ũ ṽ wⱼ²)`. -/
theorem grad_pointwise {y : E3} (hy : y ≠ a) (U V : EuclideanSpace ℝ (Fin 4)) :
    ∑ j : Fin 3, mulJet a R (pullJet a R U y) y j.succ * mulJet a R (pullJet a R V y) y j.succ =
      (R / ‖y - a‖) ^ 6 * ∑ i : Fin 3, U i.succ * V i.succ -
        ∑ j : Fin 3, (mulJet a R (pullJet a R U y) y 0 * mulJet a R (pullJet a R V y) y j.succ *
            wv a y j +
          mulJet a R (pullJet a R V y) y 0 * mulJet a R (pullJet a R U y) y j.succ * wv a y j +
          mulJet a R (pullJet a R U y) y 0 * mulJet a R (pullJet a R V y) y 0 *
            (wv a y j * wv a y j)) := by
  have hrel := kAmp_sq_mul_norm_sq hy
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three] at hrel
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at hrel
  have hJ : (R / ‖y - a‖) ^ 6 = R ^ 6 * kAmp a y ^ 6 := by
    simp only [kAmp]; rw [div_eq_mul_inv, mul_pow]
  rw [hJ]
  simp only [mulJet_pullJet_zero, mulJet_pullJet_succ hy, wv]
  generalize hsU : sJ a y U = sU
  generalize hsV : sJ a y V = sV
  have eU : sU = U (Fin.succ 0) * (y 0 - a 0) + U (Fin.succ 1) * (y 1 - a 1) +
      U (Fin.succ 2) * (y 2 - a 2) := by
    rw [← hsU]; simp [sJ, Fin.sum_univ_three]
  have eV : sV = V (Fin.succ 0) * (y 0 - a 0) + V (Fin.succ 1) * (y 1 - a 1) +
      V (Fin.succ 2) * (y 2 - a 2) := by
    rw [← hsV]; simp [sJ, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, PiLp.sub_apply]
  subst eU eV
  linear_combination 4 * R ^ 6 * kAmp a y ^ 8 *
    (U (Fin.succ 0) * (y 0 - a 0) + U (Fin.succ 1) * (y 1 - a 1) + U (Fin.succ 2) * (y 2 - a 2)) *
    (V (Fin.succ 0) * (y 0 - a 0) + V (Fin.succ 1) * (y 1 - a 1) + V (Fin.succ 2) * (y 2 - a 2)) *
      hrel

end Pointwise

/-! ## Section 2 — The potential term -/

section Potential

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- Change of variables with the Jacobian: `∫_{I⁻¹Ω} J · F ∘ I = ∫_Ω F`. -/
theorem integral_jac_comp_kelvin (h : KelvinDom a R Ω) (F : E3 → ℝ) :
    ∫ y, (R / ‖y - a‖) ^ 6 * F (kelvin a R y) ∂(μDom (kelvin a R ⁻¹' Ω)) =
      ∫ x, F x ∂(μDom Ω) := by
  change ∫ y in kelvin a R ⁻¹' Ω, _ = ∫ x in Ω, _
  rw [MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D.setIntegral_kelvin_preimage_smul
    h.hΩ h.notMem h.hR]
  refine setIntegral_congr_fun h.hΩ fun x hx => ?_
  have hx' := h.ne_of_mem hx
  simp only [smul_eq_mul]
  rw [kelvin_kelvin h.hR hx', ← mul_assoc, jac_mul_jac_kelvin h.hR hx', one_mul]

/-- **Potential term.** With `q̃ = (R/r)⁴ q ∘ I`:
`∫_{I⁻¹Ω} (T u)₀ q̃ (T v)₀ = ∫_Ω u₀ q v₀`. -/
theorem integral_potential_kelvinH1 (h : KelvinDom a R Ω) {q : E3 → ℝ}
    {qL : Lp ℝ ∞ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    {qKL : Lp ℝ ∞ (μDom (kelvin a R ⁻¹' Ω))}
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)]
      MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.qKel a R q)
    (u v : H1Dom Ω) :
    ∫ y, ((kelvinH1 h u).1 y : EuclideanSpace ℝ (Fin 4)) 0 *
        (qKL y * ((kelvinH1 h v).1 y : EuclideanSpace ℝ (Fin 4)) 0)
        ∂(μDom (kelvin a R ⁻¹' Ω)) =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (qL x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0)
        ∂(μDom Ω) := by
  have hq' : ∀ᵐ x ∂(μDom Ω), (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
      (qL x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) =
        (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (q x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) := by
    filter_upwards [hqL] with x hx; rw [hx]
  rw [integral_congr_ae hq', ← integral_jac_comp_kelvin h]
  refine integral_congr_ae ?_
  filter_upwards [kelvinH1_coeFn h u, kelvinH1_coeFn h v, hqKL,
    ae_restrict_mem h.measurableSet_preimage] with y hu hv hk hy
  have hya := h.preimage.ne_of_mem hy
  rw [hu, hv, hk, mulJet_pullJet_zero, mulJet_pullJet_zero]
  simp only [MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.qKel, kAmp]
  rw [div_eq_mul_inv R ‖y - a‖]
  ring

end Potential

/-! ## Section 3 — Smooth pieces of the gradient argument -/

section SmoothPieces

variable {a : E3} {R : ℝ}

/-- `⟪∇U, ∇V⟫_{L²(S)} = ∫_S Σⱼ Uⱼ₊₁ Vⱼ₊₁`. -/
theorem inner_h1GradLpDom (S : Set E3) (U V : H1Dom S) :
    ⟪h1GradLpDom S U, h1GradLpDom S V⟫ =
      ∫ x, ∑ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ *
        (V.1 x : EuclideanSpace ℝ (Fin 4)) j.succ ∂(μDom S) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μDom S)
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM U.1,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μDom S)
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM V.1] with x hU hV
  change ⟪(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLpL 2 (μDom S) U.1) x,
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLpL 2 (μDom S) V.1) x⟫ = _
  rw [hU, hV]
  simp [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM, PiLp.inner_apply,
    mul_comm]

/-- `T` of a smooth jet is the jet of `k · φ ∘ I`. -/
theorem jet_kel_comp {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {y : E3} (hy : y ≠ a) :
    mulJet a R (pullJet a R
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.jet4 φ (kelvin a R y)) y) y =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.jet4
        (fun z => kel a R z * φ (kelvin a R z)) y := by
  have hk : DifferentiableAt ℝ (kel a R) y :=
    (contDiffAt_kel (n := 1) hy).differentiableAt one_ne_zero
  have hK : DifferentiableAt ℝ (fun z => φ (kelvin a R z)) y :=
    ((hφ.differentiable one_ne_zero) _).comp y
      ((contDiffAt_kelvin (n := 1) R hy).differentiableAt one_ne_zero)
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [mulJet, pullJet, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.jet4]
  · have hprod : gradVec (fun z => kel a R z * φ (kelvin a R z)) y j =
        kel a R y * gradVec (fun z => φ (kelvin a R z)) y j +
          φ (kelvin a R y) * gradVec (kel a R) y j := by
      change fderiv ℝ (fun z => kel a R z * φ (kelvin a R z)) y _ = _
      rw [(hk.hasFDerivAt.fun_mul hK.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, gradVec]
    simp only [mulJet, pullJet, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.jet4,
      PiLp.toLp_apply, Fin.cases_succ, Fin.cases_zero, hprod, gradVec_comp_kelvin hφ hy j]

/-- `∂ⱼ wⱼ = k₀² - 2 k₀⁴ (y - a)ⱼ²` with `k₀ = 1/r`. -/
theorem gradVec_wv {y : E3} (hy : y ≠ a) (j : Fin 3) :
    gradVec (fun z => wv a z j) y j = kAmp a y ^ 2 - 2 * kAmp a y ^ 4 * (y - a) j ^ 2 := by
  have hA := MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.hasFDerivAt_kAmp hy
  have hc : HasFDerivAt (fun z : E3 => (z - a) j)
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ)) y := by
    have := ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const (a j)
    simpa using this
  have hw := (hA.pow 2).fun_mul hc
  change fderiv ℝ (fun z => kAmp a z ^ 2 * (z - a) j) y (EuclideanSpace.single j 1) = _
  have hp : (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) = 1 := by simp
  rw [hw.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, hp, conj_trivial, one_mul]
  simp only [PiLp.sub_apply]
  ring

/-- `Σⱼ ∂ⱼ wⱼ = Σⱼ wⱼ²` (`div w = |w|² = 1/r²`). -/
theorem sum_gradVec_wv {y : E3} (hy : y ≠ a) :
    ∑ j : Fin 3, gradVec (fun z => wv a z j) y j = ∑ j : Fin 3, wv a y j * wv a y j := by
  have hrel := kAmp_sq_mul_norm_sq hy
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three] at hrel
  simp only [Real.norm_eq_abs, sq_abs] at hrel
  simp only [gradVec_wv hy, Fin.sum_univ_three]
  simp only [wv]
  linear_combination (-3 * kAmp a y ^ 2) * hrel

end SmoothPieces

/-! ## Section 4 — The gradient term on `H¹₀` -/

section Gradient

variable {a : E3} {R : ℝ} {Ω : Set E3}

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (jet4)

theorem integrable_sum_grad (S : Set E3) (U V : H1Dom S) :
    Integrable (fun x => ∑ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ *
        (V.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) (μDom S) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (h1GradLpDom S U) (h1GradLpDom S V)).congr ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μDom S)
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM U.1,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μDom S)
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM V.1] with x hU hV
  change ⟪(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLpL 2 (μDom S) U.1) x,
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLpL 2 (μDom S) V.1) x⟫ = _
  rw [hU, hV]
  simp [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM, PiLp.inner_apply,
    mul_comm]

theorem inner_ibpTestVec_eq (V : EuclideanSpace ℝ (Fin 4)) (ψ : E3 → ℝ) (j : Fin 3) (y : E3) :
    ⟪V, ibpTestVec ψ j y⟫ = V 0 * gradVec ψ y j + V j.succ * ψ y := by
  simp only [ibpTestVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
  fin_cases j <;> simp <;> ring

/-- The test fields `ψⱼ = wⱼ · k · φ ∘ I`. -/
def psiT (a : E3) (R : ℝ) (φ : E3 → ℝ) (j : Fin 3) (z : E3) : ℝ :=
  wv a z j * (kel a R z * φ (kelvin a R z))

theorem contDiffAt_wv {n : WithTop ℕ∞} {z : E3} (hz : z ≠ a) (j : Fin 3) :
    ContDiffAt ℝ n (fun x => wv a x j) z := by
  have hc : ContDiff ℝ n (fun x : E3 => (x - a) j) :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiffAt_kAmp hz).pow 2).mul hc.contDiffAt

theorem contDiff_psiT (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) (j : Fin 3) : ContDiff ℝ 2 (psiT a R φ j) := by
  have e : psiT a R φ j = fun z => (wv a z j * kel a R z) * φ (kelvin a R z) := by
    funext z; simp only [psiT]; ring
  rw [e]
  exact contDiff_mul_comp_kelvin hR (fun z hz => (contDiffAt_wv hz j).mul (contDiffAt_kel hz))
    hφ hφc hφa

theorem isDomTest_psiT (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hT : IsDomTest Ω φ) (j : Fin 3) :
    IsDomTest (kelvin a R ⁻¹' Ω) (psiT a R φ j) := by
  have haφ : a ∉ tsupport φ := fun ha => h.notMem (hT.2 ha)
  obtain ⟨hc, hs⟩ := tsupport_subset_kelvin_image h.hR hT.1 haφ (f := psiT a R φ j)
    (fun x hx => by simp only [psiT, hx, mul_zero])
  refine ⟨hc, hs.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change kelvin a R (kelvin a R x) ∈ Ω
  rw [kelvin_kelvin h.hR (h.ne_of_mem (hT.2 hx))]
  exact hT.2 hx

/-- Pointwise: the bracket of `grad_pointwise` is `Σⱼ ⟪Ṽ, ibp ψⱼ⟫` when `Ũ` is the jet of
`φ̃ = k · φ ∘ I`. -/
theorem bracket_eq_sum_ibp {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {y : E3} (hy : y ≠ a)
    (V : EuclideanSpace ℝ (Fin 4)) :
    ∑ j : Fin 3, (jet4 (fun z => kel a R z * φ (kelvin a R z)) y 0 * V j.succ * wv a y j +
        V 0 * jet4 (fun z => kel a R z * φ (kelvin a R z)) y j.succ * wv a y j +
        jet4 (fun z => kel a R z * φ (kelvin a R z)) y 0 * V 0 * (wv a y j * wv a y j)) =
      ∑ j : Fin 3, ⟪V, ibpTestVec (psiT a R φ j) j y⟫ := by
  have hk : DifferentiableAt ℝ (fun z => kel a R z * φ (kelvin a R z)) y :=
    ((contDiffAt_kel (n := 1) hy).differentiableAt one_ne_zero).mul
      (((hφ.differentiable one_ne_zero) _).comp y
        ((contDiffAt_kelvin (n := 1) R hy).differentiableAt one_ne_zero))
  have hg : ∀ j : Fin 3, gradVec (psiT a R φ j) y j =
      gradVec (fun z => wv a z j) y j * (kel a R y * φ (kelvin a R y)) +
        wv a y j * gradVec (fun z => kel a R z * φ (kelvin a R z)) y j := fun j => by
    have hw : DifferentiableAt ℝ (fun z => wv a z j) y :=
      (contDiffAt_wv (n := 1) hy j).differentiableAt one_ne_zero
    change fderiv ℝ (fun z => wv a z j * (kel a R z * φ (kelvin a R z))) y _ = _
    rw [(hw.hasFDerivAt.fun_mul hk.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, gradVec]
    ring
  have hs := sum_gradVec_wv hy
  simp only [inner_ibpTestVec_eq, hg, psiT, jet4, PiLp.toLp_apply, Fin.cases_zero,
    Fin.cases_succ]
  simp only [Fin.sum_univ_three] at hs ⊢
  linear_combination (-(V 0 * (kel a R y * φ (kelvin a R y)))) * hs

/-- The `H¹(Ω)` element of a `C²` test `φ` on `Ω`. -/
def embT (Ω : Set E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hT : IsDomTest Ω φ) : H1Dom Ω :=
  embH1Dom φ (hφ.of_le (by norm_num))
    (memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hT.1)

theorem embT_coeFn (Ω : Set E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hT : IsDomTest Ω φ) :
    (embT Ω hφ hT).1 =ᵐ[μDom Ω] jet4 φ := by
  unfold embT embH1Dom
  exact (memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hT.1).coeFn_toLp

/-- **Gradient identity on test functions.** For a `C²` test `φ` on `Ω` and any `v ∈ H¹(Ω)`:
`⟪∇ T φ, ∇ T v⟫_{I⁻¹Ω} = ⟪∇ φ, ∇ v⟫_Ω`. -/
theorem grad_identity_embT (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hT : IsDomTest Ω φ) (v : H1Dom Ω) :
    ⟪h1GradLpDom _ (kelvinH1 h (embT Ω hφ hT)), h1GradLpDom _ (kelvinH1 h v)⟫ =
      ⟪h1GradLpDom Ω (embT Ω hφ hT), h1GradLpDom Ω v⟫ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have haφ : a ∉ tsupport φ := fun ha => h.notMem (hT.2 ha)
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  set u := embT Ω hφ hT
  have qm := quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ
  rw [inner_h1GradLpDom, inner_h1GradLpDom, ← integral_jac_comp_kelvin h]
  set Ω' := kelvin a R ⁻¹' Ω
  have hB : ∀ j : Fin 3,
      ∫ y, ⟪((kelvinH1 h v).1 y : EuclideanSpace ℝ (Fin 4)), ibpTestVec (psiT a R φ j) j y⟫
        ∂(μDom Ω') = 0 := fun j => by
    have h0 := (kelvinH1 h v).2 (psiT a R φ j) (contDiff_psiT h.hR hφ hT.1 hφa j)
      (isDomTest_psiT h hT j) j
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [ibpTestLpDom_coeFn_ae Ω' ((contDiff_psiT h.hR hφ hT.1 hφa j).of_le
      (by norm_num)) (isDomTest_psiT h hT j).1 j] with y hy
    rw [hy]
  have hBi : ∀ j : Fin 3, Integrable (fun y =>
      ⟪((kelvinH1 h v).1 y : EuclideanSpace ℝ (Fin 4)), ibpTestVec (psiT a R φ j) j y⟫)
        (μDom Ω') := fun j => by
    refine (L2.integrable_inner (𝕜 := ℝ) (kelvinH1 h v).1 (ibpTestLpDom Ω' (psiT a R φ j)
      ((contDiff_psiT h.hR hφ hT.1 hφa j).of_le (by norm_num))
        (isDomTest_psiT h hT j).1 j)).congr ?_
    filter_upwards [ibpTestLpDom_coeFn_ae Ω' ((contDiff_psiT h.hR hφ hT.1 hφa j).of_le
      (by norm_num)) (isDomTest_psiT h hT j).1 j] with y hy
    rw [hy]
  have hpt : ∀ᵐ y ∂(μDom Ω'),
      (R / ‖y - a‖) ^ 6 * ∑ j : Fin 3, (u.1 (kelvin a R y) : EuclideanSpace ℝ (Fin 4)) j.succ *
          (v.1 (kelvin a R y) : EuclideanSpace ℝ (Fin 4)) j.succ =
        ∑ j : Fin 3, ((kelvinH1 h u).1 y : EuclideanSpace ℝ (Fin 4)) j.succ *
            ((kelvinH1 h v).1 y : EuclideanSpace ℝ (Fin 4)) j.succ +
          ∑ j : Fin 3, ⟪((kelvinH1 h v).1 y : EuclideanSpace ℝ (Fin 4)),
            ibpTestVec (psiT a R φ j) j y⟫ := by
    filter_upwards [kelvinH1_coeFn h u, kelvinH1_coeFn h v, qm.ae (embT_coeFn Ω hφ hT),
      ae_restrict_mem h.measurableSet_preimage] with y e1 e3 e2 hy
    have hya := h.preimage.ne_of_mem hy
    rw [e1, e3, e2, grad_pointwise hya, jet_kel_comp hφ1 hya, bracket_eq_sum_ibp hφ1 hya]
    ring
  rw [integral_congr_ae hpt, integral_add (integrable_sum_grad Ω' _ _)
    (integrable_finsetSum _ fun j _ => hBi j), integral_finsetSum _ fun j _ => hBi j]
  simp only [hB, Finset.sum_const_zero, add_zero]
  rfl

end Gradient

/-! ## Section 5 — The form identity -/

section Form

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- The `q`-independent defect `D(u, v) = ⟪∇Tu, ∇Tv⟫_{I⁻¹Ω} - ⟪∇u, ∇v⟫_Ω`. -/
def gradDefect (h : KelvinDom a R Ω) (u v : H1Dom Ω) : ℝ :=
  ⟪h1GradLpDom _ (kelvinH1 h u), h1GradLpDom _ (kelvinH1 h v)⟫ -
    ⟪h1GradLpDom Ω u, h1GradLpDom Ω v⟫

theorem gradDefect_comm (h : KelvinDom a R Ω) (u v : H1Dom Ω) :
    gradDefect h u v = gradDefect h v u := by
  rw [gradDefect, gradDefect, real_inner_comm (h1GradLpDom _ (kelvinH1 h u)),
    real_inner_comm (h1GradLpDom Ω u)]

theorem gradDefect_add_left (h : KelvinDom a R Ω) (u u' v : H1Dom Ω) :
    gradDefect h (u + u') v = gradDefect h u v + gradDefect h u' v := by
  simp only [gradDefect, map_add, inner_add_left]; ring

theorem gradDefect_sub_left (h : KelvinDom a R Ω) (u u' v : H1Dom Ω) :
    gradDefect h (u - u') v = gradDefect h u v - gradDefect h u' v := by
  simp only [gradDefect, map_sub, inner_sub_left]; ring

/-- **Gradient identity on `H¹₀`.** `D(u, v) = 0` for `u ∈ H¹₀(Ω)`. -/
theorem gradDefect_eq_zero_of_mem (h : KelvinDom a R Ω) {u : H1Dom Ω} (hu : u ∈ H10Dom h.hΩ)
    (v : H1Dom Ω) : gradDefect h u v = 0 := by
  let ℓ : H1Dom Ω →L[ℝ] ℝ :=
    (innerSL ℝ (h1GradLpDom _ (kelvinH1 h v))).comp ((h1GradLpDom _).comp (kelvinH1 h)) -
      (innerSL ℝ (h1GradLpDom Ω v)).comp (h1GradLpDom Ω)
  have hℓ : ∀ w, ℓ w = gradDefect h w v := fun w => by
    rw [gradDefect, real_inner_comm (h1GradLpDom _ (kelvinH1 h v)),
      real_inner_comm (h1GradLpDom Ω v)]
    rfl
  have hle : h10PreDom Ω ≤ LinearMap.ker (ℓ : H1Dom Ω →ₗ[ℝ] ℝ) := by
    rintro _ ⟨e, he, hT, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hℓ, gradDefect, sub_eq_zero]
    exact grad_identity_embT h he hT v
  have hcl := Submodule.topologicalClosure_minimal (h10PreDom Ω) hle
    (ContinuousLinearMap.isClosed_ker ℓ)
  have := hcl hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hℓ] at this
  exact this

theorem gradDefect_eq_zero_of_mem_right (h : KelvinDom a R Ω) (u : H1Dom Ω) {v : H1Dom Ω}
    (hv : v ∈ H10Dom h.hΩ) : gradDefect h u v = 0 := by
  rw [gradDefect_comm]; exact gradDefect_eq_zero_of_mem h hv u

/-- **Form identity.** `B_{q̃}(Tu, Tv) = B_q(u, v) + D(u, v)` with `D` independent of `q`, and
`D(u, v) = 0` when `u` or `v` is in `H¹₀(Ω)`. -/
theorem schrodFormDom_kelvinH1 (h : KelvinDom a R Ω) {q : E3 → ℝ}
    {qL : Lp ℝ ∞ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    {qKL : Lp ℝ ∞ (μDom (kelvin a R ⁻¹' Ω))}
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)]
      MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.qKel a R q)
    (u v : H1Dom Ω) :
    schrodFormDom _ qKL (kelvinH1 h u) (kelvinH1 h v) =
      schrodFormDom Ω qL u v + gradDefect h u v := by
  rw [schrodFormDom_apply, schrodFormDom_apply, integral_potential_kelvinH1 h hqL hqKL, gradDefect]
  ring

end Form

end MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D
