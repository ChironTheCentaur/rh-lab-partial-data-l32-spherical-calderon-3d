/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unique continuation from infinity for `Δ + q` with bounded `q` (Hähner's periodic route)

Diffraction-tomography closure link 1 (forward field at real `k`), rung R4. After a Rellich-type
step shows that a homogeneous radiating field vanishes outside a ball, this file shows that it
vanishes everywhere: a very weak `L²` solution of `Δ u + q u = 0` on `ℝ^d` (`d ≥ 1`) with
`q ∈ L^∞` (complex, no sign or smallness condition) that vanishes outside a ball is zero.

## Route (no Carleman estimate)

Hähner's periodic Faddeev estimate (Hähner 1996; Kirsch, *An Introduction to the Mathematical
Theory of Inverse Problems*, uniqueness section). Map a box `a + L (0,1]^d ⊃ closedBall c R` onto
the unit torus and put `w(y) = e^{-z y₀} u(a + L y)` with `z = t + i π`. Testing the very weak
equation against `e^{β_n · (x - a)/L}` (cut off outside the ball) gives, for every `n ∈ ℤ^d`,
`(σ_n / L²) ŵ_n + (q w)^_n = 0` with `σ_n = Σ β_{n,i}²`, and `Im σ_n = 2 π t (2 n₀ + 1)`, so
`‖σ_n‖ ≥ 2 π t`. Parseval on `UnitAddTorus (Fin d)` then gives
`(2 π t / L²)² ‖w‖² ≤ ‖q‖²_∞ ‖w‖²`; choosing `2 π t / L² > ‖q‖_∞` forces `w = 0`.

Only `u ∈ L²` and the very weak form `∫ u (Δ φ + q φ) = 0` for `φ ∈ C_c^∞` are used: no `H²`
regularity, and no restriction on the sign of `Im q`.

## Main results

* `ae_eq_zero_of_mFourierCoeff_relation`: torus estimate (`σ_n Ĝ_n = Ĥ_n`, `‖σ_n‖ ≥ c > M`,
  `‖H‖ ≤ M ‖G‖` ⇒ `G = 0`).
* `two_pi_mul_le_norm_hahnerSymbol`: uniform symbol bound `‖σ_n‖ ≥ 2 π t`.
* `laplacian_testExp`: `Δ e_n = (σ_n / L²) e_n`.
* `ae_eq_zero_of_isVeryWeakSchrodingerSol`: the unique continuation theorem for `Δ + q`.
* `helmholtz_unique_continuation`, `helmholtz_unique_continuation_3D`: the Helmholtz form
  `Δ u + k² (1 + η) u = 0`, `η ∈ L^∞`.

`d ≥ 1` is needed: for `d = 0` the Laplacian vanishes and `q = 0` admits every `u`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex UnitAddTorus InnerProductSpace Laplacian
open scoped InnerProductSpace ENNReal

namespace MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: torus Parseval estimate -/

section Torus

variable {ι : Type*}

/-- **Periodic Faddeev estimate.** If the Fourier coefficients satisfy `σ n * Ĝ n = Ĥ n` with
`‖σ n‖ ≥ c` for every `n`, and `‖H‖ ≤ M ‖G‖` pointwise a.e. with `0 ≤ M < c`, then `G = 0` a.e. -/
theorem ae_eq_zero_of_mFourierCoeff_relation [Fintype ι] {G H : UnitAddTorus ι → ℂ}
    {σ : (ι → ℤ) → ℂ} {c M : ℝ} (hG : MemLp G 2) (hHm : AEStronglyMeasurable H)
    (hHG : ∀ᵐ y, ‖H y‖ ≤ M * ‖G y‖) (hM : 0 ≤ M) (hMc : M < c) (hσ : ∀ n, c ≤ ‖σ n‖)
    (hrel : ∀ n, σ n * mFourierCoeff G n = mFourierCoeff H n) : G =ᵐ[volume] 0 := by
  have hH : MemLp H 2 := hG.of_le_mul hHm hHG
  have hcg : ∀ n, mFourierCoeff (hG.toLp G) n = mFourierCoeff G n := fun n =>
    integral_congr_ae (hG.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hch : ∀ n, mFourierCoeff (hH.toLp H) n = mFourierCoeff H n := fun n =>
    integral_congr_ae (hH.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hsg := hasSum_sq_mFourierCoeff (hG.toLp G)
  have hsh := hasSum_sq_mFourierCoeff (hH.toLp H)
  simp_rw [hcg] at hsg
  simp_rw [hch] at hsh
  have hIg : ∫ t, ‖(hG.toLp G) t‖ ^ 2 = ∫ t, ‖G t‖ ^ 2 :=
    integral_congr_ae (hG.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hIh : ∫ t, ‖(hH.toLp H) t‖ ^ 2 = ∫ t, ‖H t‖ ^ 2 :=
    integral_congr_ae (hH.coeFn_toLp.mono fun y hy => by simp only [hy])
  rw [hIg] at hsg
  rw [hIh] at hsh
  have hc0 : 0 < c := lt_of_le_of_lt hM hMc
  -- termwise lower bound
  have hlow : c ^ 2 * ∫ t, ‖G t‖ ^ 2 ≤ ∫ t, ‖H t‖ ^ 2 := by
    refine hasSum_le (fun n => ?_) (hsg.mul_left (c ^ 2)) hsh
    rw [← hrel n, norm_mul, mul_pow]
    gcongr
    exact hσ n
  have hup : ∫ t, ‖H t‖ ^ 2 ≤ M ^ 2 * ∫ t, ‖G t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (memLp_two_iff_integrable_sq_norm hHm).1 hH
    · exact ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG).const_mul _
    · filter_upwards [hHG] with y hy
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hI0 : 0 ≤ ∫ t, ‖G t‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hMc2 : M ^ 2 < c ^ 2 := pow_lt_pow_left₀ hMc hM two_ne_zero
  have hzero : ∫ t, ‖G t‖ ^ 2 = 0 := by nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
    ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG)).1 hzero
  filter_upwards [hae] with y hy
  simpa using hy

/-- The half-open unit cube `(0, 1]^ι`, a fundamental domain of `UnitAddTorus ι`. -/
def unitCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)}

theorem measurableSet_unitCube [Countable ι] : MeasurableSet (unitCube ι) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- The representative in `(0, 1]^ι` of a point of the torus. -/
def cubeRep (y : UnitAddTorus ι) : ι → ℝ := ((measurableEquivPiIoc (0 : ι → ℝ)) y).1

theorem cubeRep_mem (y : UnitAddTorus ι) : cubeRep y ∈ unitCube ι :=
  ((measurableEquivPiIoc (0 : ι → ℝ)) y).2

theorem measurePreserving_cubeRep [Fintype ι] :
    MeasurePreserving (cubeRep (ι := ι)) volume (volume.restrict (unitCube ι)) :=
  (measurePreserving_subtype_coe measurableSet_unitCube).comp (measurePreserving_equivPiIoc 0)

theorem measurableEmbedding_cubeRep [Countable ι] : MeasurableEmbedding (cubeRep (ι := ι)) :=
  (MeasurableEmbedding.subtype_coe measurableSet_unitCube).comp
    (measurableEquivPiIoc (0 : ι → ℝ)).measurableEmbedding

theorem coe_cubeRep (y : UnitAddTorus ι) : (fun i => ((cubeRep y i : ℝ) : UnitAddCircle)) = y := by
  have h := (measurableEquivPiIoc (0 : ι → ℝ)).symm_apply_apply y
  rw [coe_symm_measurableEquivPiIoc_apply] at h
  exact h

theorem integral_comp_cubeRep [Fintype ι] (F : (ι → ℝ) → ℂ) :
    ∫ y, F (cubeRep y) = ∫ x in unitCube ι, F x :=
  measurePreserving_cubeRep.integral_comp measurableEmbedding_cubeRep F

theorem mFourierCoeff_comp_cubeRep [Fintype ι] (F : (ι → ℝ) → ℂ) (n : ι → ℤ) :
    mFourierCoeff (fun y => F (cubeRep y)) n =
      ∫ x in unitCube ι, mFourier (-n) (fun i => ((x i : ℝ) : UnitAddCircle)) * F x := by
  rw [mFourierCoeff, ← integral_comp_cubeRep]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, coe_cubeRep]

theorem memLp_comp_cubeRep [Fintype ι] {F : (ι → ℝ) → ℂ}
    (hF : MemLp F 2 (volume.restrict (unitCube ι))) :
    MemLp (fun y => F (cubeRep y)) 2 :=
  hF.comp_measurePreserving measurePreserving_cubeRep

theorem mFourier_neg_coe_apply [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    mFourier (-n) (fun i => ((x i : ℝ) : UnitAddCircle)) =
      Complex.exp (∑ i, (-(2 * Real.pi * Complex.I * (n i : ℂ))) * (x i : ℂ)) := by
  rw [Complex.exp_sum]
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

end Torus

/-! ### Section 2: the affine chart `y ↦ a + L y` from `ℝ^d` onto `EuclideanSpace ℝ (Fin d)` -/

section Affine

variable {d : ℕ}

/-- Affine chart `A y = a + L • y`, landing in `EuclideanSpace ℝ (Fin d)`. -/
def affineChart (a : Fin d → ℝ) (L : ℝ) (y : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => a i + L * y i)

/-- Volume scaling factor `|L^d|⁻¹` of the chart. -/
def chartScale (d : ℕ) (L : ℝ) : ℝ≥0∞ := ENNReal.ofReal |(L ^ d)⁻¹|

theorem chartScale_ne_top (L : ℝ) : chartScale d L ≠ ∞ := ENNReal.ofReal_ne_top

theorem chartScale_ne_zero {L : ℝ} (hL : L ≠ 0) : chartScale d L ≠ 0 := by
  simp [chartScale, hL]

theorem measurableEmbedding_affineChart (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    MeasurableEmbedding (affineChart a L) := by
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smulOfNeZero L hL).trans (Homeomorph.addLeft a)).trans
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm
  have he : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = affineChart a L := by
    funext y; rfl
  rw [← he]
  exact e.measurableEmbedding

theorem measurePreserving_affineChart (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    MeasurePreserving (affineChart a L) volume (chartScale d L • volume) := by
  refine ⟨(measurableEmbedding_affineChart a hL).measurable, ?_⟩
  have h1 : affineChart a L = (WithLp.toLp 2) ∘ (fun y => a + y) ∘ (fun y => L • y) := by
    funext y; rfl
  rw [h1, ← Measure.map_map, ← Measure.map_map, Measure.map_addHaar_smul _ hL,
    Measure.map_smul, map_add_left_eq_self, Measure.map_smul,
    (PiLp.volume_preserving_toLp (Fin d)).map_eq, chartScale, Module.finrank_fin_fun]
  all_goals fun_prop

theorem integral_comp_affineChart (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ y, F (affineChart a L y) = (chartScale d L).toReal • ∫ x, F x := by
  rw [(measurePreserving_affineChart a hL).integral_comp (measurableEmbedding_affineChart a hL),
    integral_smul_measure]

end Affine

/-! ### Section 3: Hähner's shifted exponentials and the uniform symbol bound -/

section Symbol

variable {d : ℕ} [NeZero d]

/-- Complex weight `z = t + i π`; the `i π` shift is the half-integer Hähner shift. -/
def hahnerWeight (t : ℝ) : ℂ := (t : ℂ) + Real.pi * Complex.I

/-- Exponent coefficients `β_n,i = -2π i n_i - z δ_{i,0}`. -/
def hahnerCoeff (t : ℝ) (n : Fin d → ℤ) (i : Fin d) : ℂ :=
  -(2 * Real.pi * Complex.I * (n i : ℂ)) - if i = 0 then hahnerWeight t else 0

/-- Symbol `σ_n = Σ_i β_n,i²` (the Laplacian eigenvalue of `exp (β_n · y)`). -/
def hahnerSymbol (t : ℝ) (n : Fin d → ℤ) : ℂ := ∑ i, hahnerCoeff t n i ^ 2

/-- Shifted exponential `ψ_n(y) = exp (Σ_i β_n,i y_i) = e^{-2π i n·y} e^{-z y_0}`. -/
def hahnerExp (t : ℝ) (n : Fin d → ℤ) (y : Fin d → ℝ) : ℂ :=
  Complex.exp (∑ i, hahnerCoeff t n i * (y i : ℂ))

theorem hahnerSymbol_im (t : ℝ) (n : Fin d → ℤ) :
    (hahnerSymbol t n).im = 2 * Real.pi * t * (2 * (n 0 : ℝ) + 1) := by
  have hterm : ∀ i : Fin d, (hahnerCoeff t n i ^ 2).im =
      if i = 0 then 2 * Real.pi * t * (2 * (n 0 : ℝ) + 1) else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [hahnerCoeff, hahnerWeight, ite_true, pow_two, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    · simp only [hahnerCoeff, hi, ite_false, sub_zero, pow_two, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  rw [hahnerSymbol, Complex.im_sum, Finset.sum_congr rfl fun i _ => hterm i]
  simp

/-- **Uniform Hähner symbol bound:** `‖σ_n‖ ≥ 2 π t` for every `n ∈ ℤ^d`, `t ≥ 0`. -/
theorem two_pi_mul_le_norm_hahnerSymbol {t : ℝ} (ht : 0 ≤ t) (n : Fin d → ℤ) :
    2 * Real.pi * t ≤ ‖hahnerSymbol t n‖ := by
  have h1 : (1 : ℝ) ≤ |2 * (n 0 : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * n 0 + 1| := by
      rcases le_or_gt 0 (n 0) with h | h
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast this
  calc 2 * Real.pi * t = 2 * Real.pi * t * 1 := by ring
    _ ≤ 2 * Real.pi * t * |2 * (n 0 : ℝ) + 1| := by gcongr
    _ = |(hahnerSymbol t n).im| := by
        rw [hahnerSymbol_im, abs_mul, abs_of_nonneg (a := 2 * Real.pi * t) (by positivity)]
    _ ≤ ‖hahnerSymbol t n‖ := Complex.abs_im_le_norm _

theorem hahnerExp_eq (t : ℝ) (n : Fin d → ℤ) (y : Fin d → ℝ) :
    hahnerExp t n y = mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) *
      Complex.exp (-(hahnerWeight t * (y 0 : ℂ))) := by
  rw [mFourier_neg_coe_apply, hahnerExp, ← Complex.exp_add]
  congr 1
  simp only [hahnerCoeff, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq' Finset.univ (0 : Fin d), Finset.mem_univ, ite_true]
  ring

end Symbol

/-! ### Section 4: the exponential test functions on `EuclideanSpace ℝ (Fin d)` -/

section TestFunctions

variable {d : ℕ}

/-- Exact Laplacian of the exponential of an affine map `y ↦ Λ y + κ`. -/
theorem laplacian_cexp_affine {ι : Type*} [Fintype ι] (Λ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (κ : ℂ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y => Complex.exp (Λ y + κ)) x = (∑ j, Λ (b j) ^ 2) * Complex.exp (Λ x + κ) := by
  have hd : ∀ y, HasFDerivAt (fun y => Complex.exp (Λ y + κ)) (Complex.exp (Λ y + κ) • Λ) y :=
    fun y => (Λ.hasFDerivAt.add_const κ).cexp
  have hfun : (fun y => fderiv ℝ (fun y => Complex.exp (Λ y + κ)) y) =
      fun y => Complex.exp (Λ y + κ) • Λ := funext fun y => (hd y).fderiv
  have hdd : HasFDerivAt (fun y => fderiv ℝ (fun y => Complex.exp (Λ y + κ)) y)
      ((Complex.exp (Λ x + κ) • Λ).smulRight Λ) x := by
    rw [hfun]; exact (hd x).smul_const Λ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hdd.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Inverse chart `x ↦ (x - a) / L`. -/
def chartInv (a : Fin d → ℝ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i => (x i - a i) / L

theorem chartInv_affineChart (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) (y : Fin d → ℝ) :
    chartInv a L (affineChart a L y) = y := by
  funext i
  simp [chartInv, affineChart]
  field_simp

variable [NeZero d]

/-- The exponential test function `e_n(x) = ψ_n((x - a) / L)` on `EuclideanSpace ℝ (Fin d)`. -/
def testExp (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  hahnerExp t n (chartInv a L x)

/-- The linear part of the exponent of `testExp`. -/
def testLin (t : ℝ) (n : Fin d → ℤ) (L : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  ∑ i, (hahnerCoeff t n i / L) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

/-- The constant part of the exponent of `testExp`. -/
def testConst (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) (L : ℝ) : ℂ :=
  ∑ i, -(hahnerCoeff t n i * (a i : ℂ) / L)

theorem testExp_eq_cexp (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    testExp t n a L = fun x => Complex.exp (testLin t n L x + testConst t n a L) := by
  funext x
  rw [testExp, hahnerExp]
  congr 1
  simp only [testLin, testConst, chartInv, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  push_cast
  field_simp
  ring

theorem testLin_basisFun (t : ℝ) (n : Fin d → ℤ) (L : ℝ) (j : Fin d) :
    testLin t n L (EuclideanSpace.basisFun (Fin d) ℝ j) = hahnerCoeff t n j / L := by
  simp [testLin, EuclideanSpace.basisFun_apply, apply_ite Complex.ofReal, mul_ite]

/-- `Δ e_n = (σ_n / L²) e_n` everywhere. -/
theorem laplacian_testExp (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (testExp t n a L) x = hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x := by
  rw [testExp_eq_cexp t n a hL,
    laplacian_cexp_affine _ _ (EuclideanSpace.basisFun (Fin d) ℝ) x]
  congr 1
  simp only [testLin_basisFun, div_pow, hahnerSymbol, Finset.sum_div]

theorem contDiff_testExp (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (testExp t n a L) := by
  rw [testExp_eq_cexp t n a hL]
  exact ((testLin t n L).contDiff.add contDiff_const).cexp

theorem testExp_affineChart (t : ℝ) (n : Fin d → ℤ) (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0)
    (y : Fin d → ℝ) : testExp t n a L (affineChart a L y) = hahnerExp t n y := by
  rw [testExp, chartInv_affineChart a hL]

end TestFunctions

/-! ### Section 5: unique continuation from infinity -/

section UniqueContinuation

variable {d : ℕ} [NeZero d]

/-- Very weak form of `Δ u + q u = 0` on `ℝ^d`: `∫ u (Δ φ + q φ) = 0` for every smooth compactly
supported test function `φ`. Only `u ∈ L²_loc` is needed for it to make sense. -/
def IsVeryWeakSchrodingerSol (u q : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, u x * (Δ φ x + q x * φ x) = 0

/-- The very weak equation tested against the (cut-off) exponential `e_n`. -/
theorem integral_testExp_eq_zero {u q : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hweak : IsVeryWeakSchrodingerSol u q)
    (hsupp : ∀ x, x ∉ Metric.closedBall c R → u x = 0) (t : ℝ) (n : Fin d → ℤ)
    (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    ∫ x, u x * (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x + q x * testExp t n a L x)
      = 0 := by
  let χ : ContDiffBump c := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (χ x : ℂ) * testExp t n a L x
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (contDiff_testExp t n a hL)
  have hφc : HasCompactSupport φ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  rw [← hweak φ hφs hφc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall c R
  · have hxR : dist x c < |R| + 1 := lt_of_le_of_lt (Metric.mem_closedBall.1 hx)
      (by linarith [le_abs_self R])
    have hev : φ =ᶠ[nhds x] testExp t n a L := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hxR)] with y hy
      have : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [φ, this]
    have hχx : χ x = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall.2 hxR.le)
    simp only
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_testExp t n a hL]
    simp [φ, hχx]
  · simp [hsupp x hx]

/-- Corner `c - (|R| + 1)` of the box enclosing `closedBall c R`. -/
def boxCorner (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Fin d → ℝ := fun i => c i - (|R| + 1)

/-- Side length `2 (|R| + 1)` of the box enclosing `closedBall c R`. -/
def boxSide (R : ℝ) : ℝ := 2 * (|R| + 1)

theorem boxSide_pos (R : ℝ) : 0 < boxSide R := by unfold boxSide; positivity

omit [NeZero d] in
/-- The ball sits strictly inside the image of the unit cube under the chart. -/
theorem mem_unitCube_of_affineChart_mem {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {y : Fin d → ℝ} (hy : affineChart (boxCorner c R) (boxSide R) y ∈ Metric.closedBall c R) :
    y ∈ unitCube (Fin d) := by
  intro i
  have h1 : ‖(affineChart (boxCorner c R) (boxSide R) y - c) i‖ ≤
      ‖affineChart (boxCorner c R) (boxSide R) y - c‖ := PiLp.norm_apply_le _ i
  rw [← dist_eq_norm] at h1
  have h2 := le_trans h1 (Metric.mem_closedBall.1 hy)
  simp only [affineChart, boxCorner, boxSide, PiLp.sub_apply,
    Real.norm_eq_abs] at h2
  have hR := le_abs_self R
  have h3 := abs_le.1 h2
  have hpos : (0 : ℝ) < |R| + 1 := by positivity
  simp only [Pi.zero_apply, zero_add, Set.mem_Ioc]
  constructor
  · nlinarith [h3.1]
  · nlinarith [h3.2]

/-- **Unique continuation from infinity, pointwise-support form.** -/
theorem ae_eq_zero_of_isVeryWeakSchrodingerSol_of_forall {u q : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hu : MemLp u 2)
    (hsupp : ∀ x, x ∉ Metric.closedBall c R → u x = 0) (hqm : AEStronglyMeasurable q)
    (hq : ∀ᵐ x, ‖q x‖ ≤ M) (hweak : IsVeryWeakSchrodingerSol u q) : u =ᵐ[volume] 0 := by
  set a := boxCorner c R
  set L := boxSide R
  have hL : L ≠ 0 := (boxSide_pos R).ne'
  have hL0 : 0 < L := boxSide_pos R
  set M' := max M 0
  set t : ℝ := M' * L ^ 2 / (2 * Real.pi) + 1
  have ht : 0 ≤ t := by positivity
  set A := affineChart a L
  have hA := measurePreserving_affineChart a hL
  have hAe := measurableEmbedding_affineChart a hL
  -- functions on the cube
  set g : (Fin d → ℝ) → ℂ := fun y => Complex.exp (-(hahnerWeight t * (y 0 : ℂ))) * u (A y)
  set Q : (Fin d → ℝ) → ℂ := fun y => q (A y)
  have hsuppA : ∀ y, y ∉ unitCube (Fin d) → u (A y) = 0 := fun y hy =>
    hsupp _ fun h => hy (mem_unitCube_of_affineChart_mem h)
  have huA : MemLp (fun y => u (A y)) 2 :=
    (hu.smul_measure (chartScale_ne_top L)).comp_measurePreserving hA
  have hqA : AEStronglyMeasurable (fun y => q (A y)) :=
    (hqm.smul_measure (chartScale d L)).comp_measurePreserving hA
  have hqAb : ∀ᵐ y, ‖q (A y)‖ ≤ M' :=
    hA.quasiMeasurePreserving.ae
      ((Measure.ae_smul_measure hq _).mono fun x hx => hx.trans (le_max_left _ _))
  have hexp_le : ∀ y ∈ unitCube (Fin d), ‖Complex.exp (-(hahnerWeight t * (y 0 : ℂ)))‖ ≤ 1 := by
    intro y hy
    have hy0 : 0 < y 0 := by simpa using (hy 0).1
    rw [Complex.norm_exp]
    simp only [hahnerWeight, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    rw [Real.exp_le_one_iff]
    nlinarith
  have hgm : AEStronglyMeasurable g :=
    ((Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply 0))).neg)).aestronglyMeasurable).mul
      huA.aestronglyMeasurable
  have hg : MemLp g 2 (volume.restrict (unitCube (Fin d))) := by
    refine (huA.restrict _).of_le hgm.restrict ?_
    rw [ae_restrict_iff' measurableSet_unitCube]
    refine Filter.Eventually.of_forall fun y hy => ?_
    simp only [g, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hexp_le y hy)
  set G : UnitAddTorus (Fin d) → ℂ := fun y => g (cubeRep y)
  set H : UnitAddTorus (Fin d) → ℂ := fun y => (Q * g) (cubeRep y)
  have hG : MemLp G 2 := memLp_comp_cubeRep hg
  have hQb : ∀ᵐ y : UnitAddTorus (Fin d), ‖Q (cubeRep y)‖ ≤ M' :=
    measurePreserving_cubeRep.quasiMeasurePreserving.ae (ae_restrict_of_ae hqAb)
  have hHm : AEStronglyMeasurable H :=
    ((hqA.restrict.comp_measurePreserving measurePreserving_cubeRep).mul hG.aestronglyMeasurable)
  have hHG : ∀ᵐ y, ‖H y‖ ≤ M' * ‖G y‖ := by
    filter_upwards [hQb] with y hy
    simp only [H, G, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  -- the coefficient relation `σ_n / L² ⋅ Ĝ_n + Ĥ_n = 0`
  have hfin : IsFiniteMeasure (volume.restrict (unitCube (Fin d))) := by
    rw [← measurePreserving_cubeRep.map_eq]; infer_instance
  have hgi : Integrable g (volume.restrict (unitCube (Fin d))) := hg.integrable one_le_two
  have hmF : ∀ n : Fin d → ℤ,
      Continuous fun y : Fin d → ℝ => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) :=
    fun n => (mFourier (-n)).continuous.comp
      (continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i))
  have hmFb : ∀ (n : Fin d → ℤ) (y : Fin d → ℝ),
      ‖mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle))‖ ≤ 1 := fun n y =>
    (ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le
  have hI1 : ∀ n : Fin d → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * g y)
      (volume.restrict (unitCube (Fin d))) := fun n =>
    hgi.bdd_mul (hmF n).aestronglyMeasurable (Filter.Eventually.of_forall (hmFb n))
  have hQr : ∀ᵐ y ∂(volume.restrict (unitCube (Fin d))), ‖Q y‖ ≤ M' := ae_restrict_of_ae hqAb
  have hI2 : ∀ n : Fin d → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * (Q * g) y)
      (volume.restrict (unitCube (Fin d))) := fun n => by
    refine (hgi.norm.const_mul M').mono' ((hmF n).aestronglyMeasurable.mul
      (hqA.restrict.mul hgm.restrict)) ?_
    filter_upwards [hQr] with y hy
    simp only [Pi.mul_apply, norm_mul]
    calc ‖mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle))‖ * (‖Q y‖ * ‖g y‖)
        ≤ 1 * (M' * ‖g y‖) := by gcongr; exact hmFb n y
      _ = M' * ‖g y‖ := one_mul _
  have hrel : ∀ n, hahnerSymbol t n / (L : ℂ) ^ 2 * mFourierCoeff G n + mFourierCoeff H n = 0 := by
    intro n
    rw [show G = fun y => g (cubeRep y) from rfl, show H = fun y => (Q * g) (cubeRep y) from rfl,
      mFourierCoeff_comp_cubeRep g n, mFourierCoeff_comp_cubeRep (Q * g) n,
      ← integral_const_mul, ← integral_add ((hI1 n).const_mul _) (hI2 n),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [g, hsuppA y hy])]
    have hchg := integral_comp_affineChart a hL (fun x => u x *
      (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x + q x * testExp t n a L x))
    rw [integral_testExp_eq_zero hweak hsupp t n a hL, smul_zero] at hchg
    rw [← hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [g, Q, Pi.mul_apply, testExp_affineChart t n a hL, hahnerExp_eq]
    ring
  -- apply the torus estimate with `σ' = -σ / L²`, `c = 2 π t / L² > M'`
  have hσ' : ∀ n : Fin d → ℤ, 2 * Real.pi * t / L ^ 2 ≤ ‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ := by
    intro n
    rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_div_of_nonneg_right (two_pi_mul_le_norm_hahnerSymbol ht n) (sq_nonneg L)
  have hMc : M' < 2 * Real.pi * t / L ^ 2 := by
    have hcalc : 2 * Real.pi * t / L ^ 2 = M' + 2 * Real.pi / L ^ 2 := by
      simp only [t]; field_simp
    rw [hcalc]
    have : 0 < 2 * Real.pi / L ^ 2 := by positivity
    linarith
  have hG0 := ae_eq_zero_of_mFourierCoeff_relation hG hHm hHG (le_max_right _ _) hMc hσ'
    (fun n => by linear_combination (-1 : ℂ) * hrel n)
  -- back to `u`
  have hgc : ∀ᵐ y ∂(volume.restrict (unitCube (Fin d))), g y = 0 := by
    rw [← measurePreserving_cubeRep.map_eq, measurableEmbedding_cubeRep.ae_map_iff]
    exact hG0
  have huA0 : ∀ᵐ y, u (A y) = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_unitCube).1 hgc] with y hy
    by_cases hyc : y ∈ unitCube (Fin d)
    · simpa [g, Complex.exp_ne_zero] using hy hyc
    · exact hsuppA y hyc
  have hu0 : ∀ᵐ x ∂(chartScale d L • volume), u x = 0 := by
    rw [← hA.map_eq, hAe.ae_map_iff]; exact huA0
  exact (Measure.ae_ennreal_smul_measure_iff (chartScale_ne_zero hL)).1 hu0

/-- **Unique continuation from infinity for `Δ + q`, `q ∈ L^∞`.** A very weak `L²` solution of
`Δ u + q u = 0` on `ℝ^d` (`d ≥ 1`) that vanishes a.e. outside a ball vanishes a.e. everywhere.
No sign, reality or smallness condition on `q`: only `‖q‖ ≤ M` a.e. -/
theorem ae_eq_zero_of_isVeryWeakSchrodingerSol {u q : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hu : MemLp u 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0) (hqm : AEStronglyMeasurable q)
    (hq : ∀ᵐ x, ‖q x‖ ≤ M) (hweak : IsVeryWeakSchrodingerSol u q) : u =ᵐ[volume] 0 := by
  set u' := (Metric.closedBall c R).indicator u
  have hu' : u' =ᵐ[volume] u := by
    filter_upwards [hsupp] with x hx
    by_cases hxc : x ∈ Metric.closedBall c R
    · simp [u', hxc]
    · simp [u', hxc, hx hxc]
  have hweak' : IsVeryWeakSchrodingerSol u' q := fun φ hφ hφc => by
    rw [← hweak φ hφ hφc]
    refine integral_congr_ae ?_
    filter_upwards [hu'] with x hx
    rw [hx]
  have h0 := ae_eq_zero_of_isVeryWeakSchrodingerSol_of_forall
    (hu.ae_eq hu'.symm) (fun x hx => Set.indicator_of_notMem hx u) hqm hq hweak'
  exact hu'.symm.trans h0

/-- **Helmholtz unique continuation for bounded contrasts.** If `u ∈ L²(ℝ^d)` solves
`Δ u + k² (1 + η) u = 0` very weakly, with `η` essentially bounded (complex, any sign of `Im η`),
and `u = 0` a.e. outside a ball, then `u = 0` a.e. -/
theorem helmholtz_unique_continuation {u η : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R B k : ℝ} (hu : MemLp u 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0) (hηm : AEStronglyMeasurable η)
    (hη : ∀ᵐ x, ‖η x‖ ≤ B)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * (Δ φ x + (k : ℂ) ^ 2 * (1 + η x) * φ x) = 0) : u =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_isVeryWeakSchrodingerSol (q := fun x => (k : ℂ) ^ 2 * (1 + η x))
    (M := k ^ 2 * (1 + B)) hu hsupp (aestronglyMeasurable_const.mul
      (aestronglyMeasurable_const.add hηm)) ?_ hweak
  filter_upwards [hη] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  gcongr
  exact (norm_add_le _ _).trans (by simpa using hx)

end UniqueContinuation

/-- **3D Helmholtz unique continuation for `L^∞` contrasts** (the `d = 3` case used by the
diffraction-tomography forward problem). -/
theorem helmholtz_unique_continuation_3D {u η : EuclideanSpace ℝ (Fin 3) → ℂ}
    {c : EuclideanSpace ℝ (Fin 3)} {R B k : ℝ} (hu : MemLp u 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0) (hηm : AEStronglyMeasurable η)
    (hη : ∀ᵐ x, ‖η x‖ ≤ B)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * (Δ φ x + (k : ℂ) ^ 2 * (1 + η x) * φ x) = 0) : u =ᵐ[volume] 0 :=
  helmholtz_unique_continuation hu hsupp hηm hη hweak

end MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND
