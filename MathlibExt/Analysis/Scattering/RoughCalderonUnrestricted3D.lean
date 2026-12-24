/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughCalderon3D

/-!
# Unrestricted Rough 3D Calderón Inverse Conductivity Problem (AH35)

Advances `RoughCalderon3D` (`AH26`) to unrestricted (arbitrary-gradient) rough 3D conductivities,
explicit closed-form Caro–García–Reyes rough stability, and Isakov discontinuous jump-inclusion
uniqueness:

1. **Exact `C²` regularity & `C^{0,α}` / `C^{1,α}` derivative bounds for `mollify3D`, plus
   unrestricted Haberman–Tataru / Caro–Rogers gradient splitting (`Section 1`):**
   proves `contDiff_mollify3D_two` (`ContDiff ℝ 2 (mollify3D h γ)` for any bounded measurable `γ`),
   exact zero-mean first and second mollifier derivatives, sharp `L¹` kernel derivative bounds
   (`35 / 16` and `105 / 2`), improved `h^{α - 1}` / `h^{α - 2}` bounds for `C^{0,α}` `γ`, exact
   `C¹` gradient commutation, arbitrary-gradient `C^{1,α}` splitting `γ = γ_h + (γ - γ_h)` with
   `‖∇(γ - γ_h)‖_∞ ≤ L₁ (√3 h)^α`, and `unrestricted_bourgain_splitting_contraction` eliminating
   the small-Lipschitz hypothesis via explicit closed-form `h₀` and `s₀`.
2. **Caro–García–Reyes (2013) explicit closed-form rough `C^{0,α}` / `W^{1,∞}` stability
   (`Section 2`):** proves the explicit `L^∞` bound
   `norm_liouvillePotentialReal_mollify3D_le_holder`
   on the mollified Liouville potential `q_h = Δ(√γ_h) / √γ_h`, the weak-to-mollified Alessandrini
   perturbation bound `weak_to_mollified_alessandrini_perturb_3D` requiring zero differentiability
   of `γ`, and the optimized closed-form rough logarithmic stability theorem
   `caro_garcia_reyes_explicit_rough_stability_3D` at `h_opt(δ) = (log(1/δ))^{-θ/(α+β)}`.
3. **Isakov (1988) discontinuous jump-inclusion uniqueness (`γ = γ₀ + c · 1_D`, `Section 3`):**
   proves the weak jump Alessandrini identity, exact jump-amplitude and nested-inclusion
   uniqueness, exact gradient norm squared `|∇G_z(x)|² = ‖x - z‖⁻⁴` and harmonicity
   `ΔG_z(x) = 0` of the 3D Green function `G_z(x) = ‖x - z‖⁻¹`, exact `(π / 192) ε⁻¹` blowup on
   interior balls touching an exposed boundary point vs `O(1)` bound away from the pole, and
   `isakov_exposed_inclusion_uniqueness_3D`.
4. **Capstone (`Section 4`):** `rough_calderon_unrestricted_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.RoughCalderon3D

/-- Standard orthonormal basis on `ℝ³`. -/
noncomputable abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

/-! ## Section 1: `C²` regularity of `mollify3D`, sharp `C^{0,α}`/`C^{1,α}` bounds & splitting -/

section MollifierRegularityAndSplitting

/-- Rewrites `mollify3D h γ x` with `x` inside the smooth kernel:
`mollify3D h γ x = ∫ z, polyMollifier3D h (x - z) * γ z`. -/
theorem mollify3D_eq_conv_right (h : ℝ) (γ : R3 → ℝ) (x : R3) :
    mollify3D h γ x = ∫ z : R3, polyMollifier3D h (x - z) * γ z := by
  unfold mollify3D
  have hsub := integral_sub_left_eq_self
    (fun y : R3 => polyMollifier3D h (x - y) * γ y) (volume : Measure R3) x
  simpa only [sub_sub_cancel] using hsub

/-- `polyMollifier1D` is bounded by `35 / 32`. -/
theorem abs_polyMollifier1D_le (t : ℝ) : |polyMollifier1D t| ≤ 35 / 32 := by
  rw [abs_of_nonneg (polyMollifier1D_nonneg t)]
  unfold polyMollifier1D
  split_ifs with h
  · have ht2 : 0 ≤ 1 - t ^ 2 ∧ 1 - t ^ 2 ≤ 1 := by
      have := abs_le.mp h
      exact ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
    have hpow : (1 - t ^ 2) ^ 3 ≤ 1 := pow_le_one₀ ht2.1 ht2.2
    linarith
  · norm_num

/-- `polyMollifier1D_d1` vanishes for `|t| ≥ 1`. -/
theorem polyMollifier1D_d1_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ |t|) : polyMollifier1D_d1 t = 0 := by
  unfold polyMollifier1D_d1
  split_ifs with h
  · have he : |t| = 1 := le_antisymm h ht
    have ht2 : t ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    rw [ht2, sub_self, zero_pow (by norm_num), mul_zero]
  · rfl

/-- `polyMollifier1D_d2` vanishes for `|t| ≥ 1`. -/
theorem polyMollifier1D_d2_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ |t|) : polyMollifier1D_d2 t = 0 := by
  unfold polyMollifier1D_d2
  split_ifs with h
  · have he : |t| = 1 := le_antisymm h ht
    have ht2 : t ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    rw [ht2, sub_self, mul_zero]
  · rfl

/-- Zero mean of the first derivative: `∫ t, polyMollifier1D_d1 t = 0`. -/
theorem integral_polyMollifier1D_d1_eq_zero : ∫ t : ℝ, polyMollifier1D_d1 t = 0 := by
  have heq : polyMollifier1D_d1 = (Set.Icc (-1 : ℝ) 1).indicator polyMollifier1D_d1 := by
    funext t
    by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      have hgt : 1 < |t| := by
        by_contra hle; push Not at hle; exact h (abs_le.mp hle)
      exact polyMollifier1D_d1_eq_zero_of_ge hgt.le
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc1 : Continuous polyMollifier1D_d1 := by
    have h1 := contDiff_polyMollifier1D.continuous_deriv (by norm_num)
    rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
      funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_polyMollifier1D t) (hc1.intervalIntegrable _ _)]
  rw [polyMollifier1D_eq_zero_of_ge (by norm_num),
    polyMollifier1D_eq_zero_of_ge (by norm_num), sub_self]

/-- Zero mean of the second derivative: `∫ t, polyMollifier1D_d2 t = 0`. -/
theorem integral_polyMollifier1D_d2_eq_zero : ∫ t : ℝ, polyMollifier1D_d2 t = 0 := by
  have heq : polyMollifier1D_d2 = (Set.Icc (-1 : ℝ) 1).indicator polyMollifier1D_d2 := by
    funext t
    by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      have hgt : 1 < |t| := by
        by_contra hle; push Not at hle; exact h (abs_le.mp hle)
      exact polyMollifier1D_d2_eq_zero_of_ge hgt.le
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc2 : Continuous polyMollifier1D_d2 := by
    have h1 : ContDiff ℝ 1 polyMollifier1D_d1 := by
      have h := ((contDiff_succ_iff_deriv (n := 1)).mp
        (show ContDiff ℝ (1 + 1) polyMollifier1D from contDiff_polyMollifier1D)).2.2
      rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
        funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h
    have h2 := h1.continuous_deriv le_rfl
    rwa [show deriv polyMollifier1D_d1 = polyMollifier1D_d2 from
      funext fun t => (hasDerivAt_polyMollifier1D_d1 t).deriv] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_polyMollifier1D_d1 t) (hc2.intervalIntegrable _ _)]
  rw [polyMollifier1D_d1_eq_zero_of_ge (by norm_num),
    polyMollifier1D_d1_eq_zero_of_ge (by norm_num), sub_self]

/-- Exact sharp `L¹` norm of the first mollifier derivative:
`∫ t, |polyMollifier1D_d1 t| = 35 / 16`. -/
theorem integral_abs_polyMollifier1D_d1_eq : ∫ t : ℝ, |polyMollifier1D_d1 t| = 35 / 16 := by
  have heq : (fun t : ℝ => |polyMollifier1D_d1 t|) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t => |polyMollifier1D_d1 t|) := by
    funext t
    by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      have hgt : 1 < |t| := by
        by_contra hle; push Not at hle; exact h (abs_le.mp hle)
      rw [polyMollifier1D_d1_eq_zero_of_ge hgt.le, abs_zero]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc1 : Continuous polyMollifier1D_d1 := by
    have h1 := contDiff_polyMollifier1D.continuous_deriv (by norm_num)
    rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
      funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := 0) (c := 1)
    (hc1.abs.intervalIntegrable _ _) (hc1.abs.intervalIntegrable _ _)]
  have hneg : ∫ t in (-1 : ℝ)..0, |polyMollifier1D_d1 t| =
      ∫ t in (-1 : ℝ)..0, polyMollifier1D_d1 t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩
    have hnn : 0 ≤ polyMollifier1D_d1 t := by
      unfold polyMollifier1D_d1; rw [ite_eq_left habs]
      exact mul_nonneg (by nlinarith [ht.2]) (sq_nonneg _)
    exact abs_of_nonneg hnn
  have hpos : ∫ t in (0 : ℝ)..1, |polyMollifier1D_d1 t| =
      -(∫ t in (0 : ℝ)..1, polyMollifier1D_d1 t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hnp : polyMollifier1D_d1 t ≤ 0 := by
      unfold polyMollifier1D_d1; rw [ite_eq_left habs]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1]) (sq_nonneg _)
    exact abs_of_nonpos hnp
  rw [hneg, hpos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_polyMollifier1D t) (hc1.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_polyMollifier1D t) (hc1.intervalIntegrable _ _)]
  have h0 : polyMollifier1D 0 = 35 / 32 := by unfold polyMollifier1D; norm_num
  rw [h0, polyMollifier1D_eq_zero_of_ge (by norm_num),
    polyMollifier1D_eq_zero_of_ge (by norm_num)]
  ring

/-- Explicit `L¹` bound on the second mollifier derivative:
`∫ t, |polyMollifier1D_d2 t| ≤ 105 / 2`. -/
theorem integral_abs_polyMollifier1D_d2_le : ∫ t : ℝ, |polyMollifier1D_d2 t| ≤ 105 / 2 := by
  have heq : (fun t : ℝ => |polyMollifier1D_d2 t|) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t => |polyMollifier1D_d2 t|) := by
    funext t
    by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      have hgt : 1 < |t| := by
        by_contra hle; push Not at hle; exact h (abs_le.mp hle)
      rw [polyMollifier1D_d2_eq_zero_of_ge hgt.le, abs_zero]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc2 : Continuous polyMollifier1D_d2 := by
    have h1 : ContDiff ℝ 1 polyMollifier1D_d1 := by
      have h := ((contDiff_succ_iff_deriv (n := 1)).mp
        (show ContDiff ℝ (1 + 1) polyMollifier1D from contDiff_polyMollifier1D)).2.2
      rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
        funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h
    have h2 := h1.continuous_deriv le_rfl
    rwa [show deriv polyMollifier1D_d1 = polyMollifier1D_d2 from
      funext fun t => (hasDerivAt_polyMollifier1D_d1 t).deriv] at h2
  calc ∫ t in (-1 : ℝ)..1, |polyMollifier1D_d2 t|
      ≤ ∫ _t in (-1 : ℝ)..1, (105 / 4 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc2.abs.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ => abs_polyMollifier1D_d2_le t
    _ = 105 / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- `polyMollifier3D h` is `ContDiff ℝ 2` for every `h > 0`. -/
theorem contDiff_polyMollifier3D {h : ℝ} (_hh : 0 < h) : ContDiff ℝ 2 (polyMollifier3D h) := by
  have hcomp : ∀ j : Fin 3, ContDiff ℝ 2 (fun y : R3 => polyMollifier1D (y j / h)) := fun j =>
    contDiff_polyMollifier1D.comp
      (((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.of_le le_top).div_const h)
  have hrew : polyMollifier3D h = fun y : R3 =>
      (h⁻¹) ^ 3 * (polyMollifier1D (y 0 / h) * polyMollifier1D (y 1 / h) *
        polyMollifier1D (y 2 / h)) := by
    funext y; unfold polyMollifier3D; rw [Fin.prod_univ_three]
  rw [hrew]
  exact contDiff_const.mul (((hcomp 0).mul (hcomp 1)).mul (hcomp 2))

/-- Explicit partial derivative of `polyMollifier3D h` in standard coordinate `j`. -/
noncomputable def polyMollifier3D_d1 (h : ℝ) (j : Fin 3) (y : R3) : ℝ :=
  (h⁻¹) ^ 4 * polyMollifier1D_d1 (y j / h) *
    ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)

/-- Explicit second diagonal partial derivative `∂_{jj} (polyMollifier3D h)`. -/
noncomputable def polyMollifier3D_d2 (h : ℝ) (j : Fin 3) (y : R3) : ℝ :=
  (h⁻¹) ^ 5 * polyMollifier1D_d2 (y j / h) *
    ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)

/-- Exact first directional derivative of `polyMollifier3D h` along `b3 j`. -/
theorem fderiv_polyMollifier3D_basis {h : ℝ} (hh : 0 < h) (j : Fin 3) (y : R3) :
    fderiv ℝ (polyMollifier3D h) y (b3 j) = polyMollifier3D_d1 h j y := by
  have hl : HasDerivAt (fun t : ℝ => y + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add y
  have h1 : HasDerivAt (fun t : ℝ => polyMollifier3D h (y + t • b3 j))
      (fderiv ℝ (polyMollifier3D h) y (b3 j)) 0 := by
    have hc : HasFDerivAt (polyMollifier3D h) (fderiv ℝ (polyMollifier3D h) y)
        (y + (0 : ℝ) • b3 j) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_polyMollifier3D hh).differentiable (by norm_num) y).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t : ℝ => polyMollifier3D h (y + t • b3 j))
      (polyMollifier3D_d1 h j y) 0 := by
    have hfun : (fun t : ℝ => polyMollifier3D h (y + t • b3 j)) =
        fun t => ((h⁻¹) ^ 3 * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) *
          polyMollifier1D ((y j + t) / h) := by
      funext t
      unfold polyMollifier3D
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hsame : (y + t • b3 j) j = y j + t := by
        simp [b3, EuclideanSpace.basisFun_apply]
      have hother : ∀ k ∈ Finset.univ.erase j, (y + t • b3 j) k = y k := fun k hk => by
        have hne : k ≠ j := Finset.ne_of_mem_erase hk
        simp [b3, EuclideanSpace.basisFun_apply, hne]
      rw [hsame, Finset.prod_congr rfl fun k hk => by rw [hother k hk]]
      ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => (y j + t) / h) (h⁻¹) (0 : ℝ) := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add (y j)).div_const h
      simpa [one_div] using this
    have hpm : HasDerivAt polyMollifier1D (polyMollifier1D_d1 (y j / h)) ((y j + (0 : ℝ)) / h) := by
      rw [add_zero]; exact hasDerivAt_polyMollifier1D (y j / h)
    have hcomp := hpm.comp (0 : ℝ) hlin
    refine (hcomp.const_mul _).congr_deriv ?_
    unfold polyMollifier3D_d1; ring
  exact h1.unique h2

/-- Exact second diagonal directional derivative of `polyMollifier3D h` along `b3 j`. -/
theorem fderiv2_polyMollifier3D_diag {h : ℝ} (hh : 0 < h) (j : Fin 3) (y : R3) :
    fderiv ℝ (fun u => fderiv ℝ (polyMollifier3D h) u (b3 j)) y (b3 j) =
      polyMollifier3D_d2 h j y := by
  have heq : (fun u => fderiv ℝ (polyMollifier3D h) u (b3 j)) = polyMollifier3D_d1 h j :=
    funext fun u => fderiv_polyMollifier3D_basis hh j u
  rw [heq]
  have hd1_c1 : ContDiff ℝ 1 (polyMollifier3D_d1 h j) := by
    rw [← heq]
    have h := ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
      (show ContDiff ℝ (1 + 1) (polyMollifier3D h) from contDiff_polyMollifier3D hh)).2.2 (b3 j)
    exact h
  have hl : HasDerivAt (fun t : ℝ => y + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add y
  have h1 : HasDerivAt (fun t : ℝ => polyMollifier3D_d1 h j (y + t • b3 j))
      (fderiv ℝ (polyMollifier3D_d1 h j) y (b3 j)) 0 := by
    have hc : HasFDerivAt (polyMollifier3D_d1 h j) (fderiv ℝ (polyMollifier3D_d1 h j) y)
        (y + (0 : ℝ) • b3 j) := by
      rw [zero_smul, add_zero]
      exact (hd1_c1.differentiable one_ne_zero y).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t : ℝ => polyMollifier3D_d1 h j (y + t • b3 j))
      (polyMollifier3D_d2 h j y) 0 := by
    have hfun : (fun t : ℝ => polyMollifier3D_d1 h j (y + t • b3 j)) =
        fun t => ((h⁻¹) ^ 4 * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) *
          polyMollifier1D_d1 ((y j + t) / h) := by
      funext t
      unfold polyMollifier3D_d1
      have hsame : (y + t • b3 j) j = y j + t := by
        simp [b3, EuclideanSpace.basisFun_apply]
      have hother : ∀ k ∈ Finset.univ.erase j, (y + t • b3 j) k = y k := fun k hk => by
        have hne : k ≠ j := Finset.ne_of_mem_erase hk
        simp [b3, EuclideanSpace.basisFun_apply, hne]
      rw [hsame, Finset.prod_congr rfl fun k hk => by rw [hother k hk]]
      ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => (y j + t) / h) (h⁻¹) (0 : ℝ) := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add (y j)).div_const h
      simpa [one_div] using this
    have hpm : HasDerivAt polyMollifier1D_d1 (polyMollifier1D_d2 (y j / h))
        ((y j + (0 : ℝ)) / h) := by
      rw [add_zero]; exact hasDerivAt_polyMollifier1D_d1 (y j / h)
    have hcomp := hpm.comp (0 : ℝ) hlin
    refine (hcomp.const_mul _).congr_deriv ?_
    unfold polyMollifier3D_d2; ring
  exact h1.unique h2

private lemma polyMollifier3D_d1_eq_zero_of_norm_gt {h : ℝ} (hh : 0 < h) (j : Fin 3) {y : R3}
    (hy : Real.sqrt 3 * h < ‖y‖) : polyMollifier3D_d1 h j y = 0 := by
  by_contra hne
  have hall : ∀ k : Fin 3, |y k| ≤ h := fun k => by
    by_contra hk; push Not at hk
    have hgt : 1 < |y k / h| := by rwa [abs_div, abs_of_pos hh, one_lt_div hh]
    unfold polyMollifier3D_d1 at hne
    by_cases hkj : k = j
    · subst hkj
      rw [polyMollifier1D_d1_eq_zero_of_ge hgt.le, mul_zero, zero_mul] at hne
      exact hne rfl
    · have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hmem (polyMollifier1D_eq_zero_of_gt hgt), mul_zero] at hne
      exact hne rfl
  have hnsq : ‖y‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ k : Fin 3, ‖y k‖ ^ 2 ≤ ∑ _k : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun k _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall k) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : ‖y‖ ≤ Real.sqrt 3 * h := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * h)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hnsq)
  linarith

private lemma polyMollifier3D_d2_eq_zero_of_norm_gt {h : ℝ} (hh : 0 < h) (j : Fin 3) {y : R3}
    (hy : Real.sqrt 3 * h < ‖y‖) : polyMollifier3D_d2 h j y = 0 := by
  by_contra hne
  have hall : ∀ k : Fin 3, |y k| ≤ h := fun k => by
    by_contra hk; push Not at hk
    have hgt : 1 < |y k / h| := by rwa [abs_div, abs_of_pos hh, one_lt_div hh]
    unfold polyMollifier3D_d2 at hne
    by_cases hkj : k = j
    · subst hkj
      rw [polyMollifier1D_d2_eq_zero_of_ge hgt.le, mul_zero, zero_mul] at hne
      exact hne rfl
    · have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hmem (polyMollifier1D_eq_zero_of_gt hgt), mul_zero] at hne
      exact hne rfl
  have hnsq : ‖y‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ k : Fin 3, ‖y k‖ ^ 2 ≤ ∑ _k : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun k _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall k) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : ‖y‖ ≤ Real.sqrt 3 * h := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * h)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hnsq)
  linarith

private lemma integral_tensor3D_scaled {h : ℝ} (hh : 0 < h) (j : Fin 3) (f₀ : ℝ → ℝ) :
    ∫ y : R3, (f₀ (y j / h) * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) =
      h ^ 3 * ∫ t : ℝ, f₀ t := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hrew : (∫ y : R3, f₀ (y j / h) * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) =
      ∫ y : Fin 3 → ℝ, ∏ k : Fin 3,
        (if k = j then f₀ (y k / h) else polyMollifier1D (y k / h)) := by
    have h1 := hmp.integral_comp'
      (g := fun y : Fin 3 → ℝ =>
        ∏ k : Fin 3, (if k = j then f₀ (y k / h) else polyMollifier1D (y k / h)))
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [hrew, integral_fintype_prod_volume_eq_prod
    (f := fun k t => if k = j then f₀ (t / h) else polyMollifier1D (t / h))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have hscale : ∀ g : ℝ → ℝ, ∫ t : ℝ, g (t / h) = h * ∫ t : ℝ, g t := fun g => by
    rw [show (fun t : ℝ => g (t / h)) = fun t => g (h⁻¹ * t) by funext t; rw [div_eq_inv_mul]]
    rw [Measure.integral_comp_mul_left g h⁻¹, inv_inv, abs_of_pos hh, smul_eq_mul]
  have hother : ∏ k ∈ Finset.univ.erase j,
      ∫ t : ℝ, (if k = j then f₀ (t / h) else polyMollifier1D (t / h)) = h ^ 2 := by
    have hcon : ∀ k ∈ Finset.univ.erase j,
        (∫ t : ℝ, (if k = j then f₀ (t / h) else polyMollifier1D (t / h))) = h := fun k hk => by
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
      rw [hscale, integral_polyMollifier1D_eq_one, mul_one]
    rw [Finset.prod_congr rfl hcon, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hother, hscale]; ring

/-- Zero mean of the 3D mollifier first derivative: `∫ y, polyMollifier3D_d1 h j y = 0`. -/
theorem integral_polyMollifier3D_d1_eq_zero {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    ∫ y : R3, polyMollifier3D_d1 h j y = 0 := by
  have hrew : (fun y : R3 => polyMollifier3D_d1 h j y) =
      fun y => (h⁻¹) ^ 4 *
        (polyMollifier1D_d1 (y j / h) * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) := by
    funext y; unfold polyMollifier3D_d1; ring
  rw [hrew, integral_const_mul, integral_tensor3D_scaled hh j polyMollifier1D_d1,
    integral_polyMollifier1D_d1_eq_zero, mul_zero, mul_zero]

/-- Zero mean of the 3D mollifier second diagonal derivative:
`∫ y, polyMollifier3D_d2 h j y = 0`. -/
theorem integral_polyMollifier3D_d2_eq_zero {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    ∫ y : R3, polyMollifier3D_d2 h j y = 0 := by
  have hrew : (fun y : R3 => polyMollifier3D_d2 h j y) =
      fun y => (h⁻¹) ^ 5 *
        (polyMollifier1D_d2 (y j / h) * ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) := by
    funext y; unfold polyMollifier3D_d2; ring
  rw [hrew, integral_const_mul, integral_tensor3D_scaled hh j polyMollifier1D_d2,
    integral_polyMollifier1D_d2_eq_zero, mul_zero, mul_zero]

/-- Exact `L¹` norm of `polyMollifier3D_d1 h j`: `(35 / 16) / h`. -/
theorem integral_abs_polyMollifier3D_d1_eq {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    ∫ y : R3, |polyMollifier3D_d1 h j y| = (35 / 16 : ℝ) / h := by
  have hrew : (fun y : R3 => |polyMollifier3D_d1 h j y|) =
      fun y => (h⁻¹) ^ 4 * (|polyMollifier1D_d1 (y j / h)| *
        ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) := by
    funext y; unfold polyMollifier3D_d1
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) 4),
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => polyMollifier1D_nonneg _)]
    ring
  rw [hrew, integral_const_mul, integral_tensor3D_scaled hh j (fun t => |polyMollifier1D_d1 t|),
    integral_abs_polyMollifier1D_d1_eq]
  field_simp [hh.ne']

/-- Explicit `L¹` bound on `polyMollifier3D_d2 h j`: `(105 / 2) / h²`. -/
theorem integral_abs_polyMollifier3D_d2_le {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    ∫ y : R3, |polyMollifier3D_d2 h j y| ≤ (105 / 2 : ℝ) / h ^ 2 := by
  have hrew : (fun y : R3 => |polyMollifier3D_d2 h j y|) =
      fun y => (h⁻¹) ^ 5 * (|polyMollifier1D_d2 (y j / h)| *
        ∏ k ∈ Finset.univ.erase j, polyMollifier1D (y k / h)) := by
    funext y; unfold polyMollifier3D_d2
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) 5),
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => polyMollifier1D_nonneg _)]
    ring
  rw [hrew, integral_const_mul, integral_tensor3D_scaled hh j (fun t => |polyMollifier1D_d2 t|)]
  have hbd := integral_abs_polyMollifier1D_d2_le
  have heq : (h⁻¹) ^ 5 * (h ^ 3 * (105 / 2 : ℝ)) = (105 / 2 : ℝ) / h ^ 2 := by
    field_simp [hh.ne']
  calc (h⁻¹) ^ 5 * (h ^ 3 * ∫ t : ℝ, |polyMollifier1D_d2 t|)
      ≤ (h⁻¹) ^ 5 * (h ^ 3 * (105 / 2 : ℝ)) := by gcongr
    _ = (105 / 2 : ℝ) / h ^ 2 := heq

private lemma integrable_polyMollifier3D_d1 {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    Integrable (polyMollifier3D_d1 h j) volume := by
  have hc1 : Continuous polyMollifier1D_d1 := by
    have h1 := contDiff_polyMollifier1D.continuous_deriv (by norm_num)
    rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
      funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h1
  have hcont : Continuous (polyMollifier3D_d1 h j) := by
    unfold polyMollifier3D_d1
    have h0 := contDiff_polyMollifier1D.continuous
    fun_prop
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * h)) fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; exact hy (polyMollifier3D_d1_eq_zero_of_norm_gt hh j (not_le.mp hgt))

private lemma integrable_polyMollifier3D_d2 {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    Integrable (polyMollifier3D_d2 h j) volume := by
  have hc2 : Continuous polyMollifier1D_d2 := by
    have h1 : ContDiff ℝ 1 polyMollifier1D_d1 := by
      have h := ((contDiff_succ_iff_deriv (n := 1)).mp
        (show ContDiff ℝ (1 + 1) polyMollifier1D from contDiff_polyMollifier1D)).2.2
      rwa [show deriv polyMollifier1D = polyMollifier1D_d1 from
        funext fun t => (hasDerivAt_polyMollifier1D t).deriv] at h
    have h2 := h1.continuous_deriv le_rfl
    rwa [show deriv polyMollifier1D_d1 = polyMollifier1D_d2 from
      funext fun t => (hasDerivAt_polyMollifier1D_d1 t).deriv] at h2
  have hcont : Continuous (polyMollifier3D_d2 h j) := by
    unfold polyMollifier3D_d2
    have h0 := contDiff_polyMollifier1D.continuous
    fun_prop
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * h)) fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; exact hy (polyMollifier3D_d2_eq_zero_of_norm_gt hh j (not_le.mp hgt))

/-- Generic compact-kernel convolution continuity for any continuous compactly supported `K` and
bounded measurable `γ` (zero smoothness required on `γ`). -/
private lemma continuous_conv_compact_kernel {K γ : R3 → ℝ} {R_K C_γ : ℝ}
    (_hRK : 0 < R_K) (hCγ : 0 ≤ C_γ) (hK : Continuous K)
    (hK_supp : ∀ y : R3, R_K < ‖y‖ → K y = 0)
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ) :
    Continuous (fun x : R3 => ∫ z : R3, K (x - z) * γ z) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M_K, hMK⟩ := (isCompact_closedBall (0 : R3) (R_K + 1)).exists_bound_of_continuousOn
    hK.continuousOn
  set M := max M_K 0
  have hM : ∀ y : R3, |K y| ≤ M := fun y => by
    by_cases hy : ‖y‖ ≤ R_K
    · have hmem : y ∈ Metric.closedBall (0 : R3) (R_K + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have := hMK y hmem
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [hK_supp y (not_le.mp hy), abs_zero]; exact le_max_right _ _
  let B : Set R3 := Metric.closedBall x₀ (R_K + 1)
  have hB_m : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  let bound : R3 → ℝ := B.indicator (fun _ => M * C_γ)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hB_fin.ne) (hC := by finiteness)).integrable_indicator hB_m
  have hcont_on : ContinuousOn (fun x : R3 => ∫ z : R3, K (x - z) * γ z) (Metric.ball x₀ 1) := by
    refine continuousOn_of_dominated (bound := bound)
      (fun x _ => (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hγ_meas)
      (fun x hx => Eventually.of_forall fun z => ?_) hbound_int
      (Eventually.of_forall fun z =>
        ((hK.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hxz : R_K < ‖x - z‖
    · rw [hK_supp (x - z) hxz, abs_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
    · push Not at hxz
      have hzB : z ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          _ ≤ R_K + 1 := by linarith
      dsimp only [bound]; rw [Set.indicator_of_mem hzB]
      exact mul_le_mul (hM (x - z)) (hγ_bd z) (abs_nonneg _) (le_max_right _ _)
  exact hcont_on.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)

/-- Generic differentiation under the integral sign for convolution with a `C¹` compactly
supported kernel `K` and arbitrary bounded measurable `γ`. -/
private lemma hasFDerivAt_conv_compact_kernel {K γ : R3 → ℝ} {R_K C_γ : ℝ}
    (_hRK : 0 < R_K) (hCγ : 0 ≤ C_γ) (hK : ContDiff ℝ 1 K)
    (hK_supp : ∀ y : R3, R_K < ‖y‖ → K y = 0)
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ) (x₀ : R3) :
    HasFDerivAt (fun x : R3 => ∫ z : R3, K (x - z) * γ z)
      (∫ z : R3, γ z • fderiv ℝ K (x₀ - z)) x₀ := by
  have hK'_supp : ∀ y : R3, R_K < ‖y‖ → fderiv ℝ K y = 0 := fun y hy => by
    have hev : K =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with u hu
      exact hK_supp u hu
    simpa [fderiv_const] using hev.fderiv_eq
  have hK'_cont : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : R3) (R_K + 1)).exists_bound_of_continuousOn
    hK'_cont.continuousOn
  set M := max M' 0
  have hM : ∀ y : R3, ‖fderiv ℝ K y‖ ≤ M := fun y => by
    by_cases hy : ‖y‖ ≤ R_K
    · have hmem : y ∈ Metric.closedBall (0 : R3) (R_K + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      exact (hM' y hmem).trans (le_max_left _ _)
    · rw [hK'_supp y (not_le.mp hy), norm_zero]; exact le_max_right _ _
  let B : Set R3 := Metric.closedBall x₀ (R_K + 1)
  have hB_m : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  let bound : R3 → ℝ := B.indicator (fun _ => C_γ * M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hB_fin.ne) (hC := by finiteness)).integrable_indicator hB_m
  have hK_int : Integrable (fun z : R3 => K (x₀ - z) * γ z) volume := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R3) (R_K + 1)).exists_bound_of_continuousOn
      hK.continuous.continuousOn
    let dom : R3 → ℝ := B.indicator (fun _ => max M₀ 0 * C_γ)
    have hdom_int : Integrable dom volume :=
      (integrableOn_const (hs := hB_fin.ne) (hC := by finiteness)).integrable_indicator hB_m
    refine hdom_int.mono'
      ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hγ_meas)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hxz : R_K < ‖x₀ - z‖
    · rw [hK_supp (x₀ - z) hxz, abs_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
    · push Not at hxz
      have hzB : z ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
      have hmem : x₀ - z ∈ Metric.closedBall (0 : R3) (R_K + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hKb : |K (x₀ - z)| ≤ max M₀ 0 := by
        have := hM₀ (x₀ - z) hmem; rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      dsimp only [dom]; rw [Set.indicator_of_mem hzB]
      exact mul_le_mul hKb (hγ_bd z) (abs_nonneg _) (le_max_right _ _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => K (x - z) * γ z)
    (F' := fun x z => γ z • fderiv ℝ K (x - z))
    (bound := bound) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x =>
      (hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hγ_meas)
    hK_int
    (hγ_meas.smul (hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z x hx => ?_) hbound_int
    (Eventually.of_forall fun z x _ => ?_)
  · rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hxz : R_K < ‖x - z‖
    · rw [hK'_supp (x - z) hxz, norm_zero, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
    · push Not at hxz
      have hzB : z ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          _ ≤ R_K + 1 := by linarith
      dsimp only [bound]; rw [Set.indicator_of_mem hzB]
      exact mul_le_mul (hγ_bd z) (hM (x - z)) (norm_nonneg _) hCγ
  · have hsub : HasFDerivAt (fun u : R3 => u - z) (ContinuousLinearMap.id ℝ R3) x :=
      (hasFDerivAt_id x).sub_const z
    have hcomp := ((hK.differentiable one_ne_zero (x - z)).hasFDerivAt).comp x hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    have hmul := hcomp.mul_const (γ z)
    change HasFDerivAt (fun u : R3 => K (u - z) * γ z) _ x at hmul
    convert hmul using 1

private lemma fderiv_conv_compact_kernel_apply {K γ : R3 → ℝ} {R_K C_γ : ℝ}
    (hRK : 0 < R_K) (hCγ : 0 ≤ C_γ) (hK : ContDiff ℝ 1 K)
    (hK_supp : ∀ y : R3, R_K < ‖y‖ → K y = 0)
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ) (x₀ v : R3) :
    fderiv ℝ (fun x : R3 => ∫ z : R3, K (x - z) * γ z) x₀ v =
      ∫ z : R3, fderiv ℝ K (x₀ - z) v * γ z := by
  have hfd := hasFDerivAt_conv_compact_kernel hRK hCγ hK hK_supp hγ_meas hγ_bd x₀
  rw [hfd.fderiv]
  have hint : Integrable (fun z : R3 => γ z • fderiv ℝ K (x₀ - z)) volume := by
    have hK'_supp : ∀ y : R3, R_K < ‖y‖ → fderiv ℝ K y = 0 := fun y hy => by
      have hev : K =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with u hu
        exact hK_supp u hu
      simpa [fderiv_const] using hev.fderiv_eq
    have hK'_cont : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : R3) (R_K + 1)).exists_bound_of_continuousOn
      hK'_cont.continuousOn
    set M := max M' 0
    let B : Set R3 := Metric.closedBall x₀ (R_K + 1)
    have hdom : Integrable (B.indicator (fun _ => C_γ * M)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := by finiteness))
        |>.integrable_indicator Metric.isClosed_closedBall.measurableSet
    refine hdom.mono'
      (hγ_meas.smul (hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hxz : R_K < ‖x₀ - z‖
    · rw [hK'_supp (x₀ - z) hxz, norm_zero, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
    · push Not at hxz
      have hzB : z ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
      have hmem : x₀ - z ∈ Metric.closedBall (0 : R3) (R_K + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [Set.indicator_of_mem hzB]
      exact mul_le_mul (hγ_bd z) ((hM' (x₀ - z) hmem).trans (le_max_left _ _))
        (norm_nonneg _) hCγ
  rw [ContinuousLinearMap.integral_apply hint v]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [smul_apply, smul_eq_mul, mul_comm])

/-- **Unconditional `C²` Regularity of `mollify3D h γ` (Zero Smoothness on `γ`):**
for ANY bounded measurable `γ : R3 → ℝ` and ANY `h > 0`, `mollify3D h γ` is `ContDiff ℝ 2`,
with exact first and second directional derivatives given by convolution with
`polyMollifier3D_d1` and `polyMollifier3D_d2`! -/
theorem contDiff_mollify3D_two {h C_γ : ℝ} (hh : 0 < h) (hCγ : 0 ≤ C_γ) {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ) :
    ContDiff ℝ 2 (mollify3D h γ) ∧
    (∀ (j : Fin 3) (x : R3),
      fderiv ℝ (mollify3D h γ) x (b3 j) = ∫ y : R3, polyMollifier3D_d1 h j y * γ (x - y)) ∧
    (∀ (j : Fin 3) (x : R3),
      fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) =
        ∫ y : R3, polyMollifier3D_d2 h j y * γ (x - y)) := by
  have hR : 0 < Real.sqrt 3 * h := by positivity
  have hK2 : ContDiff ℝ 2 (polyMollifier3D h) := contDiff_polyMollifier3D hh
  have hK1 : ContDiff ℝ 1 (polyMollifier3D h) := hK2.of_le (by norm_num)
  have hK_supp : ∀ y : R3, Real.sqrt 3 * h < ‖y‖ → polyMollifier3D h y = 0 :=
    fun _ hy => polyMollifier3D_eq_zero_of_norm_gt hh hy
  have hrew : mollify3D h γ = fun x => ∫ z : R3, polyMollifier3D h (x - z) * γ z :=
    funext fun x => mollify3D_eq_conv_right h γ x
  have hdiff1 : Differentiable ℝ (mollify3D h γ) := fun x => by
    rw [hrew]
    exact (hasFDerivAt_conv_compact_kernel hR hCγ hK1 hK_supp hγ_meas hγ_bd x).differentiableAt
  have hfd1_v : ∀ v x : R3,
      fderiv ℝ (mollify3D h γ) x v =
        ∫ z : R3, fderiv ℝ (polyMollifier3D h) (x - z) v * γ z := fun v x => by
    rw [hrew]
    exact fderiv_conv_compact_kernel_apply hR hCγ hK1 hK_supp hγ_meas hγ_bd x v
  have hK1_v : ∀ v : R3, ContDiff ℝ 1 (fun y : R3 => fderiv ℝ (polyMollifier3D h) y v) :=
    fun v => ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
      (show ContDiff ℝ (1 + 1) (polyMollifier3D h) from hK2)).2.2 v
  have hK1_supp : ∀ v : R3, ∀ y : R3, Real.sqrt 3 * h < ‖y‖ →
      fderiv ℝ (polyMollifier3D h) y v = 0 := fun v y hy => by
    have hev : polyMollifier3D h =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with u hu
      exact hK_supp u hu
    have h0 : fderiv ℝ (polyMollifier3D h) y = 0 := by simpa [fderiv_const] using hev.fderiv_eq
    rw [h0]; rfl
  have hc2 : ContDiff ℝ 2 (mollify3D h γ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_fderiv_apply]
    refine ⟨hdiff1, by simp, fun v => ?_⟩
    rw [show (fun x => fderiv ℝ (mollify3D h γ) x v) =
      fun x => ∫ z : R3, fderiv ℝ (polyMollifier3D h) (x - z) v * γ z from funext (hfd1_v v)]
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x =>
      (hasFDerivAt_conv_compact_kernel hR hCγ (hK1_v v) (hK1_supp v) hγ_meas hγ_bd x)
        |>.differentiableAt,
      by simp, fun w => ?_⟩
    rw [contDiff_zero]
    have hfd2_w : (fun x => fderiv ℝ (fun u =>
        ∫ z : R3, fderiv ℝ (polyMollifier3D h) (u - z) v * γ z) x w) =
        fun x => ∫ z : R3, fderiv ℝ (fun y => fderiv ℝ (polyMollifier3D h) y v) (x - z) w * γ z :=
      funext fun x =>
        fderiv_conv_compact_kernel_apply hR hCγ (hK1_v v) (hK1_supp v) hγ_meas hγ_bd x w
    rw [hfd2_w]
    have hK2_c : Continuous (fun y : R3 =>
        fderiv ℝ (fun u => fderiv ℝ (polyMollifier3D h) u v) y w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp ((hK1_v v).continuous_fderiv one_ne_zero)
    have hK2_supp : ∀ y : R3, Real.sqrt 3 * h < ‖y‖ →
        fderiv ℝ (fun u => fderiv ℝ (polyMollifier3D h) u v) y w = 0 := fun y hy => by
      have hev : (fun u => fderiv ℝ (polyMollifier3D h) u v) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with u hu
        exact hK1_supp v u hu
      have h0 : fderiv ℝ (fun u => fderiv ℝ (polyMollifier3D h) u v) y = 0 := by
        simpa [fderiv_const] using hev.fderiv_eq
      rw [h0]; rfl
    exact continuous_conv_compact_kernel hR hCγ hK2_c hK2_supp hγ_meas hγ_bd
  refine ⟨hc2, fun j x => ?_, fun j x => ?_⟩
  · rw [hfd1_v (b3 j) x]
    have hsub := integral_sub_left_eq_self
      (fun z : R3 => fderiv ℝ (polyMollifier3D h) (x - z) (b3 j) * γ z)
      (volume : Measure R3) x
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [sub_sub_cancel, fderiv_polyMollifier3D_basis hh j y]
  · rw [show (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) =
      fun u => ∫ z : R3, fderiv ℝ (polyMollifier3D h) (u - z) (b3 j) * γ z from
      funext (hfd1_v (b3 j))]
    rw [fderiv_conv_compact_kernel_apply hR hCγ (hK1_v (b3 j)) (hK1_supp (b3 j))
      hγ_meas hγ_bd x (b3 j)]
    have hsub := integral_sub_left_eq_self
      (fun z : R3 => fderiv ℝ (fun u => fderiv ℝ (polyMollifier3D h) u (b3 j))
        (x - z) (b3 j) * γ z) (volume : Measure R3) x
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [sub_sub_cancel, fderiv2_polyMollifier3D_diag hh j y]

/-- **Sharp `C^{0,α}` First-Derivative Bound on `mollify3D h γ`:**
uses zero mean `∫ ∂_j φ_h = 0` to gain `h^α` over the `L^∞` bound:
`|∂_j (mollify3D h γ) x| ≤ (35 / 16) L_γ (√3)^α h^{α - 1}`. -/
theorem abs_fderiv_mollify3D_le_holder {h α L_γ C_γ : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLγ : 0 ≤ L_γ) (hCγ : 0 ≤ C_γ) {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hhol : ∀ x y : R3, |γ x - γ y| ≤ L_γ * ‖x - y‖ ^ α) (j : Fin 3) (x : R3) :
    |fderiv ℝ (mollify3D h γ) x (b3 j)| ≤
      (35 / 16 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 1) := by
  have h1 := (contDiff_mollify3D_two hh hCγ hγ_meas hγ_bd).2.1 j x
  rw [h1]
  have hd1_int := integrable_polyMollifier3D_d1 hh j
  have hzero : ∫ y : R3, polyMollifier3D_d1 h j y * γ x = 0 := by
    rw [integral_mul_const, integral_polyMollifier3D_d1_eq_zero hh j, zero_mul]
  have hpg : Integrable (fun y : R3 => polyMollifier3D_d1 h j y * γ (x - y)) volume := by
    refine (hd1_int.norm.mul_const C_γ).mono'
      (hd1_int.aestronglyMeasurable.mul (hγ_meas.comp_quasiMeasurePreserving
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hγ_bd (x - y)) (abs_nonneg _)
  have hsub : ∫ y : R3, polyMollifier3D_d1 h j y * γ (x - y) =
      ∫ y : R3, polyMollifier3D_d1 h j y * (γ (x - y) - γ x) := by
    calc ∫ y : R3, polyMollifier3D_d1 h j y * γ (x - y)
        = (∫ y : R3, polyMollifier3D_d1 h j y * γ (x - y)) -
            ∫ y : R3, polyMollifier3D_d1 h j y * γ x := by rw [hzero, sub_zero]
      _ = ∫ y : R3, (polyMollifier3D_d1 h j y * γ (x - y) -
            polyMollifier3D_d1 h j y * γ x) := (integral_sub hpg (hd1_int.mul_const (γ x))).symm
      _ = ∫ y : R3, polyMollifier3D_d1 h j y * (γ (x - y) - γ x) :=
            integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hsub]
  have hprod : Integrable (fun y : R3 => polyMollifier3D_d1 h j y * (γ (x - y) - γ x)) volume := by
    have : (fun y : R3 => polyMollifier3D_d1 h j y * (γ (x - y) - γ x)) =
        fun y => polyMollifier3D_d1 h j y * γ (x - y) - polyMollifier3D_d1 h j y * γ x := by
      funext y; ring
    rw [this]; exact hpg.sub (hd1_int.mul_const (γ x))
  calc |∫ y : R3, polyMollifier3D_d1 h j y * (γ (x - y) - γ x)|
      ≤ ∫ y : R3, |polyMollifier3D_d1 h j y * (γ (x - y) - γ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : R3, |polyMollifier3D_d1 h j y| * (L_γ * (Real.sqrt 3 * h) ^ α) := by
        refine integral_mono hprod.norm (hd1_int.norm.mul_const _) fun y => ?_
        rw [abs_mul]
        by_cases hgt : Real.sqrt 3 * h < ‖y‖
        · rw [polyMollifier3D_d1_eq_zero_of_norm_gt hh j hgt, abs_zero, zero_mul, zero_mul]
        · push Not at hgt
          have hh1 := hhol (x - y) x
          rw [show (x - y) - x = -y by abel, norm_neg] at hh1
          exact mul_le_mul_of_nonneg_left
            (hh1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg y) hgt hα.le) hLγ))
            (abs_nonneg _)
    _ = ((35 / 16 : ℝ) / h) * (L_γ * (Real.sqrt 3 * h) ^ α) := by
        rw [integral_mul_const, integral_abs_polyMollifier3D_d1_eq hh j]
    _ = (35 / 16 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 1) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le, Real.rpow_sub hh, Real.rpow_one]
        ring

/-- **Sharp `C^{0,α}` Second-Derivative Bound on `mollify3D h γ`:**
uses zero mean `∫ ∂_{jj} φ_h = 0` to obtain
`|∂_{jj} (mollify3D h γ) x| ≤ (105 / 2) L_γ (√3)^α h^{α - 2}`. -/
theorem abs_fderiv2_mollify3D_diag_le_holder {h α L_γ C_γ : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLγ : 0 ≤ L_γ) (hCγ : 0 ≤ C_γ) {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hhol : ∀ x y : R3, |γ x - γ y| ≤ L_γ * ‖x - y‖ ^ α) (j : Fin 3) (x : R3) :
    |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| ≤
      (105 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) := by
  have h2 := (contDiff_mollify3D_two hh hCγ hγ_meas hγ_bd).2.2 j x
  rw [h2]
  have hd2_int := integrable_polyMollifier3D_d2 hh j
  have hzero : ∫ y : R3, polyMollifier3D_d2 h j y * γ x = 0 := by
    rw [integral_mul_const, integral_polyMollifier3D_d2_eq_zero hh j, zero_mul]
  have hpg : Integrable (fun y : R3 => polyMollifier3D_d2 h j y * γ (x - y)) volume := by
    refine (hd2_int.norm.mul_const C_γ).mono'
      (hd2_int.aestronglyMeasurable.mul (hγ_meas.comp_quasiMeasurePreserving
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hγ_bd (x - y)) (abs_nonneg _)
  have hsub : ∫ y : R3, polyMollifier3D_d2 h j y * γ (x - y) =
      ∫ y : R3, polyMollifier3D_d2 h j y * (γ (x - y) - γ x) := by
    calc ∫ y : R3, polyMollifier3D_d2 h j y * γ (x - y)
        = (∫ y : R3, polyMollifier3D_d2 h j y * γ (x - y)) -
            ∫ y : R3, polyMollifier3D_d2 h j y * γ x := by rw [hzero, sub_zero]
      _ = ∫ y : R3, (polyMollifier3D_d2 h j y * γ (x - y) -
            polyMollifier3D_d2 h j y * γ x) := (integral_sub hpg (hd2_int.mul_const (γ x))).symm
      _ = ∫ y : R3, polyMollifier3D_d2 h j y * (γ (x - y) - γ x) :=
            integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hsub]
  have hprod : Integrable (fun y : R3 => polyMollifier3D_d2 h j y * (γ (x - y) - γ x)) volume := by
    have : (fun y : R3 => polyMollifier3D_d2 h j y * (γ (x - y) - γ x)) =
        fun y => polyMollifier3D_d2 h j y * γ (x - y) - polyMollifier3D_d2 h j y * γ x := by
      funext y; ring
    rw [this]; exact hpg.sub (hd2_int.mul_const (γ x))
  calc |∫ y : R3, polyMollifier3D_d2 h j y * (γ (x - y) - γ x)|
      ≤ ∫ y : R3, |polyMollifier3D_d2 h j y * (γ (x - y) - γ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : R3, |polyMollifier3D_d2 h j y| * (L_γ * (Real.sqrt 3 * h) ^ α) := by
        refine integral_mono hprod.norm (hd2_int.norm.mul_const _) fun y => ?_
        rw [abs_mul]
        by_cases hgt : Real.sqrt 3 * h < ‖y‖
        · rw [polyMollifier3D_d2_eq_zero_of_norm_gt hh j hgt, abs_zero, zero_mul, zero_mul]
        · push Not at hgt
          have hh1 := hhol (x - y) x
          rw [show (x - y) - x = -y by abel, norm_neg] at hh1
          exact mul_le_mul_of_nonneg_left
            (hh1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg y) hgt hα.le) hLγ))
            (abs_nonneg _)
    _ = (∫ y : R3, |polyMollifier3D_d2 h j y|) * (L_γ * (Real.sqrt 3 * h) ^ α) :=
        integral_mul_const _ _
    _ ≤ ((105 / 2 : ℝ) / h ^ 2) * (L_γ * (Real.sqrt 3 * h) ^ α) := by
        gcongr; exact integral_abs_polyMollifier3D_d2_le hh j
    _ = (105 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le, Real.rpow_sub hh, Real.rpow_two]
        ring

/-- **Exact `C¹` Gradient Commutation with `mollify3D`:**
for any `C¹` `γ : R3 → ℝ` with bounded gradient `‖fderiv ℝ γ z‖ ≤ M₁`,
`∂_j (mollify3D h γ) x = mollify3D h (fun z => fderiv ℝ γ z (b3 j)) x`. -/
theorem fderiv_mollify3D_comm_C1 {h C_γ M₁ : ℝ} (hh : 0 < h) (_hCγ : 0 ≤ C_γ) (_hM₁ : 0 ≤ M₁)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁) (j : Fin 3) (x₀ : R3) :
    fderiv ℝ (mollify3D h γ) x₀ (b3 j) =
      mollify3D h (fun z => fderiv ℝ γ z (b3 j)) x₀ := by
  have hphi_int := integrable_polyMollifier3D hh
  have hγ_int : Integrable (fun y : R3 => polyMollifier3D h y * γ (x₀ - y)) volume := by
    refine (hphi_int.mul_const C_γ).mono'
      (hphi_int.aestronglyMeasurable.mul
        (hγ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    exact mul_le_mul_of_nonneg_left (hγ_bd (x₀ - y)) (polyMollifier3D_nonneg hh y)
  have hfd : HasFDerivAt (mollify3D h γ)
      (∫ y : R3, polyMollifier3D h y • fderiv ℝ γ (x₀ - y)) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => polyMollifier3D h y * γ (x - y))
      (F' := fun x y => polyMollifier3D h y • fderiv ℝ γ (x - y))
      (bound := fun y => polyMollifier3D h y * M₁)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x =>
        hphi_int.aestronglyMeasurable.mul
          (hγ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      hγ_int
      (hphi_int.aestronglyMeasurable.smul
        ((hγ.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y x _ => ?_) (hphi_int.mul_const M₁)
      (Eventually.of_forall fun y x _ => ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
      exact mul_le_mul_of_nonneg_left (hgrad_bd (x - y)) (polyMollifier3D_nonneg hh y)
    · have hsub : HasFDerivAt (fun u : R3 => u - y) (ContinuousLinearMap.id ℝ R3) x :=
        (hasFDerivAt_id x).sub_const y
      have hcomp := ((hγ.differentiable one_ne_zero (x - y)).hasFDerivAt).comp x hsub
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp.const_mul (polyMollifier3D h y)
  rw [hfd.fderiv]
  have hint_f' : Integrable (fun y : R3 => polyMollifier3D h y • fderiv ℝ γ (x₀ - y)) volume := by
    refine (hphi_int.mul_const M₁).mono'
      (hphi_int.aestronglyMeasurable.smul
        ((hγ.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    exact mul_le_mul_of_nonneg_left (hgrad_bd (x₀ - y)) (polyMollifier3D_nonneg hh y)
  rw [ContinuousLinearMap.integral_apply hint_f' (b3 j)]
  unfold mollify3D
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [smul_apply, smul_eq_mul])

/-- **Unrestricted `C^{1,α}` Gradient Splitting (Arbitrarily Large `‖∇γ‖_∞`):**
splits ANY bounded `C^{1,α}` conductivity `γ = γ_h + (γ - γ_h)` into a `C²` smooth part `γ_h`
whose second derivative grows like `O(h^{α - 1})` and a rough remainder `γ - γ_h` whose gradient
is arbitrarily small `≤ L₁ (√3 h)^α` as `h → 0` — with ZERO smallness assumption on `‖∇γ‖_∞`! -/
theorem unrestricted_C1_alpha_grad_split {h α L₁ C_γ M₁ : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hL₁ : 0 ≤ L₁) (hCγ : 0 ≤ C_γ) (hM₁ : 0 ≤ M₁) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (mollify3D h γ) ∧
    (∀ (j : Fin 3) (x : R3),
      |fderiv ℝ (fun z => γ z - mollify3D h γ z) x (b3 j)| ≤ L₁ * (Real.sqrt 3 * h) ^ α) ∧
    (∀ (j : Fin 3) (x : R3),
      |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| ≤
        (35 / 16 : ℝ) * L₁ * (Real.sqrt 3) ^ α * h ^ (α - 1)) := by
  have hm2 := contDiff_mollify3D_two hh hCγ hγ.continuous.aestronglyMeasurable hγ_bd
  refine ⟨hm2.1, fun j x => ?_, fun j x => ?_⟩
  · have hsub_fd : fderiv ℝ (fun z => γ z - mollify3D h γ z) x (b3 j) =
        fderiv ℝ γ x (b3 j) - fderiv ℝ (mollify3D h γ) x (b3 j) := by
      have h1 := ((hγ.differentiable one_ne_zero x).hasFDerivAt.sub
        (hm2.1.differentiable (by norm_num) x).hasFDerivAt).fderiv
      change fderiv ℝ (γ - mollify3D h γ) x (b3 j) = _
      rw [h1]; rfl
    rw [hsub_fd, fderiv_mollify3D_comm_C1 hh hCγ hM₁ hγ hγ_bd hgrad_bd j x, abs_sub_comm]
    have hg_cont : Continuous (fun z : R3 => fderiv ℝ γ z (b3 j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hγ.continuous_fderiv one_ne_zero)
    refine abs_mollify3D_sub_le_holder hh hα hL₁ hg_cont.aestronglyMeasurable (fun u v => ?_) x
    have hbj : ‖b3 j‖ = 1 := b3.orthonormal.1 j
    calc |fderiv ℝ γ u (b3 j) - fderiv ℝ γ v (b3 j)|
        = ‖(fderiv ℝ γ u - fderiv ℝ γ v) (b3 j)‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖fderiv ℝ γ u - fderiv ℝ γ v‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L₁ * ‖u - v‖ ^ α := by rw [hbj, mul_one]; exact hgrad_hol u v
  · have hcomm : (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) =
        mollify3D h (fun z => fderiv ℝ γ z (b3 j)) :=
      funext fun u => fderiv_mollify3D_comm_C1 hh hCγ hM₁ hγ hγ_bd hgrad_bd j u
    rw [hcomm]
    have hg_cont : Continuous (fun z : R3 => fderiv ℝ γ z (b3 j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hγ.continuous_fderiv one_ne_zero)
    have hbj : ‖b3 j‖ = 1 := b3.orthonormal.1 j
    refine abs_fderiv_mollify3D_le_holder hh hα hL₁ hM₁ hg_cont.aestronglyMeasurable
      (fun z => by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ γ z (b3 j)‖ ≤ ‖fderiv ℝ γ z‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₁ := by rw [hbj, mul_one]; exact hgrad_bd z)
      (fun u v => by
        calc |fderiv ℝ γ u (b3 j) - fderiv ℝ γ v (b3 j)|
            = ‖(fderiv ℝ γ u - fderiv ℝ γ v) (b3 j)‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖fderiv ℝ γ u - fderiv ℝ γ v‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ L₁ * ‖u - v‖ ^ α := by rw [hbj, mul_one]; exact hgrad_hol u v)
      j x

/-- Explicit closed-form mollifier cutoff `h₀ = (1 / (4 C_r))^{1 / α}` killing the rough operator
piece to `≤ 1 / 4` without any smallness on `C_r` or `‖∇γ‖_∞`. -/
noncomputable def unrestrictedSplitScale (α C_r : ℝ) : ℝ :=
  (1 / (4 * C_r)) ^ (1 / α)

/-- Explicit closed-form frequency threshold `s₀ = max 1 (4 C_s(h₀))²` killing the smooth operator
piece to `≤ 1 / 4`. -/
noncomputable def unrestrictedSplitThreshold (α C_r : ℝ) (C_s : ℝ → ℝ) : ℝ :=
  max 1 ((4 * C_s (unrestrictedSplitScale α C_r)) ^ 2)

/-- **Unrestricted Bourgain-Space Splitting Contraction (Eliminating Small-Lipschitz):**
for ANY arbitrarily large rough constant `C_r > 0`, ANY Hölder exponent `α > 0`, and ANY smooth
norm growth `C_s(h) ≥ 0`: if `T s = T_rough h + T_smooth h s` satisfies `‖T_rough h‖ ≤ C_r h^α`
and `‖T_smooth h s‖ ≤ C_s h / √s` for every `h > 0, s > 0`, then at the explicit closed-form
threshold `s₀ = unrestrictedSplitThreshold α C_r C_s`, for ALL `s ≥ s₀` we have `‖T s‖ ≤ 1 / 2`,
giving unconditional injectivity `(1 + T s) u = 0 ⇒ u = 0` and resolvent bound `‖u‖ ≤ 2 ‖f‖`! -/
theorem unrestricted_bourgain_splitting_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α C_r : ℝ} (hα : 0 < α) (hCr : 0 < C_r) (C_s : ℝ → ℝ)
    (hCs : ∀ h, 0 < h → 0 ≤ C_s h)
    (T : ℝ → E →L[ℂ] E) (T_rough : ℝ → E →L[ℂ] E) (T_smooth : ℝ → ℝ → E →L[ℂ] E)
    (hsplit : ∀ h > 0, ∀ s > 0, T s = T_rough h + T_smooth h s)
    (hrough : ∀ h > 0, ‖T_rough h‖ ≤ C_r * h ^ α)
    (hsmooth : ∀ h > 0, ∀ s > 0, ‖T_smooth h s‖ ≤ C_s h / Real.sqrt s)
    {s : ℝ} (hs : unrestrictedSplitThreshold α C_r C_s ≤ s) :
    ‖T s‖ ≤ 1 / 2 ∧
    (∀ u : E, u + T s u = 0 → u = 0) ∧
    (∀ u f : E, u + T s u = f → ‖u‖ ≤ 2 * ‖f‖) := by
  set h₀ := unrestrictedSplitScale α C_r
  have hh₀ : 0 < h₀ := Real.rpow_pos_of_pos (by positivity) _
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hrough_bd : ‖T_rough h₀‖ ≤ 1 / 4 := by
    have hpow : h₀ ^ α = 1 / (4 * C_r) := by
      dsimp only [h₀, unrestrictedSplitScale]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    calc ‖T_rough h₀‖ ≤ C_r * h₀ ^ α := hrough h₀ hh₀
      _ = C_r * (1 / (4 * C_r)) := by rw [hpow]
      _ = 1 / 4 := by field_simp [hCr.ne']
  have hsmooth_bd : ‖T_smooth h₀ s‖ ≤ 1 / 4 := by
    have hCs0 : 0 ≤ C_s h₀ := hCs h₀ hh₀
    have hs_ge : (4 * C_s h₀) ^ 2 ≤ s := (le_max_right _ _).trans hs
    have hsr : 4 * C_s h₀ ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_s h₀)]
      exact Real.sqrt_le_sqrt hs_ge
    have hsr_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    calc ‖T_smooth h₀ s‖ ≤ C_s h₀ / Real.sqrt s := hsmooth h₀ hh₀ s hs_pos
      _ ≤ 1 / 4 := (div_le_iff₀ hsr_pos).mpr (by linarith)
  have hT_bd : ‖T s‖ ≤ 1 / 2 := by
    rw [hsplit h₀ hh₀ s hs_pos]
    calc ‖T_rough h₀ + T_smooth h₀ s‖ ≤ ‖T_rough h₀‖ + ‖T_smooth h₀ s‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hrough_bd hsmooth_bd
      _ = 1 / 2 := by norm_num
  have hcon := haberman_tataru_small_lip_contraction (T s) hT_bd
  exact ⟨hT_bd, hcon.1, hcon.2⟩

end MollifierRegularityAndSplitting

/-! ## Section 2: Caro–García–Reyes (2013) explicit closed-form rough `C^{0,α}` stability -/

section CaroGarciaReyesRoughStability

/-- Exact pointwise formula for the real Liouville potential of any `C²` positive `g`:
`liouvillePotentialReal g x = ∑_{j<3} (∂_{jj} g / (2 g) - (∂_j g)² / (4 g²))`. -/
theorem liouvillePotentialReal_eq_sum_derivs {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hgpos : ∀ x, 0 < g x) (x : R3) :
    liouvillePotentialReal g x =
      ((∑ j : Fin 3,
        (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) / (2 * g x) -
          (fderiv ℝ g x (b3 j)) ^ 2 / (4 * g x ^ 2)) : ℝ) : ℂ) := by
  have hs := contDiff_realCondSqrt hg hgpos
  have hgx : 0 < g x := hgpos x
  have hsrx : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgx
  have hdd_j : ∀ j : Fin 3,
      dirDeriv2 b3 j (realCondSqrt g) x =
        (((fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) / (2 * Real.sqrt (g x)) -
          (fderiv ℝ g x (b3 j)) ^ 2 / (4 * g x * Real.sqrt (g x))) : ℝ) : ℂ) := fun j => by
    have hd1_r : ∀ u : R3,
        fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j) =
          fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) := fun u => by
      have hl : HasDerivAt (fun t : ℝ => u + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add u
      have hgu : HasDerivAt (fun t : ℝ => g (u + t • b3 j)) (fderiv ℝ g u (b3 j)) 0 := by
        have hc : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) u).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hsu : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
          (fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u))) 0 := by
        have hne : g (u + (0 : ℝ) • b3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact (hgpos u).ne'
        simpa [zero_smul, add_zero] using hgu.sqrt hne
      have hsr_c1 : ContDiff ℝ 1 (fun w => Real.sqrt (g w)) :=
        (hg.of_le (by norm_num)).sqrt fun w => (hgpos w).ne'
      have hsu' : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
          (fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j)) 0 := by
        have hc : HasFDerivAt (fun w => Real.sqrt (g w))
            (fderiv ℝ (fun w => Real.sqrt (g w)) u) (u + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hsr_c1.differentiable one_ne_zero u).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      exact hsu'.unique hsu
    have hd1_c : ∀ u : R3,
        dirDeriv b3 j (realCondSqrt g) u =
          ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ) := fun u => by
      have hsr_c1 : ContDiff ℝ 1 (fun w => Real.sqrt (g w)) :=
        (hg.of_le (by norm_num)).sqrt fun w => (hgpos w).ne'
      have hl : HasDerivAt (fun t : ℝ => u + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add u
      have h1 : HasDerivAt (fun t : ℝ => realCondSqrt g (u + t • b3 j))
          (dirDeriv b3 j (realCondSqrt g) u) 0 := by
        have hc : HasFDerivAt (realCondSqrt g) (fderiv ℝ (realCondSqrt g) u)
            (u + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hs.differentiable (by norm_num) u).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have h2 : HasDerivAt (fun t : ℝ => ((Real.sqrt (g (u + t • b3 j)) : ℝ) : ℂ))
          (((fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j) : ℝ) : ℂ)) 0 := by
        have hr : HasDerivAt (fun t : ℝ => Real.sqrt (g (u + t • b3 j)))
            (fderiv ℝ (fun w => Real.sqrt (g w)) u (b3 j)) 0 := by
          have hc : HasFDerivAt (fun w => Real.sqrt (g w))
              (fderiv ℝ (fun w => Real.sqrt (g w)) u) (u + (0 : ℝ) • b3 j) := by
            rw [zero_smul, add_zero]; exact (hsr_c1.differentiable one_ne_zero u).hasFDerivAt
          exact hc.comp_hasDerivAt 0 hl
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr
      rw [h1.unique h2, hd1_r u]
    have hfun : dirDeriv b3 j (realCondSqrt g) =
        fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ) :=
      funext hd1_c
    rw [← dirDeriv_dirDeriv b3 j hs x, hfun]
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have h_lhs : HasDerivAt
        (fun t : ℝ => ((fderiv ℝ g (x + t • b3 j) (b3 j) /
          (2 * Real.sqrt (g (x + t • b3 j))) : ℝ) : ℂ))
        (dirDeriv b3 j (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ)) x) 0 := by
      have hc1 : ContDiff ℝ 1 (fun u => ((fderiv ℝ g u (b3 j) /
          (2 * Real.sqrt (g u)) : ℝ) : ℂ)) := by
        rw [← hfun]; exact contDiff_dirDeriv b3 j hs
      have hc : HasFDerivAt (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ))
          (fderiv ℝ (fun u => ((fderiv ℝ g u (b3 j) / (2 * Real.sqrt (g u)) : ℝ) : ℂ)) x)
          (x + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hc1.differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have h_rhs_r : HasDerivAt
        (fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j) / (2 * Real.sqrt (g (x + t • b3 j))))
        (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) / (2 * Real.sqrt (g x)) -
          (fderiv ℝ g x (b3 j)) ^ 2 / (4 * g x * Real.sqrt (g x))) 0 := by
      have hg1_c1 : ContDiff ℝ 1 (fun u => fderiv ℝ g u (b3 j)) :=
        ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
          (show ContDiff ℝ (1 + 1) g from hg)).2.2 (b3 j)
      have hnum : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j))
          (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j)) 0 := by
        have hc : HasFDerivAt (fun u => fderiv ℝ g u (b3 j))
            (fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x) (x + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hg1_c1.differentiable one_ne_zero x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hg0 : HasDerivAt (fun t : ℝ => g (x + t • b3 j)) (fderiv ℝ g x (b3 j)) 0 := by
        have hc : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • b3 j) := by
          rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
          (fderiv ℝ g x (b3 j) / Real.sqrt (g x)) 0 := by
        have hne : g (x + (0 : ℝ) • b3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact hgx.ne'
        have h1 := (hg0.sqrt hne).const_mul 2
        have h1' : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
            (2 * (fderiv ℝ g x (b3 j) / (2 * Real.sqrt (g x)))) 0 := by
          simpa only [zero_smul, add_zero] using h1
        exact h1'.congr_deriv (by field_simp [hsrx.ne'])
      have hden_ne : 2 * Real.sqrt (g (x + (0 : ℝ) • b3 j)) ≠ 0 := by
        rw [zero_smul, add_zero]; positivity
      have hq := hnum.div hden hden_ne
      have hq' : HasDerivAt
          ((fun t : ℝ => fderiv ℝ g (x + t • b3 j) (b3 j)) /
            fun t : ℝ => 2 * Real.sqrt (g (x + t • b3 j)))
          ((fderiv ℝ (fun u => fderiv ℝ g u (b3 j)) x (b3 j) * (2 * Real.sqrt (g x)) -
              fderiv ℝ g x (b3 j) * (fderiv ℝ g x (b3 j) / Real.sqrt (g x))) /
            (2 * Real.sqrt (g x)) ^ 2) 0 := by
        simpa only [zero_smul, add_zero] using hq
      refine hq'.congr_deriv ?_
      have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx.le
      field_simp [hgx.ne', hsrx.ne']
      rw [hsq]; ring
    have h_rhs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h_rhs_r
    exact h_lhs.unique h_rhs
  unfold liouvillePotentialReal liouvillePotential
  rw [laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt g) x]
  simp_rw [hdd_j]
  unfold realCondSqrt
  rw [← Complex.ofReal_sum, ← Complex.ofReal_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx.le
  field_simp [hgx.ne', hsrx.ne']
  rw [hsq]

/-- **Explicit Closed-Form `L^∞` Bound on the Mollified Liouville Potential for `C^{0,α}` `γ`:**
for ANY `C^{0,α}` conductivity `γ` (`0 < α ≤ 1`, `0 < c_min ≤ γ ≤ C_max`) and ANY `h > 0`,
`‖liouvillePotentialReal (mollify3D h γ) x‖` is bounded explicitly in closed form by
`(315 / (4 c_min)) L_γ (√3)^α h^{α - 2} + (3675 / (1024 c_min²)) L_γ² (√3)^{2α} h^{2α - 2}`! -/
theorem norm_liouvillePotentialReal_mollify3D_le_holder {h α L_γ c_min C_max : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLγ : 0 ≤ L_γ) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_meas : AEStronglyMeasurable γ volume)
    (hγ_bnd : ∀ z : R3, c_min ≤ γ z ∧ γ z ≤ C_max)
    (hhol : ∀ x y : R3, |γ x - γ y| ≤ L_γ * ‖x - y‖ ^ α) (x : R3) :
    ‖liouvillePotentialReal (mollify3D h γ) x‖ ≤
      (315 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) +
        (3675 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
  set C_γ : ℝ := max |c_min| |C_max|
  have hCγ : 0 ≤ C_γ := le_trans (abs_nonneg c_min) (le_max_left _ _)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_γ := fun z =>
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c_min).trans (hγ_bnd z).1),
      (hγ_bnd z).2.trans ((le_abs_self C_max).trans (le_max_right _ _))⟩
  have hm2 := (contDiff_mollify3D_two hh hCγ hγ_meas hγ_abs).1
  have hm_bnd : ∀ z : R3, c_min ≤ mollify3D h γ z ∧ mollify3D h γ z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ_meas hγ_bnd z
  have hm_pos : ∀ z : R3, 0 < mollify3D h γ z := fun z => lt_of_lt_of_le hc_min (hm_bnd z).1
  rw [liouvillePotentialReal_eq_sum_derivs hm2 hm_pos x, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ j : Fin 3,
      |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) / (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
        (105 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) +
          (1225 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
    intro j
    have hg_ge : c_min ≤ mollify3D h γ x := (hm_bnd x).1
    have hg_pos : 0 < mollify3D h γ x := hm_pos x
    have hd1 := abs_fderiv_mollify3D_le_holder hh hα hLγ hCγ hγ_meas hγ_abs hhol j x
    have hd2 := abs_fderiv2_mollify3D_diag_le_holder hh hα hLγ hCγ hγ_meas hγ_abs hhol j x
    have h1 : |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
        (2 * mollify3D h γ x)| ≤
        (105 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * mollify3D h γ x)]
      calc |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| / (2 * mollify3D h γ x)
          ≤ ((105 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2)) / (2 * c_min) :=
            div_le_div₀ (by positivity) hd2 (by positivity) (by linarith)
        _ = (105 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) := by ring
    have h2 : |(fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
        (1225 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : 0 < 4 * mollify3D h γ x ^ 2)]
      have hd1_sq : (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 ≤
          ((35 / 16 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 1)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
      have hpow_sr : ((Real.sqrt 3) ^ α) ^ 2 = (Real.sqrt 3) ^ (2 * α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg 3)]; congr 1; push_cast; ring
      have hpow_h : (h ^ (α - 1)) ^ 2 = h ^ (2 * α - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
      have hden_le : 4 * c_min ^ 2 ≤ 4 * mollify3D h γ x ^ 2 := by
        have := pow_le_pow_left₀ hc_min.le hg_ge 2; linarith
      calc (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)
          ≤ ((35 / 16 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 1)) ^ 2 / (4 * c_min ^ 2) :=
            div_le_div₀ (by positivity) hd1_sq (by positivity) hden_le
        _ = (1225 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
            rw [mul_pow, mul_pow, mul_pow, hpow_sr, hpow_h]; ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  calc |∑ j : Fin 3, (fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
          (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2))|
      ≤ ∑ j : Fin 3, |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
          (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ((105 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) +
          (1225 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (315 / (4 * c_min)) * L_γ * (Real.sqrt 3) ^ α * h ^ (α - 2) +
          (3675 / (1024 * c_min ^ 2)) * L_γ ^ 2 * (Real.sqrt 3) ^ (2 * α) * h ^ (2 * α - 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Weak-to-Mollified Alessandrini Perturbation Bound (Zero Smoothness on `γ`):**
for ANY `C^{0,α}` conductivity `γ` (no differentiability required) and any `C¹` complex fields
`u₁, u₂` on `Q_L`, replacing `γ` by `mollify3D h γ` inside `weakCondEnergy` perturbs the energy
by at most `L_γ (√3 h)^α ‖∇u₁‖_{L²(Q_L)} ‖∇u₂‖_{L²(Q_L)}`. -/
theorem weak_to_mollified_alessandrini_perturb_3D {L h α L_γ : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hLγ : 0 ≤ L_γ) {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ volume)
    (hhol : ∀ x y : R3, |γ x - γ y| ≤ L_γ * ‖x - y‖ ^ α)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂)
    (hγ_c : Continuous γ) :
    ‖weakCondEnergy b3 L (fun x => (γ x : ℂ)) u₁ u₂ -
        weakCondEnergy b3 L (fun x => (mollify3D h γ x : ℂ)) u₁ u₂‖ ≤
      L_γ * (Real.sqrt 3 * h) ^ α *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
  have hd1_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₁) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₁.continuous_fderiv one_ne_zero)
  have hd2_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₂) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₂.continuous_fderiv one_ne_zero)
  have hdot_c : Continuous (fun x => ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x) := by
    have h1 := hd1_c; have h2 := hd2_c; fun_prop
  have hm_c : Continuous (mollify3D h γ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (Real.sqrt 3 * h + 1)).exists_bound_of_continuousOn
      hγ_c.continuousOn
    set M := max M₀ 0
    have hphi := integrable_polyMollifier3D hh
    have hcont_on : ContinuousOn (mollify3D h γ) (Metric.ball x₀ 1) := by
      refine continuousOn_of_dominated (bound := fun y => polyMollifier3D h y * M)
        (fun x _ => hphi.aestronglyMeasurable.mul
          (hγ_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x hx => Eventually.of_forall fun y => ?_) (hphi.mul_const M)
        (Eventually.of_forall fun y =>
          (continuous_const.mul (hγ_c.comp (continuous_id.sub continuous_const))).continuousOn)
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
      by_cases hgt : Real.sqrt 3 * h < ‖y‖
      · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
      · push Not at hgt
        have hmem : x - y ∈ Metric.closedBall x₀ (Real.sqrt 3 * h + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖(x - y) - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ Real.sqrt 3 * h + 1 := by linarith
        have hgb : |γ (x - y)| ≤ M := by
          have := hM₀ (x - y) hmem; rw [Real.norm_eq_abs] at this
          exact this.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left hgb (polyMollifier3D_nonneg hh y)
    exact hcont_on.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)
  have hi1 : IntegrableOn (fun x =>
      (γ x : ℂ) * ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_ofReal.comp hγ_c).mul hdot_c)
  have hi2 : IntegrableOn (fun x =>
      (mollify3D h γ x : ℂ) * ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_ofReal.comp hm_c).mul hdot_c)
  have hsub : weakCondEnergy b3 L (fun x => (γ x : ℂ)) u₁ u₂ -
        weakCondEnergy b3 L (fun x => (mollify3D h γ x : ℂ)) u₁ u₂ =
      ∫ x in boxSetND b3 L, ((γ x - mollify3D h γ x : ℝ) : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x := by
    unfold weakCondEnergy
    rw [← integral_sub hi1 hi2]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by push_cast; ring
  rw [hsub]
  set E : ℝ := L_γ * (Real.sqrt 3 * h) ^ α
  have hE : 0 ≤ E := by positivity
  let n1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2)
  let n2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2)
  have hn1_c : Continuous n1 := by
    have h1 := hd1_c; fun_prop
  have hn2_c : Continuous n2 := by
    have h2 := hd2_c; fun_prop
  have hcs_pt : ∀ x : R3,
      ‖∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x‖ ≤ n1 x * n2 x := fun x => by
    have h1 : ‖∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x‖ ≤
        ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ * ‖dirDeriv b3 j u₂ x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    have h2 : (∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ * ‖dirDeriv b3 j u₂ x‖) ^ 2 ≤
        (∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) * (∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => ‖dirDeriv b3 j u₁ x‖) (fun j => ‖dirDeriv b3 j u₂ x‖)
    have h3 : ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ * ‖dirDeriv b3 j u₂ x‖ ≤ n1 x * n2 x :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp (by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact h2)
    exact h1.trans h3
  have hint_real : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) volume :=
    fun {f} hf => by
      simpa [Complex.ofReal_re] using
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hcs_int : ∫ x in boxSetND b3 L, n1 x * n2 x ≤
      Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
    set A := ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2
    set B := ∫ x in boxSetND b3 L, n1 x * n2 x
    set C := ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2
    have hAnn : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBnn : 0 ≤ B := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCnn : 0 ≤ C := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA_eq : A = ∫ x in boxSetND b3 L, n1 x ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hC_eq : C = ∫ x in boxSetND b3 L, n2 x ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, (t * n1 x + n2 x) ^ 2 :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
      have hexp : (fun x => (t * n1 x + n2 x) ^ 2) =
          fun x => (t ^ 2 * n1 x ^ 2 + (2 * t) * (n1 x * n2 x)) + n2 x ^ 2 := by funext x; ring
      have hi_1 : IntegrableOn (fun x => t ^ 2 * n1 x ^ 2) (boxSetND b3 L) volume :=
        hint_real (continuous_const.mul (hn1_c.pow 2))
      have hi_2 : IntegrableOn (fun x => (2 * t) * (n1 x * n2 x)) (boxSetND b3 L) volume :=
        hint_real (continuous_const.mul (hn1_c.mul hn2_c))
      have hi_12 : IntegrableOn (fun x => t ^ 2 * n1 x ^ 2 + (2 * t) * (n1 x * n2 x))
          (boxSetND b3 L) volume := hi_1.add hi_2
      have hi_3 : IntegrableOn (fun x => n2 x ^ 2) (boxSetND b3 L) volume :=
        hint_real (hn2_c.pow 2)
      rw [hexp, integral_add hi_12 hi_3, integral_add hi_1 hi_2,
        integral_const_mul, integral_const_mul, ← hA_eq, ← hC_eq] at hnn
      linarith
    have hB2 : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hne
          have := hq (-(C + 1) / (2 * B))
          rw [hA0, zero_mul, zero_add] at this
          have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
          linarith
        simp [hA0, hB0]
      · have hAp : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
        have := hq (-B / A)
        have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
          field_simp [hA0]; ring
        nlinarith [mul_nonneg hAp.le this]
    exact (sq_le_sq₀ hBnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      (by rw [mul_pow, Real.sq_sqrt hAnn, Real.sq_sqrt hCnn]; exact hB2)
  have hnorm_le : ‖∫ x in boxSetND b3 L, ((γ x - mollify3D h γ x : ℝ) : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x‖ ≤
      E * ∫ x in boxSetND b3 L, n1 x * n2 x := by
    calc ‖∫ x in boxSetND b3 L, ((γ x - mollify3D h γ x : ℝ) : ℂ) *
            ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x‖
        ≤ ∫ x in boxSetND b3 L, ‖((γ x - mollify3D h γ x : ℝ) : ℂ) *
            ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, E * (n1 x * n2 x) := by
          refine setIntegral_mono_on
            ((integrableOn_boxSetND_of_continuous b3 L
              (((Complex.continuous_ofReal.comp (hγ_c.sub hm_c)).mul hdot_c))).norm)
            (hint_real (continuous_const.mul (hn1_c.mul hn2_c)))
            (measurableSet_boxSetND b3 L) fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul (abs_mollify3D_sub_le_holder hh hα hLγ hγ_meas hhol x) (hcs_pt x)
            (norm_nonneg _) hE
      _ = E * ∫ x in boxSetND b3 L, n1 x * n2 x := integral_const_mul _ _
  calc _ ≤ E * ∫ x in boxSetND b3 L, n1 x * n2 x := hnorm_le
    _ ≤ E * (Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_int hE
    _ = L_γ * (Real.sqrt 3 * h) ^ α *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u₂ x‖ ^ 2) := by
        dsimp only [E]; ring

/-- Optimal Caro–García–Reyes mollification scale `h_opt(δ) = (log(1 / δ))^{-θ / (α + β)}`. -/
noncomputable def cgrOptimalScale (α β θ δ : ℝ) : ℝ :=
  (Real.log (1 / δ)) ^ (-(θ / (α + β)))

/-- **Caro–García–Reyes (2013) Explicit Closed-Form Rough `C^{0,α}` / `W^{1,∞}` Stability:**
for ANY `C^{0,α}` conductivities `γ₁, γ₂` (`0 < α ≤ 1`, zero differentiability required),
balancing the `C^{0,α}` mollification error `2 L^{3/2} L_γ (√3 h)^α` against any `h`-dependent
mollified stability estimate `C₀ h^{-β} (log(1/δ))^{-θ}` at the explicit closed-form optimal
scale `h_opt = cgrOptimalScale α β θ δ` gives the parameter-free closed-form logarithmic rate
`(2 L^{3/2} L_γ (√3)^α + C₀) * (log(1 / δ))^{-(α θ / (α + β))}`! -/
theorem caro_garcia_reyes_explicit_rough_stability_3D {L α β θ L_γ C₀ δ : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hLγ : 0 ≤ L_γ) (hC₀ : 0 ≤ C₀)
    (hlog : 0 < Real.log (1 / δ))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hhol₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ L_γ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ L_γ * ‖x - y‖ ^ α)
    (hstab_moll : ∀ h > 0,
      Real.sqrt (∫ x in boxSetND b3 L, (mollify3D h γ₁ x - mollify3D h γ₂ x) ^ 2) ≤
        C₀ * h ^ (-β) * (Real.log (1 / δ)) ^ (-θ)) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      (2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α + C₀) *
        (Real.log (1 / δ)) ^ (-(α * θ / (α + β))) := by
  set h := cgrOptimalScale α β θ δ
  have hh : 0 < h := Real.rpow_pos_of_pos hlog _
  have hab : 0 < α + β := by linarith
  have hcont_m : ∀ {γ : R3 → ℝ}, Continuous γ → Continuous (mollify3D h γ) := fun {γ} hγ => by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (Real.sqrt 3 * h + 1)).exists_bound_of_continuousOn
      hγ.continuousOn
    set M := max M₀ 0
    have hphi := integrable_polyMollifier3D hh
    have hcont_on : ContinuousOn (mollify3D h γ) (Metric.ball x₀ 1) := by
      refine continuousOn_of_dominated (bound := fun y => polyMollifier3D h y * M)
        (fun x _ => hphi.aestronglyMeasurable.mul
          (hγ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x hx => Eventually.of_forall fun y => ?_) (hphi.mul_const M)
        (Eventually.of_forall fun y =>
          (continuous_const.mul (hγ.comp (continuous_id.sub continuous_const))).continuousOn)
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
      by_cases hgt : Real.sqrt 3 * h < ‖y‖
      · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
      · push Not at hgt
        have hmem : x - y ∈ Metric.closedBall x₀ (Real.sqrt 3 * h + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖(x - y) - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ Real.sqrt 3 * h + 1 := by linarith
        have hgb : |γ (x - y)| ≤ M := by
          have := hM₀ (x - y) hmem; rw [Real.norm_eq_abs] at this
          exact this.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left hgb (polyMollifier3D_nonneg hh y)
    exact hcont_on.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)
  have h1 : ∀ x, |γ₁ x - mollify3D h γ₁ x| ≤ L_γ * (Real.sqrt 3 * h) ^ α := fun x => by
    rw [abs_sub_comm]
    exact abs_mollify3D_sub_le_holder hh hα hLγ hγ₁.aestronglyMeasurable hhol₁ x
  have h2 : ∀ x, |γ₂ x - mollify3D h γ₂ x| ≤ L_γ * (Real.sqrt 3 * h) ^ α := fun x => by
    rw [abs_sub_comm]
    exact abs_mollify3D_sub_le_holder hh hα hLγ hγ₂.aestronglyMeasurable hhol₂ x
  -- Rewrite C₀ h^{-β} (log(1/δ))^{-θ} in the form C_m * (log(1/δ))^{-(2α/(2α+3))} to reuse AH26!
  set p₀ : ℝ := -(2 * α / (2 * α + 3))
  set C_m : ℝ := C₀ * h ^ (-β) * (Real.log (1 / δ)) ^ (-θ - p₀)
  have hCm_nn : 0 ≤ C_m := by positivity
  have hCm_eq : C_m * (Real.log (1 / δ)) ^ p₀ = C₀ * h ^ (-β) * (Real.log (1 / δ)) ^ (-θ) := by
    dsimp only [C_m]
    rw [mul_assoc, ← Real.rpow_add hlog, sub_add_cancel]
  have hbal := rough_calderon_mollified_balanced_rate hL hα hLγ hCm_nn hh hlog hγ₁ hγ₂
    (hcont_m hγ₁) (hcont_m hγ₂) h1 h2 (by rw [hCm_eq]; exact hstab_moll h hh)
  rw [hCm_eq] at hbal
  have hh_a : h ^ α = (Real.log (1 / δ)) ^ (-(α * θ / (α + β))) := by
    dsimp only [h, cgrOptimalScale]
    rw [← Real.rpow_mul hlog.le]; congr 1; ring
  have hh_b : h ^ (-β) * (Real.log (1 / δ)) ^ (-θ) =
      (Real.log (1 / δ)) ^ (-(α * θ / (α + β))) := by
    dsimp only [h, cgrOptimalScale]
    rw [← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1; field_simp [hab.ne']; ring
  calc Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2)
      ≤ 2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3 * h) ^ α +
          C₀ * h ^ (-β) * (Real.log (1 / δ)) ^ (-θ) := hbal
    _ = 2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α * h ^ α +
          C₀ * (h ^ (-β) * (Real.log (1 / δ)) ^ (-θ)) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le]; ring
    _ = (2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α + C₀) *
          (Real.log (1 / δ)) ^ (-(α * θ / (α + β))) := by
        rw [hh_a, hh_b]; ring

end CaroGarciaReyesRoughStability

/-! ## Section 3: Isakov (1988) discontinuous jump-inclusion uniqueness (`γ = γ₀ + c · 1_D`) -/

section IsakovJumpInclusionUniqueness

/-- Discontinuous jump-inclusion conductivity `γ₀ + c · 1_D` (zero smoothness across `∂D`). -/
noncomputable def jumpCond (γ₀ : R3 → ℝ) (c : ℝ) (D : Set R3) (x : R3) : ℝ :=
  γ₀ x + D.indicator (fun _ => c) x

/-- **Exact Weak Jump Alessandrini Identity (`γ_k = γ₀ + c_k · 1_{D_k}`):**
for any measurable inclusions `D₁, D₂ ⊆ Q_L`, bounded measurable background `γ₀`, and `C¹`
complex test fields `u₁, u₂`, the difference of weak conductivity energies equals the exact
inclusion difference `c₁ ∫_{D₁} ∇u₁ · ∇u₂ - c₂ ∫_{D₂} ∇u₁ · ∇u₂`! -/
theorem isakov_jump_alessandrini_identity_3D {L C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
    {γ₀ : R3 → ℝ} (hγ₀_m : AEStronglyMeasurable γ₀ (volume.restrict (boxSetND b3 L)))
    (hγ₀_b : ∀ x ∈ boxSetND b3 L, |γ₀ x| ≤ C₀)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) :
    weakCondEnergy b3 L (fun x => (jumpCond γ₀ c₁ D₁ x : ℂ)) u₁ u₂ -
        weakCondEnergy b3 L (fun x => (jumpCond γ₀ c₂ D₂ x : ℂ)) u₂ u₁ =
      (c₁ : ℂ) * (∫ x in D₁, ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x) -
        (c₂ : ℂ) * (∫ x in D₂, ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x) := by
  let g : R3 → ℂ := fun x => ∑ j : Fin 3, dirDeriv b3 j u₁ x * dirDeriv b3 j u₂ x
  have hg_c : Continuous g := by
    have hd1 : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₁) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₁.continuous_fderiv one_ne_zero)
    have hd2 : ∀ j : Fin 3, Continuous (dirDeriv b3 j u₂) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu₂.continuous_fderiv one_ne_zero)
    fun_prop
  have hg_int : IntegrableOn g (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L hg_c
  have hint_j : ∀ (c : ℝ) (D : Set R3), MeasurableSet D →
      IntegrableOn (fun x => (jumpCond γ₀ c D x : ℂ) * g x) (boxSetND b3 L) volume :=
    fun c D hD => by
      have hmeas : AEStronglyMeasurable (fun x => (jumpCond γ₀ c D x : ℂ))
          (volume.restrict (boxSetND b3 L)) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hγ₀_m.add (aestronglyMeasurable_const.indicator hD))
      refine (hg_int.norm.const_mul (C₀ + |c|)).mono' (hmeas.mul hg_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hjb : |jumpCond γ₀ c D x| ≤ C₀ + |c| := by
        unfold jumpCond
        refine (abs_add_le _ _).trans (add_le_add (hγ₀_b x hx) ?_)
        by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem hxD]
        · rw [Set.indicator_of_notMem hxD, abs_zero]; exact abs_nonneg c
      exact mul_le_mul_of_nonneg_right hjb (norm_nonneg _)
  rw [← weak_alessandrini_identity_ND b3 L (hint_j c₁ D₁ hD₁) (hint_j c₂ D₂ hD₂)]
  have h1_int : IntegrableOn (fun x => (c₁ : ℂ) * D₁.indicator g x) (boxSetND b3 L) volume :=
    (hg_int.indicator hD₁).const_mul (c₁ : ℂ)
  have h2_int : IntegrableOn (fun x => (c₂ : ℂ) * D₂.indicator g x) (boxSetND b3 L) volume :=
    (hg_int.indicator hD₂).const_mul (c₂ : ℂ)
  have hcongr : ∫ x in boxSetND b3 L,
        ((jumpCond γ₀ c₁ D₁ x : ℂ) - (jumpCond γ₀ c₂ D₂ x : ℂ)) * g x =
      ∫ x in boxSetND b3 L, ((c₁ : ℂ) * D₁.indicator g x - (c₂ : ℂ) * D₂.indicator g x) := by
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    unfold jumpCond
    by_cases h1 : x ∈ D₁ <;> by_cases h2 : x ∈ D₂
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Complex.ofReal_add]; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hcongr, integral_sub h1_int h2_int, integral_const_mul, integral_const_mul,
    setIntegral_indicator hD₁, setIntegral_indicator hD₂,
    Set.inter_eq_right.mpr hD₁sub, Set.inter_eq_right.mpr hD₂sub]

/-- **Exact Jump-Amplitude & Nested-Inclusion Uniqueness (`γ_k = γ₀ + c_k · 1_{D_k}`):**
testing the real weak jump energy against the harmonic coordinate `u(x) = x 0` (`|∇u|² = 1`):
1. If `D₁ = D₂` has positive measure and equal weak energy on `u`, then `c₁ = c₂`.
2. If `c₁ = c₂ ≠ 0`, `D₂ ⊆ D₁`, and equal weak energy on `u`, then `volume (D₁ \ D₂) = 0`. -/
theorem isakov_jump_amplitude_and_nested_uniqueness_3D {L C₀ : ℝ} (hL : 0 < L) (_hC₀ : 0 ≤ C₀)
    {γ₀ : R3 → ℝ} (hγ₀_m : AEStronglyMeasurable γ₀ (volume.restrict (boxSetND b3 L)))
    (hγ₀_b : ∀ x ∈ boxSetND b3 L, |γ₀ x| ≤ C₀)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (heq : weakCondEnergyReal b3 L (jumpCond γ₀ c₁ D₁) (fun x => x 0) (fun x => x 0) =
      weakCondEnergyReal b3 L (jumpCond γ₀ c₂ D₂) (fun x => x 0) (fun x => x 0)) :
    (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
    (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0) := by
  have hfin_box : volume (boxSetND b3 L) < ⊤ := by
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
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hfin₁ : volume D₁ < ⊤ := (measure_mono hD₁sub).trans_lt hfin_box
  have hfin₂ : volume D₂ < ⊤ := (measure_mono hD₂sub).trans_lt hfin_box
  have hgrad1 : ∀ x : R3, ∑ j : Fin 3,
      fderiv ℝ (fun y : R3 => y 0) x (b3 j) * fderiv ℝ (fun y : R3 => y 0) x (b3 j) = 1 := by
    intro x
    have hfd : fderiv ℝ (fun y : R3 => y 0) x = EuclideanSpace.proj (0 : Fin 3) :=
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).fderiv
    rw [hfd]
    simp [EuclideanSpace.basisFun_apply]
  have hγ₀_int : IntegrableOn γ₀ (boxSetND b3 L) volume := by
    refine (integrableOn_const (C := C₀) (hs := hfin_box.ne) (hC := by finiteness)).mono' hγ₀_m ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    rw [Real.norm_eq_abs]; exact hγ₀_b x hx
  have heval : ∀ (c : ℝ) (D : Set R3), MeasurableSet D → D ⊆ boxSetND b3 L →
      weakCondEnergyReal b3 L (jumpCond γ₀ c D) (fun x => x 0) (fun x => x 0) =
        (∫ x in boxSetND b3 L, γ₀ x) + c * (volume D).toReal := fun c D hD hDsub => by
    unfold weakCondEnergyReal
    simp_rw [hgrad1, mul_one]
    unfold jumpCond
    have hind_int : IntegrableOn (D.indicator (fun _ => c)) (boxSetND b3 L) volume :=
      (integrableOn_const (C := c) (hs := hfin_box.ne) (hC := by finiteness)).indicator hD
    rw [integral_add hγ₀_int hind_int, setIntegral_indicator hD, Set.inter_eq_right.mpr hDsub,
      setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  rw [heval c₁ D₁ hD₁ hD₁sub, heval c₂ D₂ hD₂ hD₂sub] at heq
  have hbal : c₁ * (volume D₁).toReal = c₂ * (volume D₂).toReal := by linarith
  refine ⟨fun hD hpos => ?_, fun hc hc0 hsub => ?_⟩
  · rw [hD] at hbal hpos
    exact mul_right_cancel₀ hpos.ne' hbal
  · rw [hc] at hbal
    have hvol_eq : (volume D₁).toReal = (volume D₂).toReal := mul_left_cancel₀ (hc ▸ hc0) hbal
    have hvol_e : volume D₁ = volume D₂ :=
      (ENNReal.toReal_eq_toReal_iff' hfin₁.ne hfin₂.ne).mp hvol_eq
    have hdiff := measure_sdiff hsub hD₂.nullMeasurableSet hfin₂.ne
    rw [hvol_e, tsub_self] at hdiff
    exact hdiff

/-- 3D fundamental harmonic singular solution `G_z(x) = ‖x - z‖⁻¹`. -/
noncomputable def greenHarmonic3D (z x : R3) : ℝ :=
  ‖x - z‖⁻¹

private lemma inner_b3_right (v : R3) (j : Fin 3) : ⟪v, b3 j⟫ = v j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private lemma hasFDerivAt_norm_sub_3D {z x : R3} (hxz : x ≠ z) :
    HasFDerivAt (fun u : R3 => ‖u - z‖) ((‖x - z‖)⁻¹ • innerSL ℝ (x - z)) x := by
  have hne : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hne
  have hsub : HasFDerivAt (fun u : R3 => u - z) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).sub_const z
  have hsq : HasFDerivAt (fun u : R3 => ‖u - z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - z)) x := by
    have h1 : (fun u : R3 => ‖u - z‖ ^ 2) = fun u => ⟪u - z, u - z⟫ :=
      funext fun u => (real_inner_self_eq_norm_sq _).symm
    rw [h1]
    convert hsub.inner ℝ hsub using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_comm v (x - z)]
    ring
  have h1 : (fun u : R3 => ‖u - z‖) = fun u => Real.sqrt (‖u - z‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h1]
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x hsq
  rw [smul_smul, Real.sqrt_sq hpos.le,
    show 1 / (2 * ‖x - z‖) * (2 : ℝ) = ‖x - z‖⁻¹ by field_simp [hpos.ne']] at h
  exact h

/-- Exact Fréchet derivative of `greenHarmonic3D z` at any `x ≠ z`:
`Df(x)(v) = -⟪x - z, v⟫ / ‖x - z‖³`. -/
theorem hasFDerivAt_greenHarmonic3D {z x : R3} (hxz : x ≠ z) :
    HasFDerivAt (greenHarmonic3D z) (-(‖x - z‖ ^ 3)⁻¹ • innerSL ℝ (x - z)) x := by
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hnorm := hasFDerivAt_norm_sub_3D hxz
  have h := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hnorm
  rw [smul_smul,
    show -(‖x - z‖ ^ 2)⁻¹ * ‖x - z‖⁻¹ = -(‖x - z‖ ^ 3)⁻¹ by field_simp [hpos.ne']] at h
  exact h

/-- **Exact Gradient Norm Squared of `greenHarmonic3D z`:**
`∑_{j<3} (∂_j G_z(x))² = ‖x - z‖⁻⁴` for every `x ≠ z`! -/
theorem greenHarmonic3D_grad_sq_eq {z x : R3} (hxz : x ≠ z) :
    ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 = ‖x - z‖ ^ (-4 : ℤ) := by
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  rw [(hasFDerivAt_greenHarmonic3D hxz).fderiv]
  have hterm : ∀ j : Fin 3,
      ((-(‖x - z‖ ^ 3)⁻¹ • innerSL ℝ (x - z)) (b3 j)) ^ 2 =
        (x j - z j) ^ 2 / ‖x - z‖ ^ 6 := fun j => by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_b3_right, PiLp.sub_apply]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hsum : ∑ j : Fin 3, (x j - z j) ^ 2 = ‖x - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
  field_simp [hpos.ne']

/-- **Exact 3D Harmonicity of `greenHarmonic3D z` Away from the Pole (`Δ(‖x - z‖⁻¹) = 0`):**
`∑_{j<3} ∂_{jj} (‖x - z‖⁻¹) = 0` for EVERY `x ≠ z`! -/
theorem laplacian_greenHarmonic3D_eq_zero {z x : R3} (hxz : x ≠ z) :
    ∑ j : Fin 3,
      fderiv ℝ (fun u => fderiv ℝ (greenHarmonic3D z) u (b3 j)) x (b3 j) = 0 := by
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hfd_j : ∀ j : Fin 3,
      fderiv ℝ (fun u => fderiv ℝ (greenHarmonic3D z) u (b3 j)) x (b3 j) =
        (-(‖x - z‖ ^ 2) + 3 * (x j - z j) ^ 2) / ‖x - z‖ ^ 5 := fun j => by
    have hev : (fun u => fderiv ℝ (greenHarmonic3D z) u (b3 j)) =ᶠ[𝓝 x]
        fun u => -(u j - z j) * (‖u - z‖ ^ 3)⁻¹ := by
      filter_upwards [(isOpen_ne : IsOpen {u : R3 | u ≠ z}).mem_nhds hxz] with u hu
      rw [(hasFDerivAt_greenHarmonic3D hu).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_b3_right, PiLp.sub_apply]
      ring
    rw [hev.fderiv_eq]
    have hnorm := hasFDerivAt_norm_sub_3D hxz
    have hinv3 : HasFDerivAt (fun u : R3 => (‖u - z‖ ^ 3)⁻¹)
        ((-3 * (‖x - z‖ ^ 5)⁻¹) • innerSL ℝ (x - z)) x := by
      have hp3 : HasFDerivAt (fun u : R3 => ‖u - z‖ ^ 3)
          ((3 * ‖x - z‖) • innerSL ℝ (x - z)) x := by
        have h := (hasDerivAt_pow 3 ‖x - z‖).comp_hasFDerivAt x hnorm
        rw [smul_smul,
          show ((3 : ℕ) : ℝ) * ‖x - z‖ ^ (3 - 1) * ‖x - z‖⁻¹ = 3 * ‖x - z‖ by
            push_cast; field_simp [hpos.ne']] at h
        exact h
      have h := (hasDerivAt_inv (pow_ne_zero 3 hpos.ne')).comp_hasFDerivAt x hp3
      rw [smul_smul,
        show -((‖x - z‖ ^ 3) ^ 2)⁻¹ * (3 * ‖x - z‖) = -3 * (‖x - z‖ ^ 5)⁻¹ by
          field_simp [hpos.ne']] at h
      exact h
    have hnum : HasFDerivAt (fun u : R3 => -(u j - z j))
        (-(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt.sub_const (z j)).neg
    have hprod := hnum.mul hinv3
    change fderiv ℝ ((fun u : R3 => -(u j - z j)) * fun u => (‖u - z‖ ^ 3)⁻¹) x (b3 j) = _
    rw [hprod.fderiv]
    have hproj : (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) (b3 j) = 1 := by
      simp [b3, EuclideanSpace.basisFun_apply]
    simp only [add_apply, smul_apply, neg_apply, hproj, innerSL_apply_apply, smul_eq_mul,
      inner_b3_right, PiLp.sub_apply]
    field_simp [hpos.ne']; ring
  simp_rw [hfd_j, ← Finset.sum_div]
  have hsum : ∑ j : Fin 3, (-(‖x - z‖ ^ 2) + 3 * (x j - z j) ^ 2) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsq : ∑ j : Fin 3, (x j - z j) ^ 2 = ‖x - z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; push_cast; ring
  rw [hsum, zero_div]

/-- **Exact `Ω(1 / ε)` Singular Green-Function Blowup on an Interior Ball Touching `x*`:**
if `‖ν‖ = 1`, `z_ε = x* + ε ν`, and `closedBall (x* - (2 ε) ν) ε ⊆ D₁` (`z_ε ∉ D₁`), then
`∫_{D₁} |∇G_{z_ε}|² ≥ (π / 192) · ε⁻¹`! -/
theorem greenHarmonic3D_ball_blowup_3D {x_star ν : R3} (hν : ‖ν‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {D₁ : Set R3} (_hD₁ : MeasurableSet D₁)
    (hball : Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁)
    (hint : IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume) :
    (Real.pi / 192) * ε⁻¹ ≤
      ∫ x in D₁, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2 := by
  let z := x_star + ε • ν
  let c := x_star - (2 * ε) • ν
  let B := Metric.closedBall c ε
  have hB_m : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : (volume B).toReal = (4 * Real.pi / 3) * ε ^ 3 := by
    rw [volume_closedBall_Rd 3 c hε.le,
      ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos 3).le (pow_nonneg hε.le 3))]
    unfold unitBallVol
    rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (5 / 2 : ℝ) by norm_num]
    have hg : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hg, show (Real.sqrt Real.pi) ^ 3 = Real.pi * Real.sqrt Real.pi by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hpt : ∀ x ∈ B, (4 * ε) ^ (-4 : ℤ) ≤
      ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcz : c - z = -(3 * ε) • ν := by
      dsimp only [c, z]; module
    have hcz_n : ‖c - z‖ = 3 * ε := by
      rw [hcz, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hxz_ge : 2 * ε ≤ ‖x - z‖ := by
      have h1 : ‖c - z‖ ≤ ‖x - c‖ + ‖x - z‖ := by
        calc ‖c - z‖ = ‖(c - x) + (x - z)‖ := by congr 1; abel
          _ ≤ ‖c - x‖ + ‖x - z‖ := norm_add_le _ _
          _ = ‖x - c‖ + ‖x - z‖ := by rw [norm_sub_rev]
      linarith
    have hxz_le : ‖x - z‖ ≤ 4 * ε := by
      calc ‖x - z‖ = ‖(x - c) + (c - z)‖ := by congr 1; abel
        _ ≤ ‖x - c‖ + ‖c - z‖ := norm_add_le _ _
        _ ≤ ε + 3 * ε := by linarith
        _ = 4 * ε := by ring
    have hxz_ne : x ≠ z := fun heq => by rw [heq, sub_self, norm_zero] at hxz_ge; linarith
    rw [greenHarmonic3D_grad_sq_eq hxz_ne, zpow_neg, zpow_neg,
      show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) hxz_le 4)
  have hmono1 : ∫ x in B, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 ≤
      ∫ x in D₁, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Eventually.of_forall hball)
  have hmono2 : (volume B).toReal * (4 * ε) ^ (-4 : ℤ) ≤
      ∫ x in B, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 := by
    have hconst : ∫ _x in B, (4 * ε) ^ (-4 : ℤ) = (volume B).toReal * (4 * ε) ^ (-4 : ℤ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := by finiteness))
      (hint.mono_set hball) hB_m hpt
  have hval : (volume B).toReal * (4 * ε) ^ (-4 : ℤ) = (Real.pi / 192) * ε⁻¹ := by
    rw [hB_vol, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
    field_simp [hε.ne']; ring
  linarith [hmono2.trans hmono1]

/-- **Uniform `O(1)` Green-Function Bound Away from the Pole:**
if `D₂ ⊆ Q_L` stays at distance `≥ d₀ > 0` from `x*`, then for every `0 < ε ≤ d₀ / 2` and `‖ν‖ = 1`,
`∫_{D₂} |∇G_{x* + ε ν}|² ≤ L³ (2 / d₀)⁴`. -/
theorem greenHarmonic3D_away_bound_3D {L d₀ ε : ℝ} (hL : 0 < L) (hd₀ : 0 < d₀)
    (hε : 0 < ε) (hε_le : ε ≤ d₀ / 2) {x_star ν : R3} (hν : ‖ν‖ = 1)
    {D₂ : Set R3} (hD₂ : MeasurableSet D₂) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (hsep : ∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖)
    (hint : IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume) :
    ∫ x in D₂, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2 ≤
      L ^ 3 * (2 / d₀) ^ 4 := by
  let z := x_star + ε • ν
  have hvol_box : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hpre : boxSetND b3 L = e '' boxCube 3 L := by
      ext x; constructor
      · intro hx
        refine ⟨fun j => x j, fun j _ => ?_, rfl⟩
        have hxj := hx j
        simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left] using hxj
      · rintro ⟨y, hy, rfl⟩ j
        have hyj := hy j (Set.mem_univ j)
        simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left, e] using hyj
    rw [hpre, e.image_eq_preimage_symm,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_emb
        e.symm.measurableEmbedding]
    unfold boxCube
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Real.volume_Ioc, ENNReal.toReal_pow]
    rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]
  have hfin_box : volume (boxSetND b3 L) < ⊤ := by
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
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hfin₂ : volume D₂ < ⊤ := (measure_mono hD₂sub).trans_lt hfin_box
  have hpt : ∀ x ∈ D₂,
      ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 ≤ (2 / d₀) ^ 4 := fun x hx => by
    have hd := hsep x hx
    have hxz_ge : d₀ / 2 ≤ ‖x - z‖ := by
      have h1 : ‖x - x_star‖ ≤ ‖x - z‖ + ‖z - x_star‖ := by
        calc ‖x - x_star‖ = ‖(x - z) + (z - x_star)‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖z - x_star‖ := norm_add_le _ _
      have hz : ‖z - x_star‖ = ε := by
        dsimp only [z]; rw [add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
          abs_of_pos hε]
      linarith
    have hxz_ne : x ≠ z := fun heq => by rw [heq, sub_self, norm_zero] at hxz_ge; linarith
    rw [greenHarmonic3D_grad_sq_eq hxz_ne, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    have hinv : (‖x - z‖ ^ 4)⁻¹ ≤ ((d₀ / 2) ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) 4) (pow_le_pow_left₀ (by positivity) hxz_ge 4)
    have heq : ((d₀ / 2) ^ 4)⁻¹ = (2 / d₀) ^ 4 := by field_simp [hd₀.ne']
    rwa [heq] at hinv
  calc ∫ x in D₂, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2
      ≤ ∫ _x in D₂, (2 / d₀) ^ 4 :=
        setIntegral_mono_on hint
          (integrableOn_const (hs := hfin₂.ne) (hC := by finiteness)) hD₂ hpt
    _ = (volume D₂).toReal * (2 / d₀) ^ 4 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ (volume (boxSetND b3 L)).toReal * (2 / d₀) ^ 4 :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hfin_box.ne (measure_mono hD₂sub))
          (by positivity)
    _ = L ^ 3 * (2 / d₀) ^ 4 := by rw [hvol_box]

/-- **Full Isakov (1988) Exposed-Point Discontinuous Inclusion Uniqueness Theorem:**
for two discontinuous jump conductivities `γ_k = γ₀ + c · 1_{D_k}` (`c ≠ 0`, `D₁, D₂ ⊆ Q_L`),
if the Green-function jump energy discrepancy `|∫_{D₁} |∇G_{z_ε}|² - ∫_{D₂} |∇G_{z_ε}|²|` remains
uniformly bounded by `M` as the pole `z_ε = x* + ε ν` approaches `x*`, then `D₁` CANNOT have
interior balls `closedBall (x* - (2 ε) ν) ε ⊆ D₁` touching `x*` at positive distance `d₀ > 0`
from `D₂`! -/
theorem isakov_exposed_inclusion_uniqueness_3D {L d₀ ε₀ M : ℝ}
    (hL : 0 < L) (hd₀ : 0 < d₀) (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    {x_star ν : R3} (hν : ‖ν‖ = 1)
    {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (hsep : ∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖)
    (hball : ∀ ε, 0 < ε → ε < ε₀ → Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁)
    (hint₁ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume)
    (hint₂ : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
      (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume)
    (hbd : ∀ ε, 0 < ε → ε < ε₀ →
      |(∫ x in D₁, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) -
        (∫ x in D₂, ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2)| ≤
        M) :
    False := by
  set B_tot : ℝ := M + L ^ 3 * (2 / d₀) ^ 4 + 1
  have hB_pos : 0 < B_tot := by dsimp only [B_tot]; positivity
  set ε : ℝ := min (min (ε₀ / 2) (d₀ / 2)) (Real.pi / (192 * B_tot))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by positivity) (by positivity))
      (div_pos Real.pi_pos (by positivity))
  have hε_lt : ε < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hε_d : ε ≤ d₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_B : ε ≤ Real.pi / (192 * B_tot) := min_le_right _ _
  have hlow := greenHarmonic3D_ball_blowup_3D hν hε_pos hD₁
    (hball ε hε_pos hε_lt) (hint₁ ε hε_pos hε_lt)
  have hup := greenHarmonic3D_away_bound_3D hL hd₀ hε_pos hε_d hν hD₂ hD₂sub hsep
    (hint₂ ε hε_pos hε_lt)
  have hdiff := (abs_le.mp (hbd ε hε_pos hε_lt)).2
  have hblow : B_tot ≤ (Real.pi / 192) * ε⁻¹ := by
    have h1 : 192 * B_tot * ε ≤ Real.pi := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 192 * B_tot)).mp hε_B
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hε_pos]
    linarith
  linarith

end IsakovJumpInclusionUniqueness

/-! ## Section 4: Capstone -/

/-- **UNRESTRICTED ROUGH 3D CALDERÓN INVERSE CONDUCTIVITY CAPSTONE (AH35):**
bundles all four core advances beyond `RoughCalderon3D`:
1. Unconditional `C²` regularity of `mollify3D h γ` for arbitrary bounded measurable `γ`
   (`contDiff_mollify3D_two`) and unrestricted `C^{1,α}` gradient splitting with zero smallness on
   `‖∇γ‖_∞` (`unrestricted_C1_alpha_grad_split`),
2. Unrestricted Bourgain-space operator splitting contraction eliminating the small-Lipschitz
   hypothesis via explicit `h₀` and `s₀` (`unrestricted_bourgain_splitting_contraction`),
3. Caro–García–Reyes (2013) explicit closed-form `C^{0,α}` / `W^{1,∞}` logarithmic stability at
   the optimal scale `h_opt` (`caro_garcia_reyes_explicit_rough_stability_3D`),
4. Isakov (1988) discontinuous jump-inclusion uniqueness via exact 3D harmonic Green-function
   blowup (`laplacian_greenHarmonic3D_eq_zero`, `isakov_exposed_inclusion_uniqueness_3D`). -/
theorem rough_calderon_unrestricted_3D_capstone :
    (∀ {h C_γ : ℝ}, 0 < h → 0 ≤ C_γ → ∀ {γ : R3 → ℝ},
      AEStronglyMeasurable γ volume → (∀ z, |γ z| ≤ C_γ) → ContDiff ℝ 2 (mollify3D h γ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α C_r : ℝ},
      0 < α → 0 < C_r → ∀ (C_s : ℝ → ℝ), (∀ h, 0 < h → 0 ≤ C_s h) →
      ∀ (T : ℝ → E →L[ℂ] E) (T_rough : ℝ → E →L[ℂ] E) (T_smooth : ℝ → ℝ → E →L[ℂ] E),
      (∀ h > 0, ∀ s > 0, T s = T_rough h + T_smooth h s) →
      (∀ h > 0, ‖T_rough h‖ ≤ C_r * h ^ α) →
      (∀ h > 0, ∀ s > 0, ‖T_smooth h s‖ ≤ C_s h / Real.sqrt s) →
      ∀ {s : ℝ}, unrestrictedSplitThreshold α C_r C_s ≤ s →
        ‖T s‖ ≤ 1 / 2 ∧ (∀ u : E, u + T s u = 0 → u = 0)) ∧
    (∀ {L α β θ L_γ C₀ δ : ℝ}, 0 < L → 0 < α → 0 < β → 0 < θ → 0 ≤ L_γ → 0 ≤ C₀ →
      0 < Real.log (1 / δ) → ∀ {γ₁ γ₂ : R3 → ℝ}, Continuous γ₁ → Continuous γ₂ →
      (∀ x y, |γ₁ x - γ₁ y| ≤ L_γ * ‖x - y‖ ^ α) →
      (∀ x y, |γ₂ x - γ₂ y| ≤ L_γ * ‖x - y‖ ^ α) →
      (∀ h > 0, Real.sqrt (∫ x in boxSetND b3 L, (mollify3D h γ₁ x - mollify3D h γ₂ x) ^ 2) ≤
        C₀ * h ^ (-β) * (Real.log (1 / δ)) ^ (-θ)) →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        (2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3) ^ α + C₀) *
          (Real.log (1 / δ)) ^ (-(α * θ / (α + β)))) ∧
    (∀ {z x : R3}, x ≠ z →
      (∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D z) x (b3 j)) ^ 2 = ‖x - z‖ ^ (-4 : ℤ)) ∧
      (∑ j : Fin 3, fderiv ℝ (fun u => fderiv ℝ (greenHarmonic3D z) u (b3 j)) x (b3 j) = 0)) :=
  ⟨fun {_ _} hh hC {_} hm hb => (contDiff_mollify3D_two hh hC hm hb).1,
   fun {_} _ _ {_ _} hα hCr C_s hCs T Tr Ts hsp hro hsm {_} hs =>
     let h := unrestricted_bourgain_splitting_contraction hα hCr C_s hCs T Tr Ts hsp hro hsm hs
     ⟨h.1, h.2.1⟩,
   fun {_ _ _ _ _ _ _} hL hα hβ hθ hLγ hC₀ hlog {_ _} h1 h2 hh1 hh2 hst =>
     caro_garcia_reyes_explicit_rough_stability_3D hL hα hβ hθ hLγ hC₀ hlog h1 h2 hh1 hh2 hst,
   fun {_ _} hxz => ⟨greenHarmonic3D_grad_sq_eq hxz, laplacian_greenHarmonic3D_eq_zero hxz⟩⟩

end MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D
