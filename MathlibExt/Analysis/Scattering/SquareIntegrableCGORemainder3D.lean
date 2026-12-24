/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
public import MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-!
# Bounded periodic CGO remainders for square-integrable potentials (3D torus)

Rung 2 of extending plane-wave uniqueness (#747) from bounded to square-integrable contrasts.
The CGO remainder of `CGOProductsCompleteness3D` solves `r = G(g + Q r)` on `𝕋³` by a Neumann
series in `L²`, which needs `Q ∈ L^∞`. Here `Q ∈ L²(𝕋³)` only, and `G` is any Fourier multiplier
`(G f)^_n = m_n f̂_n` with `Σ ‖m_n‖² ≤ C₀²` and `sup ‖m_n‖ ≤ δ` (for the Faddeev resolvent,
`m_n = λ_n⁻¹`: `C₀` from `FaddeevLatticeSum3D`, `δ = L/(2πc)`).

## Route (`ℓ¹` Fourier coefficients and a two-step contraction)

Work with Fourier coefficients in `ℓ¹(ℤ³)`: such a function is bounded by `‖r̂‖_{ℓ¹}` and
`‖r̂‖_{ℓ²} ≤ ‖r̂‖_{ℓ¹}`. The map `T r̂ = m · (Q r)^` is bounded on `ℓ¹` by Cauchy–Schwarz,
`‖T r̂‖_{ℓ¹} ≤ C₀ ‖Q‖_{L²} ‖r̂‖_{ℓ¹}`, but not small. Split `Q = Q_b + Q_s` with `‖Q_b‖_∞ ≤ B` and
`‖Q_s‖_{L²}` small. Then `‖T r̂‖_{ℓ²} ≤ δ ‖Q‖_{L²} ‖r̂‖_{ℓ¹}` and
`‖T_b ŝ‖_{ℓ¹} ≤ C₀ B ‖ŝ‖_{ℓ²}`, so
`‖T² r̂‖_{ℓ¹} ≤ C₀ ‖Q‖ (C₀ ‖Q_s‖ + B δ) ‖r̂‖_{ℓ¹} ≤ ½ ‖r̂‖_{ℓ¹}` once `‖Q_s‖` and then `δ` are
small. Hence `1 - T` is invertible on `ℓ¹` with `‖(1 - T)⁻¹‖ ≤ 2 (1 + C₀ ‖Q‖)`.

## Main results

* `l1Z3`, `l1ToL2`, `diagL2ToL1`, `synthL1`, `potMulL1`: the spaces and maps.
* `ae_norm_synthL1_le`: a function with `ℓ¹` coefficients is bounded by their sum.
* `iterL1`, `norm_iterL1_le`, `norm_l1ToL2_iterL1_le`: the two bounds on `T`.
* **`exists_isUnit_one_sub_iterL1`**: for every `Q ∈ L²(𝕋³)` and `C₀` there is `δ₀ > 0` such that
  `‖T²‖ ≤ ½` and `1 - T` is a unit for every multiplier with `Σ ‖m‖² ≤ C₀²`, `sup ‖m‖ ≤ δ ≤ δ₀`.
* **`exists_bounded_remainder`**: the remainder `r̂ ∈ ℓ¹` with `r̂ = m · (g + Q r)^`,
  `‖r̂‖_{ℓ¹} ≤ 2 (1 + C₀ ‖Q‖) C₀ ‖g‖` (uniform in `δ ≤ δ₀`) and
  `‖r̂‖_{ℓ²} ≤ δ (‖g‖ + ‖Q‖ ‖r̂‖_{ℓ¹})` (`→ 0` as `δ → 0`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D

open MeasureTheory Filter Topology UnitAddTorus
open scoped ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-- `ℓ¹(ℤ³, ℂ)`. -/
abbrev l1Z3 := lp (fun _ : Fin 3 → ℤ => ℂ) 1

/-! ### Section 1: norms on `ℓ¹` and `ℓ²` -/

section Norms

theorem summable_norm_l1 (a : l1Z3) : Summable fun n => ‖a n‖ := by
  have h := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

theorem norm_l1_eq (a : l1Z3) : ‖a‖ = ∑' n, ‖a n‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) a]
  simp

theorem summable_sq_norm_l2 (v : l2Z3) : Summable fun n => ‖v n‖ ^ 2 := by
  have h := (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

theorem norm_sq_l2_eq (v : l2Z3) : ‖v‖ ^ 2 = ∑' n, ‖v n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  simpa using h

/-- `ℓ¹ ⊂ ℓ²` with `‖a‖₂ ≤ ‖a‖₁`. -/
def l1ToL2 : l1Z3 →L[ℂ] l2Z3 :=
  LinearMap.mkContinuous (lp.linearMapOfLE ℂ (fun _ : Fin 3 → ℤ => ℂ) (by norm_num)) 1
    fun a => by
      rw [one_mul]
      set v := lp.linearMapOfLE ℂ (fun _ : Fin 3 → ℤ => ℂ)
        (show (1 : ℝ≥0∞) ≤ 2 by norm_num) a
      have hv : ∀ n, v n = a n := fun n => rfl
      have hS := summable_norm_l1 a
      have hsq : ∀ n, ‖a n‖ ^ 2 ≤ ‖a‖ * ‖a n‖ := fun n => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (by norm_num) a n) (norm_nonneg _)
      have h1 : ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [norm_sq_l2_eq]
        simp_rw [hv]
        calc ∑' n, ‖a n‖ ^ 2 ≤ ∑' n, ‖a‖ * ‖a n‖ :=
              Summable.tsum_le_tsum hsq (by simpa [hv] using summable_sq_norm_l2 v)
                (hS.mul_left _)
          _ = ‖a‖ ^ 2 := by rw [tsum_mul_left, ← norm_l1_eq, sq]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem l1ToL2_apply (a : l1Z3) (n : Fin 3 → ℤ) : l1ToL2 a n = a n := rfl

theorem norm_l1ToL2_le (a : l1Z3) : ‖l1ToL2 a‖ ≤ ‖a‖ := by
  simpa using l1ToL2.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) a

end Norms

/-! ### Section 2: diagonal multipliers `ℓ² → ℓ¹` -/

section Diag

variable (m : (Fin 3 → ℤ) → ℂ) {C₀ : ℝ} (hm : Summable fun n => ‖m n‖ ^ 2)
  (hC₀ : ∑' n, ‖m n‖ ^ 2 ≤ C₀ ^ 2) (hC₀0 : 0 ≤ C₀)

include hm in
theorem summable_norm_mul (v : l2Z3) : Summable fun n => ‖m n * v n‖ := by
  simp_rw [norm_mul]
  exact (sq_tsum_mul_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm
    (summable_sq_norm_l2 v)).1

include hm hC₀ hC₀0 in
theorem tsum_norm_mul_le (v : l2Z3) : ∑' n, ‖m n * v n‖ ≤ C₀ * ‖v‖ := by
  simp_rw [norm_mul]
  obtain ⟨_, hle⟩ := sq_tsum_mul_le (fun _ => norm_nonneg (m _)) (fun _ => norm_nonneg (v _)) hm
    (summable_sq_norm_l2 v)
  rw [← norm_sq_l2_eq] at hle
  have h0 : 0 ≤ ∑' n, ‖m n‖ * ‖v n‖ := tsum_nonneg fun _ => by positivity
  have h2 : (∑' n, ‖m n‖ * ‖v n‖) ^ 2 ≤ (C₀ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact hle.trans (mul_le_mul_of_nonneg_right hC₀ (by positivity))
  exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp h2

/-- The diagonal multiplier `v ↦ m · v` from `ℓ²` to `ℓ¹`, `‖m · v‖₁ ≤ C₀ ‖v‖₂`. -/
def diagL2ToL1 : l2Z3 →L[ℂ] l1Z3 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun n => m n * v n, memℓp_gen (by simpa using summable_norm_mul m hm v)⟩
      map_add' := fun v w => by
        ext n
        change m n * (v n + w n) = m n * v n + m n * w n
        ring
      map_smul' := fun c v => by
        ext n
        change m n * (c * v n) = c * (m n * v n)
        ring }
    C₀ fun v => by
      change ‖(⟨fun n => m n * v n, _⟩ : l1Z3)‖ ≤ C₀ * ‖v‖
      rw [norm_l1_eq]
      exact tsum_norm_mul_le m hm hC₀ hC₀0 v

theorem diagL2ToL1_apply (v : l2Z3) (n : Fin 3 → ℤ) :
    diagL2ToL1 m hm hC₀ hC₀0 v n = m n * v n := rfl

theorem norm_diagL2ToL1_le (v : l2Z3) : ‖diagL2ToL1 m hm hC₀ hC₀0 v‖ ≤ C₀ * ‖v‖ :=
  (diagL2ToL1 m hm hC₀ hC₀0).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hC₀0 _) v

/-- The `ℓ²` norm of `m · v` is at most `δ ‖v‖₂` when `‖m_n‖ ≤ δ`. -/
theorem norm_l1ToL2_diag_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ n, ‖m n‖ ≤ δ) (v : l2Z3) :
    ‖l1ToL2 (diagL2ToL1 m hm hC₀ hC₀0 v)‖ ≤ δ * ‖v‖ := by
  have hpt : ∀ n, ‖l1ToL2 (diagL2ToL1 m hm hC₀ hC₀0 v) n‖ ^ 2 ≤ δ ^ 2 * ‖v n‖ ^ 2 := fun n => by
    rw [l1ToL2_apply, diagL2ToL1_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hδ n) 2) (by positivity)
  have h1 : ‖l1ToL2 (diagL2ToL1 m hm hC₀ hC₀0 v)‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    rw [norm_sq_l2_eq, mul_pow, norm_sq_l2_eq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt (summable_sq_norm_l2 _)
      ((summable_sq_norm_l2 v).mul_left _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

end Diag

/-! ### Section 3: synthesis of `ℓ¹` coefficients and multiplication by an `L²` potential -/

section Synth

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar
measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The function with Fourier coefficients `a ∈ ℓ¹`, as an element of `L²(𝕋³)`. -/
def synthL1 : l1Z3 →L[ℂ] L2Torus3 :=
  ((mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    l1ToL2

theorem repr_synthL1 (a : l1Z3) (n : Fin 3 → ℤ) :
    (mFourierBasis (d := Fin 3)).repr (synthL1 a) n = a n := by
  simp only [synthL1]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]
  exact l1ToL2_apply a n

theorem norm_synthL1 (a : l1Z3) : ‖synthL1 a‖ = ‖l1ToL2 a‖ := by
  simp [synthL1]

/-- **A function with `ℓ¹` Fourier coefficients is bounded by their sum.** -/
theorem ae_norm_synthL1_le (a : l1Z3) :
    ∀ᵐ τ ∂torusMeasure3, ‖(synthL1 a : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤ ‖a‖ := by
  have hcoeff : ∀ n, mFourierCoeff (synthL1 a : UnitAddTorus (Fin 3) → ℂ) n = a n := fun n => by
    rw [← mFourierBasis_repr]
    exact repr_synthL1 a n
  have hs : Summable fun n => ‖mFourierCoeff (synthL1 a : UnitAddTorus (Fin 3) → ℂ) n‖ := by
    simp_rw [hcoeff]; exact summable_norm_l1 a
  have h := ae_norm_le_tsum_norm_mFourierCoeff (Lp.memLp (synthL1 a)) hs
  simp_rw [hcoeff, ← norm_l1_eq] at h
  exact h

variable (Q : UnitAddTorus (Fin 3) → ℂ) (hQ : MemLp Q 2 torusMeasure3)

/-- `‖Q‖_{L²}` as a real number. -/
def l2Norm : ℝ := (eLpNorm Q 2 torusMeasure3).toReal

theorem l2Norm_nonneg : 0 ≤ l2Norm Q := ENNReal.toReal_nonneg

include hQ in
/-- `Q f ∈ L²` with `‖Q f‖₂ ≤ B ‖Q‖₂` whenever `‖f‖ ≤ B` a.e. -/
theorem memLp_mul_and_eLpNorm_le {f : UnitAddTorus (Fin 3) → ℂ}
    (hf : AEStronglyMeasurable f torusMeasure3) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ᵐ τ ∂torusMeasure3, ‖f τ‖ ≤ B) :
    MemLp (fun τ => Q τ * f τ) 2 torusMeasure3 ∧
      (eLpNorm (fun τ => Q τ * f τ) 2 torusMeasure3).toReal ≤ B * l2Norm Q := by
  have hle : ∀ᵐ τ ∂torusMeasure3, ‖Q τ * f τ‖ ≤ ‖B • Q τ‖ := by
    filter_upwards [hfB] with τ hτ
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hB, mul_comm]
    exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
  have hBQ : MemLp (B • Q) 2 torusMeasure3 := hQ.const_smul B
  have hm : MemLp (fun τ => Q τ * f τ) 2 torusMeasure3 :=
    hBQ.of_le (hQ.aestronglyMeasurable.mul hf) hle
  refine ⟨hm, ?_⟩
  have h1 : eLpNorm (fun τ => Q τ * f τ) 2 torusMeasure3 ≤ eLpNorm (B • Q) 2 torusMeasure3 :=
    eLpNorm_mono_ae (hQ.aestronglyMeasurable.mul hf) hle
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB] at h1
  calc (eLpNorm (fun τ => Q τ * f τ) 2 torusMeasure3).toReal
      ≤ (ENNReal.ofReal B * eLpNorm Q 2 torusMeasure3).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.ne) h1
    _ = B * l2Norm Q := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]; rfl

include hQ in
theorem memLp_mul_synthL1 (a : l1Z3) :
    MemLp (fun τ => Q τ * (synthL1 a : UnitAddTorus (Fin 3) → ℂ) τ) 2 torusMeasure3 :=
  (memLp_mul_and_eLpNorm_le Q hQ (Lp.aestronglyMeasurable _) (norm_nonneg a)
    (ae_norm_synthL1_le a)).1

/-- Multiplication by `Q ∈ L²` on functions with `ℓ¹` coefficients, into `L²(𝕋³)`. -/
def potMulL1 : l1Z3 →L[ℂ] L2Torus3 :=
  LinearMap.mkContinuous
    { toFun := fun a => (memLp_mul_synthL1 Q hQ a).toLp _
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(memLp_mul_synthL1 Q hQ (a + b)).coeFn_toLp,
          (memLp_mul_synthL1 Q hQ a).coeFn_toLp, (memLp_mul_synthL1 Q hQ b).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_synthL1 Q hQ a).toLp _) ((memLp_mul_synthL1 Q hQ b).toLp _),
          Lp.coeFn_add (synthL1 a) (synthL1 b)] with τ h1 h2 h3 h4 h5
        rw [h4, Pi.add_apply, h1, h2, h3, map_add, h5, Pi.add_apply, mul_add]
      map_smul' := fun c a => by
        apply Lp.ext
        filter_upwards [(memLp_mul_synthL1 Q hQ (c • a)).coeFn_toLp,
          (memLp_mul_synthL1 Q hQ a).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_synthL1 Q hQ a).toLp _),
          Lp.coeFn_smul c (synthL1 a)] with τ h1 h2 h3 h4
        rw [RingHom.id_apply, h3, Pi.smul_apply, h2, h1, map_smul, h4, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
    (l2Norm Q) fun a => by
      change ‖(memLp_mul_synthL1 Q hQ a).toLp _‖ ≤ l2Norm Q * ‖a‖
      rw [Lp.norm_toLp, mul_comm]
      exact (memLp_mul_and_eLpNorm_le Q hQ (Lp.aestronglyMeasurable _) (norm_nonneg a)
        (ae_norm_synthL1_le a)).2

theorem potMulL1_coeFn (a : l1Z3) :
    (potMulL1 Q hQ a : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => Q τ * (synthL1 a : UnitAddTorus (Fin 3) → ℂ) τ :=
  (memLp_mul_synthL1 Q hQ a).coeFn_toLp

theorem norm_potMulL1_le (a : l1Z3) : ‖potMulL1 Q hQ a‖ ≤ l2Norm Q * ‖a‖ :=
  (potMulL1 Q hQ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (l2Norm_nonneg Q) _) a

/-- If `‖Q‖ ≤ B` a.e., then `‖Q f‖₂ ≤ B ‖f‖₂`. -/
theorem norm_potMulL1_le_of_bounded {B : ℝ} (hB : 0 ≤ B)
    (hQB : ∀ᵐ τ ∂torusMeasure3, ‖Q τ‖ ≤ B) (a : l1Z3) :
    ‖potMulL1 Q hQ a‖ ≤ B * ‖l1ToL2 a‖ := by
  rw [← norm_synthL1]
  have hle : ∀ᵐ τ ∂torusMeasure3,
      ‖(potMulL1 Q hQ a : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤
        ‖((B • (synthL1 a : L2Torus3) : L2Torus3) : UnitAddTorus (Fin 3) → ℂ) τ‖ := by
    filter_upwards [potMulL1_coeFn Q hQ a, hQB, Lp.coeFn_smul B (synthL1 a : L2Torus3)]
      with τ h1 h2 h3
    rw [h1, h3, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  calc ‖potMulL1 Q hQ a‖ ≤ ‖B • (synthL1 a : L2Torus3)‖ := Lp.norm_le_norm_of_ae_le hle
    _ = B * ‖synthL1 a‖ := by rw [norm_smul, Real.norm_of_nonneg hB]

/-! ### Section 4: the iteration map and its two-step contraction -/

/-- The CGO iteration map `T r̂ = m · (Q r)^` on `ℓ¹(ℤ³)`. -/
def iterL1 (m : (Fin 3 → ℤ) → ℂ) {C₀ : ℝ} (hm : Summable fun n => ‖m n‖ ^ 2)
    (hC₀ : ∑' n, ‖m n‖ ^ 2 ≤ C₀ ^ 2) (hC₀0 : 0 ≤ C₀) : l1Z3 →L[ℂ] l1Z3 :=
  (diagL2ToL1 m hm hC₀ hC₀0).comp
    (((mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (potMulL1 Q hQ))

variable (m : (Fin 3 → ℤ) → ℂ) {C₀ : ℝ} (hm : Summable fun n => ‖m n‖ ^ 2)
  (hC₀ : ∑' n, ‖m n‖ ^ 2 ≤ C₀ ^ 2) (hC₀0 : 0 ≤ C₀)

theorem iterL1_apply (a : l1Z3) :
    iterL1 Q hQ m hm hC₀ hC₀0 a =
      diagL2ToL1 m hm hC₀ hC₀0 ((mFourierBasis (d := Fin 3)).repr (potMulL1 Q hQ a)) := rfl

/-- `‖T r̂‖_{ℓ¹} ≤ C₀ ‖Q‖₂ ‖r̂‖_{ℓ¹}`. -/
theorem norm_iterL1_le (a : l1Z3) :
    ‖iterL1 Q hQ m hm hC₀ hC₀0 a‖ ≤ C₀ * (l2Norm Q * ‖a‖) := by
  rw [iterL1_apply]
  refine (norm_diagL2ToL1_le m hm hC₀ hC₀0 _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_potMulL1_le Q hQ a) hC₀0

/-- `‖T r̂‖_{ℓ²} ≤ δ ‖Q‖₂ ‖r̂‖_{ℓ¹}` when `‖m_n‖ ≤ δ`. -/
theorem norm_l1ToL2_iterL1_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ n, ‖m n‖ ≤ δ) (a : l1Z3) :
    ‖l1ToL2 (iterL1 Q hQ m hm hC₀ hC₀0 a)‖ ≤ δ * (l2Norm Q * ‖a‖) := by
  rw [iterL1_apply]
  refine (norm_l1ToL2_diag_le m hm hC₀ hC₀0 hδ0 hδ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_potMulL1_le Q hQ a) hδ0

/-- `‖T_b ŝ‖_{ℓ¹} ≤ C₀ B ‖ŝ‖_{ℓ²}` for a bounded potential `‖Q_b‖ ≤ B`. -/
theorem norm_iterL1_le_of_bounded {B : ℝ} (hB : 0 ≤ B)
    (hQB : ∀ᵐ τ ∂torusMeasure3, ‖Q τ‖ ≤ B) (a : l1Z3) :
    ‖iterL1 Q hQ m hm hC₀ hC₀0 a‖ ≤ C₀ * (B * ‖l1ToL2 a‖) := by
  rw [iterL1_apply]
  refine (norm_diagL2ToL1_le m hm hC₀ hC₀0 _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_potMulL1_le_of_bounded Q hQ hB hQB a) hC₀0

/-- `T` is additive in the potential. -/
theorem iterL1_add_pot {Q₁ Q₂ : UnitAddTorus (Fin 3) → ℂ} (h₁ : MemLp Q₁ 2 torusMeasure3)
    (h₂ : MemLp Q₂ 2 torusMeasure3) (hsum : ∀ τ, Q τ = Q₁ τ + Q₂ τ) (a : l1Z3) :
    iterL1 Q hQ m hm hC₀ hC₀0 a =
      iterL1 Q₁ h₁ m hm hC₀ hC₀0 a + iterL1 Q₂ h₂ m hm hC₀ hC₀0 a := by
  have hpot : potMulL1 Q hQ a = potMulL1 Q₁ h₁ a + potMulL1 Q₂ h₂ a := by
    apply Lp.ext
    filter_upwards [potMulL1_coeFn Q hQ a, potMulL1_coeFn Q₁ h₁ a, potMulL1_coeFn Q₂ h₂ a,
      Lp.coeFn_add (potMulL1 Q₁ h₁ a) (potMulL1 Q₂ h₂ a)] with τ e e₁ e₂ e₃
    rw [e, e₃, Pi.add_apply, e₁, e₂, hsum τ, add_mul]
  rw [iterL1_apply, iterL1_apply, iterL1_apply, hpot, map_add, map_add]

/-- **Two-step contraction:** with `Q = Q_b + Q_s`, `‖Q_b‖ ≤ B`, `‖m_n‖ ≤ δ`,
`‖T² r̂‖_{ℓ¹} ≤ C₀ ‖Q‖₂ (C₀ ‖Q_s‖₂ + B δ) ‖r̂‖_{ℓ¹}`. -/
theorem norm_iterL1_iterL1_le {Qb Qs : UnitAddTorus (Fin 3) → ℂ} (hQb : MemLp Qb 2 torusMeasure3)
    (hQs : MemLp Qs 2 torusMeasure3) (hsum : ∀ τ, Q τ = Qb τ + Qs τ) {B : ℝ} (hB : 0 ≤ B)
    (hQbB : ∀ᵐ τ ∂torusMeasure3, ‖Qb τ‖ ≤ B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ n, ‖m n‖ ≤ δ)
    (a : l1Z3) :
    ‖iterL1 Q hQ m hm hC₀ hC₀0 (iterL1 Q hQ m hm hC₀ hC₀0 a)‖ ≤
      C₀ * l2Norm Q * (C₀ * l2Norm Qs + B * δ) * ‖a‖ := by
  set b := iterL1 Q hQ m hm hC₀ hC₀0 a
  rw [iterL1_add_pot Q hQ m hm hC₀ hC₀0 hQb hQs hsum b]
  have h1 := norm_iterL1_le_of_bounded Qb hQb m hm hC₀ hC₀0 hB hQbB b
  have h2 := norm_iterL1_le Qs hQs m hm hC₀ hC₀0 b
  have h3 := norm_iterL1_le Q hQ m hm hC₀ hC₀0 a
  have h4 := norm_l1ToL2_iterL1_le Q hQ m hm hC₀ hC₀0 hδ0 hδ a
  have hq := l2Norm_nonneg Q
  have hqs := l2Norm_nonneg Qs
  calc ‖iterL1 Qb hQb m hm hC₀ hC₀0 b + iterL1 Qs hQs m hm hC₀ hC₀0 b‖
      ≤ ‖iterL1 Qb hQb m hm hC₀ hC₀0 b‖ + ‖iterL1 Qs hQs m hm hC₀ hC₀0 b‖ := norm_add_le _ _
    _ ≤ C₀ * (B * (δ * (l2Norm Q * ‖a‖))) + C₀ * (l2Norm Qs * (C₀ * (l2Norm Q * ‖a‖))) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hB) hC₀0)
        · exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hqs) hC₀0)
    _ = C₀ * l2Norm Q * (C₀ * l2Norm Qs + B * δ) * ‖a‖ := by ring

/-- **A priori bounds for any `ℓ¹` solution** of `r̂ = y + T r̂` when `‖T²‖ ≤ ½`:
`‖r̂‖_{ℓ¹} ≤ 2 (1 + C₀ ‖Q‖₂) ‖y‖_{ℓ¹}`. -/
theorem norm_le_of_fixedPoint (hT2 : ∀ a, ‖iterL1 Q hQ m hm hC₀ hC₀0
      (iterL1 Q hQ m hm hC₀ hC₀0 a)‖ ≤ (1 / 2) * ‖a‖) {r y : l1Z3}
    (hr : r = y + iterL1 Q hQ m hm hC₀ hC₀0 r) :
    ‖r‖ ≤ 2 * (1 + C₀ * l2Norm Q) * ‖y‖ := by
  set T := iterL1 Q hQ m hm hC₀ hC₀0
  have hr2 : r = y + T y + T (T r) := by
    conv_lhs => rw [hr]
    conv_lhs => rw [hr]
    rw [map_add]
    abel
  have hTy : ‖T y‖ ≤ C₀ * l2Norm Q * ‖y‖ := by
    have := norm_iterL1_le Q hQ m hm hC₀ hC₀0 y; linarith [mul_assoc C₀ (l2Norm Q) ‖y‖]
  have h1 : ‖r‖ ≤ ‖y‖ + C₀ * l2Norm Q * ‖y‖ + (1 / 2) * ‖r‖ := by
    calc ‖r‖ = ‖y + T y + T (T r)‖ := by rw [← hr2]
      _ ≤ ‖y‖ + ‖T y‖ + ‖T (T r)‖ := norm_add₃_le
      _ ≤ _ := by gcongr; exact hT2 r
  linarith

end Synth

/-! ### Section 5: existence, uniqueness and bounds of the remainder -/

section Remainder

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- `‖f‖_{L²}² = ∫ ‖f‖²` as reals. -/
theorem l2Norm_sq_eq {f : UnitAddTorus (Fin 3) → ℂ} (hf : MemLp f 2 torusMeasure3) :
    l2Norm f ^ 2 = ∫ τ, ‖f τ‖ ^ 2 ∂torusMeasure3 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  unfold l2Norm
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

/-- **Bounded + small split of an `L²` potential.** -/
theorem exists_split (Q : UnitAddTorus (Fin 3) → ℂ) (hQ : MemLp Q 2 torusMeasure3)
    (hQm : StronglyMeasurable Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Qb Qs : UnitAddTorus (Fin 3) → ℂ) (_hQb : MemLp Qb 2 torusMeasure3)
      (_hQs : MemLp Qs 2 torusMeasure3) (B : ℝ), 0 ≤ B ∧ (∀ τ, Q τ = Qb τ + Qs τ) ∧
      (∀ᵐ τ ∂torusMeasure3, ‖Qb τ‖ ≤ B) ∧ l2Norm Qs ≤ ε := by
  obtain ⟨N, hN0, hN⟩ := exists_integral_sq_norm_tail_le hQ hQm (pow_pos hε 2)
  have hS : MeasurableSet {τ | N < ‖Q τ‖} := measurableSet_lt measurable_const hQm.measurable.norm
  refine ⟨{τ | N < ‖Q τ‖}ᶜ.indicator Q, {τ | N < ‖Q τ‖}.indicator Q,
    hQ.indicator hS.compl.nullMeasurableSet, hQ.indicator hS.nullMeasurableSet, N, hN0,
    fun τ => (congrFun (Set.indicator_compl_add_self {τ | N < ‖Q τ‖} Q) τ).symm,
    Eventually.of_forall fun τ => ?_, ?_⟩
  · by_cases h : τ ∈ {τ | N < ‖Q τ‖}ᶜ
    · rw [Set.indicator_of_mem h]
      simpa using h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact hN0
  · have h2 := l2Norm_sq_eq (hQ.indicator hS.nullMeasurableSet)
    have h3 : l2Norm ({τ | N < ‖Q τ‖}.indicator Q) ^ 2 ≤ ε ^ 2 := h2 ▸ hN
    exact (pow_le_pow_iff_left₀ (l2Norm_nonneg _) hε.le two_ne_zero).mp h3

/-- **`‖T²‖ ≤ ½` for all small multipliers.** For every `Q ∈ L²(𝕋³)` (strongly measurable) and
`C₀ ≥ 0` there is `δ₀ > 0` such that `‖T(T r̂)‖ ≤ ½ ‖r̂‖` for every multiplier `m` with
`Σ ‖m_n‖² ≤ C₀²` and `‖m_n‖ ≤ δ ≤ δ₀`. -/
theorem exists_delta_norm_iterL1_iterL1_le (Q : UnitAddTorus (Fin 3) → ℂ)
    (hQ : MemLp Q 2 torusMeasure3) (hQm : StronglyMeasurable Q) {C₀ : ℝ} (hC₀0 : 0 ≤ C₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : (Fin 3 → ℤ) → ℂ) (hm : Summable fun n => ‖m n‖ ^ 2)
      (hC₀ : ∑' n, ‖m n‖ ^ 2 ≤ C₀ ^ 2) {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → (∀ n, ‖m n‖ ≤ δ) →
      ∀ a, ‖iterL1 Q hQ m hm hC₀ hC₀0 (iterL1 Q hQ m hm hC₀ hC₀0 a)‖ ≤ (1 / 2) * ‖a‖ := by
  set q := l2Norm Q
  have hq := l2Norm_nonneg Q
  have hK : 0 < 4 * (C₀ ^ 2 * q + 1) := by positivity
  obtain ⟨Qb, Qs, hQb, hQs, B, hB, hsum, hQbB, hQs_le⟩ :=
    exists_split Q hQ hQm (ε := 1 / (4 * (C₀ ^ 2 * q + 1))) (by positivity)
  refine ⟨1 / (4 * (C₀ * q + 1) * (B + 1)), by positivity, fun m hm hC₀ δ hδ0 hδ hmδ a => ?_⟩
  refine (norm_iterL1_iterL1_le Q hQ m hm hC₀ hC₀0 hQb hQs hsum hB hQbB hδ0 hmδ a).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
  have hqs := l2Norm_nonneg Qs
  have e1 : C₀ * q * (C₀ * l2Norm Qs) ≤ 1 / 4 := by
    have : C₀ ^ 2 * q * l2Norm Qs ≤ C₀ ^ 2 * q * (1 / (4 * (C₀ ^ 2 * q + 1))) :=
      mul_le_mul_of_nonneg_left hQs_le (by positivity)
    have h2 : C₀ ^ 2 * q * (1 / (4 * (C₀ ^ 2 * q + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ hK (by norm_num)]; nlinarith
    nlinarith
  have e2 : C₀ * q * (B * δ) ≤ 1 / 4 := by
    have hB' : B * δ ≤ B * (1 / (4 * (C₀ * q + 1) * (B + 1))) := mul_le_mul_of_nonneg_left hδ hB
    have h3 : C₀ * q * (B * (1 / (4 * (C₀ * q + 1) * (B + 1)))) ≤ 1 / 4 := by
      rw [show C₀ * q * (B * (1 / (4 * (C₀ * q + 1) * (B + 1)))) =
        (C₀ * q / (C₀ * q + 1)) * (B / (B + 1)) / 4 by field_simp]
      have i1 : C₀ * q / (C₀ * q + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have i2 : B / (B + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have i3 : 0 ≤ C₀ * q / (C₀ * q + 1) := by positivity
      have i4 : 0 ≤ B / (B + 1) := by positivity
      have := mul_le_mul i1 i2 i4 zero_le_one
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hB' (by positivity : 0 ≤ C₀ * q)]
  nlinarith

/-- **BOUNDED CGO REMAINDER FOR AN `L²` POTENTIAL.** For every strongly measurable
`Q ∈ L²(𝕋³)` and `C₀ ≥ 0` there is `δ₀ > 0` such that for every multiplier `m` with
`Σ ‖m_n‖² ≤ C₀²` and `‖m_n‖ ≤ δ ≤ δ₀` and every source `g ∈ L²(𝕋³)` there is exactly one
`r̂ ∈ ℓ¹(ℤ³)` with `r̂_n = m_n ((g + Q r)^)_n` for all `n` (`r` the function with coefficients
`r̂`, bounded by `‖r̂‖_{ℓ¹}`), and
`‖r̂‖_{ℓ¹} ≤ 2 (1 + C₀ ‖Q‖₂) C₀ ‖g‖₂`, `‖r̂‖_{ℓ²} ≤ δ (‖g‖₂ + ‖Q‖₂ ‖r̂‖_{ℓ¹})`. -/
theorem exists_bounded_remainder (Q : UnitAddTorus (Fin 3) → ℂ) (hQ : MemLp Q 2 torusMeasure3)
    (hQm : StronglyMeasurable Q) {C₀ : ℝ} (hC₀0 : 0 ≤ C₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : (Fin 3 → ℤ) → ℂ) (_hm : Summable fun n => ‖m n‖ ^ 2)
      (_hC₀ : ∑' n, ‖m n‖ ^ 2 ≤ C₀ ^ 2) {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → (∀ n, ‖m n‖ ≤ δ) →
      ∀ g : L2Torus3, ∃! r : l1Z3,
        (∀ n, r n = m n * (mFourierBasis (d := Fin 3)).repr (g + potMulL1 Q hQ r) n) ∧
        ‖r‖ ≤ 2 * (1 + C₀ * l2Norm Q) * (C₀ * ‖g‖) ∧
        ‖l1ToL2 r‖ ≤ δ * (‖g‖ + l2Norm Q * ‖r‖) := by
  obtain ⟨δ₀, hδ₀, hT2⟩ := exists_delta_norm_iterL1_iterL1_le Q hQ hQm hC₀0
  refine ⟨δ₀, hδ₀, fun m hm hC₀ δ hδ0 hδ hmδ g => ?_⟩
  set T := iterL1 Q hQ m hm hC₀ hC₀0 with hTdef
  have hT2' := hT2 m hm hC₀ hδ0 hδ hmδ
  set y : l1Z3 := diagL2ToL1 m hm hC₀ hC₀0 ((mFourierBasis (d := Fin 3)).repr g) with hydef
  -- fixed-point form of the coefficient equation
  have key : ∀ (r : l1Z3) (n : Fin 3 → ℤ),
      (y + T r) n = m n * (mFourierBasis (d := Fin 3)).repr (g + potMulL1 Q hQ r) n := by
    intro r n
    rw [map_add]
    change m n * _ + m n * _ = m n * (_ + _)
    rw [mul_add]
    rfl
  have hiff : ∀ r : l1Z3,
      (∀ n, r n = m n * (mFourierBasis (d := Fin 3)).repr (g + potMulL1 Q hQ r) n) ↔
        r = y + T r := by
    intro r
    constructor
    · intro h
      ext n
      rw [h n, key]
    · intro h n
      rw [← key, ← h]
  -- `‖T²‖ < 1` gives a unit `1 - T`
  have hnormT2 : ‖T ^ 2‖ < 1 := by
    have : ‖T ^ 2‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
      rw [pow_two]
      exact hT2' a
    linarith
  have hu2 : IsUnit (1 - T ^ 2) := (Units.oneSub (T ^ 2) hnormT2).isUnit
  have hcomm : Commute (1 - T) (1 + T) := by
    have h1 : Commute (1 - T) T := (Commute.one_left T).sub_left (Commute.refl T)
    exact (Commute.one_right (1 - T)).add_right h1
  have hfac : (1 - T) * (1 + T) = 1 - T ^ 2 := by
    rw [sub_mul, one_mul, mul_add, mul_one, pow_two]; abel
  have hu : IsUnit (1 - T) := ((hcomm.isUnit_mul_iff).mp (hfac ▸ hu2)).1
  obtain ⟨U, hU⟩ := hu
  -- existence
  set r := (↑U⁻¹ : l1Z3 →L[ℂ] l1Z3) y with hrdef
  have hrfix : r = y + T r := by
    have h1 : r - T r = y := by
      change ((1 - T) * ↑U⁻¹) y = y
      rw [← hU, Units.mul_inv]
      rfl
    rw [← h1]; abel
  have hbound : ∀ r' : l1Z3, r' = y + T r' →
      ‖r'‖ ≤ 2 * (1 + C₀ * l2Norm Q) * (C₀ * ‖g‖) := by
    intro r' hr'
    refine (norm_le_of_fixedPoint Q hQ m hm hC₀ hC₀0 hT2' hr').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by have := l2Norm_nonneg Q; positivity)
    refine (norm_diagL2ToL1_le m hm hC₀ hC₀0 _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  refine ⟨r, ⟨(hiff r).mpr hrfix, hbound r hrfix, ?_⟩, fun r' hr' => ?_⟩
  · -- the `ℓ²` bound
    have h1 : ‖l1ToL2 y‖ ≤ δ * ‖g‖ := by
      have := norm_l1ToL2_diag_le m hm hC₀ hC₀0 hδ0 hmδ ((mFourierBasis (d := Fin 3)).repr g)
      rwa [LinearIsometryEquiv.norm_map] at this
    have h2 := norm_l1ToL2_iterL1_le Q hQ m hm hC₀ hC₀0 hδ0 hmδ r
    calc ‖l1ToL2 r‖ = ‖l1ToL2 y + l1ToL2 (T r)‖ := by rw [← map_add, ← hrfix]
      _ ≤ ‖l1ToL2 y‖ + ‖l1ToL2 (T r)‖ := norm_add_le _ _
      _ ≤ δ * ‖g‖ + δ * (l2Norm Q * ‖r‖) := add_le_add h1 h2
      _ = δ * (‖g‖ + l2Norm Q * ‖r‖) := by ring
  · -- uniqueness: the difference solves the homogeneous equation
    have hr'fix := (hiff r').mp hr'.1
    have hd : r' - r = 0 + T (r' - r) := by
      rw [map_sub, zero_add]
      conv_lhs => rw [hr'fix, hrfix]
      abel
    have h0 := norm_le_of_fixedPoint Q hQ m hm hC₀ hC₀0 hT2' hd
    rw [norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Remainder

end MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
