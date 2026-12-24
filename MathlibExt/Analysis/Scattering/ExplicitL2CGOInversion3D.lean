/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D

/-!
# Elementary Closed-Form `L²` / `L^p` CGO Inversion Bounds in 3D (AH8)

`SquareIntegrableCGOInversion3D` proves the `O(s⁻¹)` Fourier limit of the `L²` Faddeev–Hähner CGO
scattering transform (`exists_norm_cgoScatteringTransformL2_sub_fourier_le`), but leaves `c₀` and
`C` existential and dependent on `ξ` through `cgoFrame ξ` and the un-evaluated lattice sums of
`FaddeevLatticeSum3D`.

This module removes that leftover completely with 100% elementary closed forms (built strictly from
rational arithmetic, `Real.pi`, `Real.sqrt`, real powers, and `max`, with zero `∃`, zero `tsum`,
zero `sSup`, and zero `ξ`/frame dependence):

1. **Elementary 1D lattice-sum bounds & explicit Faddeev lattice constant (`Section 1`):**
   - `tsum_latticeWeight_inv_le : ∑' m : ℤ, (latticeWeight m)⁻¹ ≤ 4` (telescoping).
   - `tsum_latticeWeight_rpow_neg_two_thirds_le : ∑' m : ℤ, latticeWeight m ^ (-(2 / 3 : ℝ)) ≤ 9`
     (purely algebraic cubic telescoping — zero calculus).
   - `elemFaddeevLatticeConst3D k L` and `tsum_sq_norm_inv_faddeevEigG_le_elem`: uniform over all
     frames `b`, all `c ≥ 1`, and all admissible `ζ` with `ζ · ζ = k²`.
2. **Frame-independent torus `L²` norm & tail bounds (`Section 2`):**
   - `l2Norm_torusContrastL2_le`: `‖k² 1_X η ∘ Q_L‖_{L²(𝕋³)} ≤ k² L^(-3/2) ‖η‖_{L²(ℝ³)}`.
   - `l2Norm_sq_torusTail_le`: pushes the truncation tail bound back to `X ∩ {x | B < ‖η x‖}`.
3. **Explicit elementary `L²` CGO remainder & Fourier rate (`Section 3`):**
   - `elemL2CgoK1`, `elemL2CgoK2`, `elemL2CgoRateConst3D`, `elemL2CgoTailTarget`,
     `elemL2CgoThreshold3D`.
   - `norm_cgoRemainderL2_le_elem` and `norm_cgoScatteringTransformL2_sub_fourier_le_elem` (zero
     `∃ c₀`, zero `∃ C`, zero `ξ`-dependence).
4. **Tail-free elementary closed forms for unbounded `L^p` (`2 < p < ∞`) and `L^∞` (`Section 4`):**
   - `elemLpCutoff3D` and `norm_cgoScatteringTransformL2_sub_fourier_le_elem_Lp` via Chebyshev.
   - `norm_cgoScatteringTransformL2_sub_fourier_le_elem_bounded` (zero tail hypothesis).
5. **Unified capstone (`Section 5`):** `explicit_L2_cgo_inversion_3D_capstone`.

No existing file is modified. All results depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D

open MeasureTheory FourierTransform Filter Topology Metric Set Finset UnitAddTorus
open scoped ENNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D
open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D

/-- As in `SquareIntegrableFaddeevRemainder3D`, `ℝ / ℤ` carries normalized Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: elementary 1D lattice-sum bounds & explicit Faddeev constant -/

section LatticeBounds

private theorem tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ m : ℤ, f (-m) = f m) :
    ∑' m : ℤ, f m = f 0 + 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := by rintro (n | n) <;> rfl
      right_inv := by rintro (n | n) <;> rfl }
  have h1 : ∑' m : ℤ, f m = ∑' s : ℕ ⊕ ℕ, f (e s) := (Equiv.tsum_eq e f).symm
  have h2 : ∑' s : ℕ ⊕ ℕ, f (e s) =
      (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) :=
    (hf.comp_injective Int.ofNat_injective).tsum_sum
      (hf.comp_injective fun _ _ h => Int.negSucc.inj h)
  have hnat : ∑' n : ℕ, f (n : ℤ) = f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    have := (hf.comp_injective Int.ofNat_injective).tsum_eq_zero_add
    simpa [Function.comp_def] using this
  have hneg : ∑' n : ℕ, f (Int.negSucc n) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    refine tsum_congr fun n => ?_
    rw [Int.negSucc_eq, heven]
    congr 1
  rw [h1, h2, hnat, hneg]
  ring

private theorem latticeWeight_neg (m : ℤ) : latticeWeight (-m) = latticeWeight m := by
  unfold latticeWeight
  push_cast
  ring

private theorem inv_latticeWeight_succ_le (n : ℕ) (hn : 1 ≤ n) :
    (latticeWeight ((n + 1 : ℕ) : ℤ))⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlw : 0 < latticeWeight ((n + 1 : ℕ) : ℤ) := latticeWeight_pos _
  rw [show (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * (n + 1 : ℕ))⁻¹ by
    field_simp; push_cast; ring]
  refine inv_anti₀ (by positivity) ?_
  unfold latticeWeight
  push_cast
  nlinarith

/-- **Elementary 1D lattice sum:** `∑_{m ∈ ℤ} (1 + m²)⁻¹ ≤ 4`. -/
theorem tsum_latticeWeight_inv_le : ∑' m : ℤ, (latticeWeight m)⁻¹ ≤ 4 := by
  have hf : Summable fun m : ℤ => (latticeWeight m)⁻¹ := summable_latticeWeight_inv
  have hpos : Summable fun n : ℕ => (latticeWeight ((n + 1 : ℕ) : ℤ))⁻¹ :=
    hf.comp_injective fun _ _ h => by omega
  have hhalf : ∑' n : ℕ, (latticeWeight ((n + 1 : ℕ) : ℤ))⁻¹ ≤ 3 / 2 := by
    refine hpos.tsum_le_of_sum_range_le fun N => ?_
    cases N with
    | zero => simp; norm_num
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      have h0 : (latticeWeight ((0 + 1 : ℕ) : ℤ))⁻¹ = 1 / 2 := by
        unfold latticeWeight; norm_num
      have htail : ∑ k ∈ Finset.range N, (latticeWeight ((k + 2 : ℕ) : ℤ))⁻¹ ≤
          1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep := inv_latticeWeight_succ_le (m + 1) (by omega)
          have hcast : latticeWeight ((m + 2 : ℕ) : ℤ) = latticeWeight ((m + 1 + 1 : ℕ) : ℤ) := rfl
          rw [hcast]
          have heq1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          have heq2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
          rw [heq1] at ih hstep
          rw [heq2] at hstep ⊢
          linarith
      have hNpos : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have heq : ∑ k ∈ Finset.range N, (latticeWeight ((k + 1 + 1 : ℕ) : ℤ))⁻¹ =
          ∑ k ∈ Finset.range N, (latticeWeight ((k + 2 : ℕ) : ℤ))⁻¹ := rfl
      rw [h0, heq]
      linarith
  rw [tsum_int_of_even hf (fun m => by rw [latticeWeight_neg])]
  have hz : (latticeWeight 0)⁻¹ = 1 := by unfold latticeWeight; norm_num
  rw [hz]
  linarith

private theorem rpow_neg_four_thirds_le_telescope {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤
      3 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set x : ℝ := (n : ℝ)
  set y : ℝ := ((n + 1 : ℕ) : ℝ)
  have hyx : y = x + 1 := by simp [x, y]
  have h1 : (1 + 1 / (3 * y)) ^ 3 ≤ y / x := by
    rw [le_div_iff₀ hn0]
    have hmul : (1 + 1 / (3 * y)) ^ 3 * (27 * y ^ 3) = (3 * y + 1) ^ 3 := by
      field_simp; ring
    have hpoly : x * (3 * y + 1) ^ 3 ≤ 27 * y ^ 4 := by
      rw [hyx]
      nlinarith [sq_nonneg x]
    have h27 : 0 < 27 * y ^ 3 := by positivity
    have hscaled : (1 + 1 / (3 * y)) ^ 3 * x * (27 * y ^ 3) ≤ y * (27 * y ^ 3) := by
      calc (1 + 1 / (3 * y)) ^ 3 * x * (27 * y ^ 3)
          = x * ((1 + 1 / (3 * y)) ^ 3 * (27 * y ^ 3)) := by ring
        _ = x * (3 * y + 1) ^ 3 := by rw [hmul]
        _ ≤ 27 * y ^ 4 := hpoly
        _ = y * (27 * y ^ 3) := by ring
    exact le_of_mul_le_mul_right hscaled h27
  have hcube : 1 + 1 / (3 * y) ≤ (y / x) ^ (1 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : ((1 + 1 / (3 * y)) ^ 3) ^ (1 / 3 : ℝ) = 1 + 1 / (3 * y) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hpow
  have hmul : y ^ (-(4 / 3 : ℝ)) = y ^ (-(1 / 3 : ℝ)) * y⁻¹ := by
    rw [← Real.rpow_neg_one y, ← Real.rpow_add hn1]
    norm_num
  have hrat : (y / x) ^ (1 / 3 : ℝ) * y ^ (-(1 / 3 : ℝ)) = x ^ (-(1 / 3 : ℝ)) := by
    rw [Real.div_rpow hn1.le hn0.le, div_mul_eq_mul_div,
      ← Real.rpow_add hn1, add_neg_cancel, Real.rpow_zero, one_div, Real.rpow_neg hn0.le]
  have hy_pos : 0 < y ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn1 _
  have hscaled := mul_le_mul_of_nonneg_right hcube hy_pos.le
  rw [hrat] at hscaled
  rw [hmul]
  have : 1 / (3 * y) * y ^ (-(1 / 3 : ℝ)) = y ^ (-(1 / 3 : ℝ)) * y⁻¹ / 3 := by ring
  linarith

private theorem latticeWeight_rpow_neg_two_thirds_succ_le (n : ℕ) (hn : 1 ≤ n) :
    latticeWeight ((n + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) ≤
      3 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ latticeWeight ((n + 1 : ℕ) : ℤ) := by
    unfold latticeWeight; push_cast; linarith
  have hstep : latticeWeight ((n + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) ≤
      (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have heq : (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) = ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]
    norm_num
  exact (hstep.trans_eq heq).trans (rpow_neg_four_thirds_le_telescope hn)

/-- **Elementary 1D lattice sum:** `∑_{m ∈ ℤ} (1 + m²)^(-2/3) ≤ 9`. -/
theorem tsum_latticeWeight_rpow_neg_two_thirds_le :
    ∑' m : ℤ, latticeWeight m ^ (-(2 / 3 : ℝ)) ≤ 9 := by
  have hf : Summable fun m : ℤ => latticeWeight m ^ (-(2 / 3 : ℝ)) :=
    summable_latticeWeight_rpow_neg (by norm_num)
  have hpos : Summable fun n : ℕ => latticeWeight ((n + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) :=
    hf.comp_injective fun _ _ h => by omega
  have hhalf : ∑' n : ℕ, latticeWeight ((n + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) ≤ 4 := by
    refine hpos.tsum_le_of_sum_range_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      have h0 : latticeWeight ((0 + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ latticeWeight ((0 + 1 : ℕ) : ℤ) := by unfold latticeWeight; norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      have htail : ∑ k ∈ Finset.range N, latticeWeight ((k + 2 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) ≤
          3 * (1 - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep := latticeWeight_rpow_neg_two_thirds_succ_le (m + 1) (by omega)
          have hcast : latticeWeight ((m + 2 : ℕ) : ℤ) = latticeWeight ((m + 1 + 1 : ℕ) : ℤ) := rfl
          rw [hcast]
          have heq1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          have heq2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
          rw [heq1] at ih hstep
          rw [heq2] at hstep ⊢
          linarith
      have hNpos : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      have heq : ∑ k ∈ Finset.range N, latticeWeight ((k + 1 + 1 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) =
          ∑ k ∈ Finset.range N, latticeWeight ((k + 2 : ℕ) : ℤ) ^ (-(2 / 3 : ℝ)) := rfl
      rw [heq]
      linarith
  rw [tsum_int_of_even hf (fun m => by rw [latticeWeight_neg])]
  have hz : latticeWeight 0 ^ (-(2 / 3 : ℝ)) = 1 := by
    unfold latticeWeight; norm_num
  rw [hz]
  linarith

/-- Elementary squared upper bound for `∑_{n ∈ ℤ³} ‖λ_n(ζ, b)⁻¹‖²` (frame- and `ξ`-independent). -/
def elemFaddeevLatticeSumSq3D (k L : ℝ) : ℝ :=
  196 * (L / (2 * Real.pi)) ^ 4 * 729 +
    16 * (L / (2 * Real.pi)) ^ 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1)

/-- Elementary upper bound `C₀(k, L)` for `(∑_{n ∈ ℤ³} ‖λ_n(ζ, b)⁻¹‖²)^(1/2)`. -/
def elemFaddeevLatticeConst3D (k L : ℝ) : ℝ :=
  Real.sqrt (elemFaddeevLatticeSumSq3D k L)

theorem elemFaddeevLatticeSumSq3D_nonneg (k L : ℝ) : 0 ≤ elemFaddeevLatticeSumSq3D k L := by
  have := Real.pi_pos; unfold elemFaddeevLatticeSumSq3D; positivity

theorem elemFaddeevLatticeConst3D_nonneg (k L : ℝ) : 0 ≤ elemFaddeevLatticeConst3D k L :=
  Real.sqrt_nonneg _

/-- **Explicit uniform lattice-sum bound for the frame-general Faddeev symbol (3D):**
eliminates the existential `C₀` from `exists_tsum_sq_norm_inv_faddeevEigG_le` with a closed form
depending only on `(k, L)` (zero dependence on `b` or `ξ`). -/
theorem tsum_sq_norm_inv_faddeevEigG_le_elem (k : ℝ) {L : ℝ} (hL : 0 < L)
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) (hc1 : 1 ≤ c) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    Summable (fun n : Fin 3 → ℤ => ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2) ∧
      ∑' n : Fin 3 → ℤ, ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2 ≤ elemFaddeevLatticeConst3D k L ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set w : ℤ → ℝ := fun m => latticeWeight m ^ (-(2 / 3 : ℝ))
  set v : ℤ → ℝ := fun m => (latticeWeight m)⁻¹
  have hw0 : ∀ m, 0 ≤ w m := fun m => by have := latticeWeight_pos m; positivity
  have hv0 : ∀ m, 0 ≤ v m := fun m => by have := latticeWeight_pos m; positivity
  have hw : Summable w := summable_latticeWeight_rpow_neg (by norm_num)
  have hv : Summable v := summable_latticeWeight_inv
  obtain ⟨hW, hWeq⟩ := summable_prod3_and_tsum hw0 hw0 hw0 hw hw hw
  obtain ⟨β, him, hcβ⟩ := hadm.im_eq
  have hβ1 : 1 ≤ |β| := hc1.trans hcβ
  have hβ : β ≠ 0 := by intro h0; rw [h0, abs_zero] at hβ1; linarith
  have hβ2 : 1 ≤ β ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  set t : ℝ := 2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨hB, hBle⟩ := summable_boxIndicator_and_tsum_le ht0
  obtain ⟨hV, hVeq⟩ := summable_prod3_and_tsum (boxIndicator_nonneg t) (boxIndicator_nonneg t)
    hv0 hB hB hv
  have hbound := inv_normSq_faddeevEigG_le hζ him hβ hL
  have hRHS : Summable fun n : Fin 3 → ℤ =>
      196 * (L / (2 * Real.pi)) ^ 4 * (w (n 0) * w (n 1) * w (n 2)) +
        2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
          (boxIndicator t (n 0) * boxIndicator t (n 1) * v (n 2)) :=
    (hW.mul_left _).add (hV.mul_left _)
  have heq : (fun n : Fin 3 → ℤ => ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2) =
      fun n => (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ := by
    funext n; rw [norm_inv, inv_pow]
  rw [heq]
  have hsum : Summable fun n : Fin 3 → ℤ => (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound hRHS
  refine ⟨hsum, ?_⟩
  rw [elemFaddeevLatticeConst3D, Real.sq_sqrt (elemFaddeevLatticeSumSq3D_nonneg k L)]
  refine (Summable.tsum_le_tsum hbound hsum hRHS).trans ?_
  rw [Summable.tsum_add (hW.mul_left _) (hV.mul_left _), tsum_mul_left, tsum_mul_left, hWeq, hVeq]
  have hw_le : ∑' m, w m ≤ 9 := tsum_latticeWeight_rpow_neg_two_thirds_le
  have hw_nn : 0 ≤ ∑' m, w m := tsum_nonneg hw0
  have hv_le : ∑' m, v m ≤ 4 := tsum_latticeWeight_inv_le
  have hv_nn : 0 ≤ ∑' m, v m := tsum_nonneg hv0
  have hBs : 0 ≤ ∑' m, boxIndicator t m := tsum_nonneg (boxIndicator_nonneg t)
  have hterm1 : 196 * (L / (2 * Real.pi)) ^ 4 * ((∑' m, w m) * (∑' m, w m) * ∑' m, w m) ≤
      196 * (L / (2 * Real.pi)) ^ 4 * 729 := by
    have hcube : (∑' m, w m) * (∑' m, w m) * ∑' m, w m ≤ 729 := by
      have hsq : (∑' m, w m) * ∑' m, w m ≤ 81 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_left hcube (by positivity)
  have hb2 : (∑' m, boxIndicator t m) * ∑' m, boxIndicator t m ≤ 2 * (4 * t ^ 2 + 1) := by
    have := mul_le_mul hBle hBle hBs (by linarith)
    nlinarith [sq_nonneg (2 * t - 1)]
  have ht2 : t ^ 2 = 4 * L ^ 2 * (β ^ 2 + k ^ 2) / Real.pi ^ 2 := by
    rw [ht, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hkey : 2 * (4 * t ^ 2 + 1) / β ^ 2 ≤ 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) := by
    rw [div_le_iff₀ (by positivity), ht2]
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    have hL2 : 0 ≤ L ^ 2 / Real.pi ^ 2 := by positivity
    have e1 : 2 * (4 * (4 * L ^ 2 * (β ^ 2 + k ^ 2) / Real.pi ^ 2) + 1) =
        2 * (16 * (L ^ 2 / Real.pi ^ 2) * (β ^ 2 + k ^ 2) + 1) := by ring
    have e2 : 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) * β ^ 2 =
        2 * (16 * (L ^ 2 / Real.pi ^ 2) * (β ^ 2 + k ^ 2 * β ^ 2) + β ^ 2) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hβ2 hk2, mul_nonneg hL2 hk2]
  have hterm2 : 2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
        ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) * ∑' m, v m) ≤
      16 * (L / (2 * Real.pi)) ^ 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) := by
    calc 2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
          ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) * ∑' m, v m)
        = 2 * (L / (2 * Real.pi)) ^ 2 *
            ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) / β ^ 2) * ∑' m, v m := by ring
      _ ≤ 2 * (L / (2 * Real.pi)) ^ 2 *
            (2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1)) * 4 := by
          gcongr
          exact (div_le_div_of_nonneg_right hb2 (by positivity)).trans hkey
      _ = 16 * (L / (2 * Real.pi)) ^ 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) := by ring
  unfold elemFaddeevLatticeSumSq3D
  linarith

end LatticeBounds

/-! ### Section 2: frame-independent torus `L²` norm & truncation tail bounds -/

section TorusNorm

private theorem l2Norm_sq_indicator_torusContrastL2_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {S : Set R3} (hS : MeasurableSet S) :
    l2Norm (((torusToBox b L) ⁻¹' S).indicator (torusContrastL2 k X η b L)) ^ 2 ≤
      k ^ 4 * L ^ (-3 : ℝ) * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 := by
  have hQ := memLp_torusContrastL2 k hX η b hL
  have hpre : MeasurableSet ((torusToBox b L) ⁻¹' S) := hS.preimage (measurable_torusToBox b L)
  have hQs : MemLp (((torusToBox b L) ⁻¹' S).indicator (torusContrastL2 k X η b L)) 2
      torusMeasure3 := hQ.indicator hpre.nullMeasurableSet
  rw [l2Norm_sq_eq hQs]
  let g : R3 → ℝ := (X ∩ S).indicator (fun x => k ^ 4 * ‖(η : R3 → ℂ) x‖ ^ 2)
  have hηsq : Integrable (fun x : R3 => ‖(η : R3 → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp η).integrable_norm_pow two_ne_zero
  have hg_int : Integrable g volume :=
    (hηsq.const_mul (k ^ 4)).indicator (hX.inter hS)
  have hpt : ∀ τ : UnitAddTorus (Fin 3),
      ‖((torusToBox b L) ⁻¹' S).indicator (torusContrastL2 k X η b L) τ‖ ^ 2 =
        g (torusToBox b L τ) := by
    intro τ
    by_cases hτS : torusToBox b L τ ∈ S
    · have hτE : τ ∈ (torusToBox b L) ⁻¹' S := hτS
      rw [Set.indicator_of_mem hτE, torusContrastL2, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, show (k ^ 2) ^ 2 = k ^ 4 by ring]
      by_cases hτX : torusToBox b L τ ∈ X
      · have hτXS : torusToBox b L τ ∈ X ∩ S := ⟨hτX, hτS⟩
        simp only [g, Set.indicator_of_mem hτX, Set.indicator_of_mem hτXS]
      · simp [g, Set.indicator_of_notMem hτX,
          Set.indicator_of_notMem (fun h : _ ∈ X ∩ S => hτX h.1)]
    · rw [Set.indicator_of_notMem (by simpa using hτS), norm_zero, zero_pow two_ne_zero]
      simp [g, Set.indicator_of_notMem (fun h : _ ∈ X ∩ S => hτS h.2)]
  have hg_map_meas : AEStronglyMeasurable g (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]
    exact hg_int.aestronglyMeasurable.restrict.smul_measure (ENNReal.ofReal ((L ^ 3)⁻¹))
  have hmap : ∫ τ, g (torusToBox b L τ) ∂torusMeasure3 =
      ∫ x, g x ∂Measure.map (torusToBox b L) torusMeasure3 :=
    (integral_map (measurable_torusToBox b L).aemeasurable hg_map_meas).symm
  simp_rw [hpt]
  rw [hmap, map_torusToBox_eq b hL, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  have hbox : ∫ x in boxSet b L, g x ≤ ∫ x, g x :=
    setIntegral_le_integral hg_int (Eventually.of_forall fun x => by
      by_cases hx : x ∈ X ∩ S
      · rw [show g x = k ^ 4 * ‖(η : R3 → ℂ) x‖ ^ 2 from Set.indicator_of_mem hx _]; positivity
      · rw [show g x = 0 from Set.indicator_of_notMem hx _]; exact le_rfl)
  have hfull : ∫ x, g x = k ^ 4 * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 := by
    rw [integral_indicator (hX.inter hS), integral_const_mul]
  have hLpow : (L ^ 3)⁻¹ = L ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
  calc (L ^ 3)⁻¹ * ∫ x in boxSet b L, g x
      ≤ (L ^ 3)⁻¹ * (k ^ 4 * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2) := by
        rw [← hfull]; exact mul_le_mul_of_nonneg_left hbox (by positivity)
    _ = k ^ 4 * L ^ (-3 : ℝ) * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 := by
        rw [hLpow]; ring

/-- **Frame-independent torus `L²` norm bound:**
`l2Norm (torusContrastL2 k X η b L) ≤ k² L^(-3/2) ‖η‖_{L²(ℝ³)}`. -/
theorem l2Norm_torusContrastL2_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    l2Norm (torusContrastL2 k X η b L) ≤ k ^ 2 * L ^ (-(3 / 2 : ℝ)) * ‖η‖ := by
  have h1 := l2Norm_sq_indicator_torusContrastL2_le k hX η b hL MeasurableSet.univ
  have hpre : (torusToBox b L) ⁻¹' (Set.univ : Set R3) = Set.univ := rfl
  rw [hpre, Set.indicator_univ, Set.inter_univ] at h1
  have hηsq : Integrable (fun x : R3 => ‖(η : R3 → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp η).integrable_norm_pow two_ne_zero
  have hint_le : ∫ x in X, ‖(η : R3 → ℂ) x‖ ^ 2 ≤ ∫ x : R3, ‖(η : R3 → ℂ) x‖ ^ 2 :=
    setIntegral_le_integral hηsq (Eventually.of_forall fun _ => by positivity)
  have hnorm_sq : ∫ x : R3, ‖(η : R3 → ℂ) x‖ ^ 2 = ‖η‖ ^ 2 := by
    have h := (Lp.memLp η).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hn : ‖η‖ = (eLpNorm (η : R3 → ℂ) 2 volume).toReal := rfl
    rw [hn, h, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    have h2 : (∫ x : R3, ‖(η : R3 → ℂ) x‖ ^ (2 : ℝ)) = ∫ x : R3, ‖(η : R3 → ℂ) x‖ ^ 2 := by
      congr 1; ext x; exact Real.rpow_two _
    rw [show (ENNReal.toReal 2) = (2 : ℝ) by norm_num, h2, ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hsq : l2Norm (torusContrastL2 k X η b L) ^ 2 ≤ (k ^ 2 * L ^ (-(3 / 2 : ℝ)) * ‖η‖) ^ 2 := by
    calc l2Norm (torusContrastL2 k X η b L) ^ 2
        ≤ k ^ 4 * L ^ (-3 : ℝ) * ∫ x in X, ‖(η : R3 → ℂ) x‖ ^ 2 := h1
      _ ≤ k ^ 4 * L ^ (-3 : ℝ) * ‖η‖ ^ 2 := by
          rw [← hnorm_sq]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (k ^ 2 * L ^ (-(3 / 2 : ℝ)) * ‖η‖) ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le]
          rw [show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -3 by norm_num,
            show (k ^ 2) ^ 2 = k ^ 4 by ring]
  exact (pow_le_pow_iff_left₀ (l2Norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Torus truncation tail bound** pushed back to `X ∩ {x | B < ‖η x‖}`. -/
theorem l2Norm_torusTail_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (B : ℝ) :
    l2Norm (((torusToBox b L) ⁻¹' {x : R3 | B < ‖(η : R3 → ℂ) x‖}).indicator
        (torusContrastL2 k X η b L)) ^ 2 ≤
      k ^ 4 * L ^ (-3 : ℝ) * ∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 :=
  by
  have hSm : MeasurableSet {x : R3 | B < ‖(η : R3 → ℂ) x‖} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable η).measurable.norm
  exact l2Norm_sq_indicator_torusContrastL2_le k hX η b hL hSm

end TorusNorm

/-! ### Section 3: explicit elementary `L²` CGO remainder & Fourier rate -/

section ExplicitL2CGO

/-- Elementary upper bound `k² L^(-3/2) M₂` on `l2Norm (torusContrastL2 k X η b L)`. -/
def elemL2TorusNormBound (k L M₂ : ℝ) : ℝ := k ^ 2 * L ^ (-(3 / 2 : ℝ)) * M₂

/-- Elementary `ℓ¹` / a.e. `L^∞` bound `K₁(k, L, M₂)` on the `L²` CGO remainder. -/
def elemL2CgoK1 (k L M₂ : ℝ) : ℝ :=
  2 * (1 + elemFaddeevLatticeConst3D k L * elemL2TorusNormBound k L M₂) *
    (elemFaddeevLatticeConst3D k L * elemL2TorusNormBound k L M₂)

/-- Elementary `L²` decay factor `K₂(k, L, M₂)` of the `L²` CGO remainder. -/
def elemL2CgoK2 (k L M₂ : ℝ) : ℝ :=
  elemL2TorusNormBound k L M₂ * (1 + elemL2CgoK1 k L M₂)

/-- **Elementary `O(s⁻¹)` rate constant** (independent of `ξ`, `b`, and `η` beyond `‖η‖₂ ≤ M₂`). -/
def elemL2CgoRateConst3D (k L M₂ : ℝ) : ℝ :=
  L ^ (5 / 2 : ℝ) * M₂ * elemL2CgoK2 k L M₂ / (2 * Real.pi)

/-- Elementary `L²` truncation tail target `ε_tail(k, L, M₂)` ensuring `C₀² q ‖Q_s‖₂ ≤ 1/4`. -/
def elemL2CgoTailTarget (k L M₂ : ℝ) : ℝ :=
  L ^ (3 / 2 : ℝ) /
    (4 * k ^ 2 * (elemFaddeevLatticeConst3D k L ^ 2 * elemL2TorusNormBound k L M₂ + 1))

/-- **Elementary asymptotic threshold `c₀(k, L, M₂, B)`** (independent of `ξ` and `b`). -/
def elemL2CgoThreshold3D (k L M₂ B : ℝ) : ℝ :=
  max 1 (L / (2 * Real.pi) *
    (4 * (elemFaddeevLatticeConst3D k L * elemL2TorusNormBound k L M₂ + 1) * (k ^ 2 * B + 1)))

theorem elemL2TorusNormBound_nonneg (k : ℝ) {L M₂ : ℝ} (hL : 0 < L) (hM₂ : 0 ≤ M₂) :
    0 ≤ elemL2TorusNormBound k L M₂ := by
  unfold elemL2TorusNormBound; positivity

theorem elemL2CgoK1_nonneg (k : ℝ) {L M₂ : ℝ} (hL : 0 < L) (hM₂ : 0 ≤ M₂) :
    0 ≤ elemL2CgoK1 k L M₂ := by
  have := elemFaddeevLatticeConst3D_nonneg k L
  have := elemL2TorusNormBound_nonneg k hL hM₂
  unfold elemL2CgoK1; positivity

theorem elemL2CgoK2_nonneg (k : ℝ) {L M₂ : ℝ} (hL : 0 < L) (hM₂ : 0 ≤ M₂) :
    0 ≤ elemL2CgoK2 k L M₂ := by
  have := elemL2TorusNormBound_nonneg k hL hM₂
  have := elemL2CgoK1_nonneg k hL hM₂
  unfold elemL2CgoK2; positivity

theorem elemL2CgoRateConst3D_nonneg (k : ℝ) {L M₂ : ℝ} (hL : 0 < L) (hM₂ : 0 ≤ M₂) :
    0 ≤ elemL2CgoRateConst3D k L M₂ := by
  have := Real.pi_pos
  have := elemL2CgoK2_nonneg k hL hM₂
  unfold elemL2CgoRateConst3D; positivity

theorem elemL2CgoTailTarget_pos {k L M₂ : ℝ} (hk : 0 < k) (hL : 0 < L) (hM₂ : 0 ≤ M₂) :
    0 < elemL2CgoTailTarget k L M₂ := by
  have := elemFaddeevLatticeConst3D_nonneg k L
  have := elemL2TorusNormBound_nonneg k hL hM₂
  unfold elemL2CgoTailTarget; positivity

theorem one_le_elemL2CgoThreshold3D (k L M₂ B : ℝ) : 1 ≤ elemL2CgoThreshold3D k L M₂ B :=
  le_max_left _ _

/-- **Explicit elementary bounds on `cgoRemainderL2` (3D):**
zero existential `c₀`, `K₁`, `K₂`, and zero frame dependence. -/
theorem norm_cgoRemainderL2_le_elem {k L M₂ B : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) (η : Lp ℂ 2 (volume : Measure R3)) (hη : ‖η‖ ≤ M₂)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) (hB : 0 ≤ B)
    (htail : ∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget k L M₂ ^ 2)
    (ζ : ComplexVec3) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    (hc : elemL2CgoThreshold3D k L M₂ B ≤ c) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    (∀ᵐ τ ∂torusMeasure3,
      ‖(cgoRemainderL2 k hX η ζ b h hL : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤ elemL2CgoK1 k L M₂) ∧
    ‖cgoRemainderL2 k hX η ζ b h hL‖ ≤ elemL2CgoK2 k L M₂ * (L / (2 * Real.pi * c)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM₂ : 0 ≤ M₂ := (norm_nonneg η).trans hη
  have hc1 : 1 ≤ c := (one_le_elemL2CgoThreshold3D k L M₂ B).trans hc
  set Q := torusContrastL2 k X η b L with hQdef
  have hQ := memLp_torusContrastL2 k hX η b hL
  set g := torusSourceL2 k hX η b hL with hgdef
  have hg : ‖g‖ = l2Norm Q := norm_torusSourceL2 k hX η b hL
  set C₀ := elemFaddeevLatticeConst3D k L with hC₀def
  have hC₀0 : 0 ≤ C₀ := elemFaddeevLatticeConst3D_nonneg k L
  set qbd := elemL2TorusNormBound k L M₂ with hqbddef
  have hqbd0 : 0 ≤ qbd := elemL2TorusNormBound_nonneg k hL hM₂
  have hq_le : l2Norm Q ≤ qbd :=
    (l2Norm_torusContrastL2_le k hX η b hL).trans
      (mul_le_mul_of_nonneg_left hη (by positivity))
  have hq0 : 0 ≤ l2Norm Q := l2Norm_nonneg Q
  obtain ⟨hm, hmC⟩ := tsum_sq_norm_inv_faddeevEigG_le_elem k hL ζ b h hc1 hζ
  set m : (Fin 3 → ℤ) → ℂ := fun n => (faddeevEigG ζ b L n)⁻¹
  set δ : ℝ := L / (2 * Real.pi * c)
  have hδ0 : 0 ≤ δ := resolventBound_nonneg h hL
  have hmδ : ∀ n, ‖m n‖ ≤ δ := norm_inv_faddeevEigG_le h hL
  -- Split `Q = Qb + Qs` using the threshold `B` in `ℝ³`
  set S : Set R3 := {x : R3 | B < ‖(η : R3 → ℂ) x‖}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable η).measurable.norm
  set E : Set (UnitAddTorus (Fin 3)) := (torusToBox b L) ⁻¹' S
  have hE : MeasurableSet E := hS.preimage (measurable_torusToBox b L)
  set Qb : UnitAddTorus (Fin 3) → ℂ := Eᶜ.indicator Q
  set Qs : UnitAddTorus (Fin 3) → ℂ := E.indicator Q
  have hQb : MemLp Qb 2 torusMeasure3 := hQ.indicator hE.compl.nullMeasurableSet
  have hQs : MemLp Qs 2 torusMeasure3 := hQ.indicator hE.nullMeasurableSet
  have hsum : ∀ τ, Q τ = Qb τ + Qs τ := fun τ =>
    (congrFun (Set.indicator_compl_add_self E Q) τ).symm
  have hQbB : ∀ᵐ τ ∂torusMeasure3, ‖Qb τ‖ ≤ k ^ 2 * B := Eventually.of_forall fun τ => by
    by_cases hτ : τ ∈ Eᶜ
    · rw [show Qb τ = Q τ from Set.indicator_of_mem hτ Q, hQdef, torusContrastL2,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
      have hle : ‖(η : R3 → ℂ) (torusToBox b L τ)‖ ≤ B := by
        have : ¬ B < ‖(η : R3 → ℂ) (torusToBox b L τ)‖ := hτ
        linarith
      by_cases hτX : torusToBox b L τ ∈ X
      · rw [Set.indicator_of_mem hτX]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg k)
      · rw [Set.indicator_of_notMem hτX, norm_zero, mul_zero]; positivity
    · rw [show Qb τ = 0 from Set.indicator_of_notMem hτ Q, norm_zero]; positivity
  -- Bound `l2Norm Qs` from `htail`
  have hQs_sq : l2Norm Qs ^ 2 ≤ (1 / (4 * (C₀ ^ 2 * qbd + 1))) ^ 2 := by
    have h1 := (l2Norm_torusTail_le k hX η b hL B).trans
      (mul_le_mul_of_nonneg_left htail (by positivity))
    refine h1.trans_eq ?_
    unfold elemL2CgoTailTarget
    have hprod : L ^ (-3 : ℝ) * (L ^ (3 / 2 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
      norm_num
    rw [div_pow, mul_pow, mul_pow, show (k ^ 2) ^ 2 = k ^ 4 by ring]
    change k ^ 4 * L ^ (-3 : ℝ) *
        ((L ^ (3 / 2 : ℝ)) ^ 2 / (4 ^ 2 * k ^ 4 * (C₀ ^ 2 * qbd + 1) ^ 2)) =
      (1 / (4 * (C₀ ^ 2 * qbd + 1))) ^ 2
    rw [show k ^ 4 * L ^ (-3 : ℝ) *
        ((L ^ (3 / 2 : ℝ)) ^ 2 / (4 ^ 2 * k ^ 4 * (C₀ ^ 2 * qbd + 1) ^ 2)) =
      (L ^ (-3 : ℝ) * (L ^ (3 / 2 : ℝ)) ^ 2) *
        (k ^ 4 / (k ^ 4 * (4 * (C₀ ^ 2 * qbd + 1)) ^ 2)) by ring]
    rw [hprod, one_mul, one_div, inv_pow]
    field_simp [hk.ne']
  have hQs_le : l2Norm Qs ≤ 1 / (4 * (C₀ ^ 2 * qbd + 1)) :=
    (pow_le_pow_iff_left₀ (l2Norm_nonneg Qs) (by positivity) two_ne_zero).mp hQs_sq
  -- Bound `δ` from `hc`
  have hδ_le : δ ≤ 1 / (4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1)) := by
    have hc' : L / (2 * Real.pi) * (4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1)) ≤ c :=
      (le_max_right _ _).trans hc
    have hpos : 0 < 4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1) := by positivity
    refine resolventBound_le hL (by positivity) ?_
    rw [show L / (2 * Real.pi * (1 / (4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1)))) =
      L / (2 * Real.pi) * (4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1)) by field_simp]
    exact hc'
  -- Two-step contraction `‖T²‖ ≤ 1/2`
  set T := iterL1 Q hQ m hm hmC hC₀0
  have hT2 : ∀ a, ‖T (T a)‖ ≤ (1 / 2) * ‖a‖ := fun a => by
    refine (norm_iterL1_iterL1_le Q hQ m hm hmC hC₀0 hQb hQs hsum (by positivity) hQbB hδ0
      hmδ a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
    have e1 : C₀ * l2Norm Q * (C₀ * l2Norm Qs) ≤ 1 / 4 := by
      have ha : 0 < C₀ ^ 2 * qbd + 1 := by positivity
      have hqs0 : 0 ≤ l2Norm Qs := l2Norm_nonneg Qs
      calc C₀ * l2Norm Q * (C₀ * l2Norm Qs)
          = C₀ ^ 2 * l2Norm Q * l2Norm Qs := by ring
        _ ≤ C₀ ^ 2 * qbd * (1 / (4 * (C₀ ^ 2 * qbd + 1))) := by gcongr
        _ ≤ 1 / 4 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have e2 : C₀ * l2Norm Q * (k ^ 2 * B * δ) ≤ 1 / 4 := by
      have ha : 0 < C₀ * qbd + 1 := by positivity
      have hb : 0 < k ^ 2 * B + 1 := by positivity
      calc C₀ * l2Norm Q * (k ^ 2 * B * δ)
          ≤ C₀ * qbd * (k ^ 2 * B * (1 / (4 * (C₀ * qbd + 1) * (k ^ 2 * B + 1)))) := by gcongr
        _ = (C₀ * qbd / (C₀ * qbd + 1)) * (k ^ 2 * B / (k ^ 2 * B + 1)) / 4 := by
            field_simp
        _ ≤ 1 * 1 / 4 := by
            have i1 : C₀ * qbd / (C₀ * qbd + 1) ≤ 1 := by
              rw [div_le_one ha]; linarith
            have i2 : k ^ 2 * B / (k ^ 2 * B + 1) ≤ 1 := by
              rw [div_le_one hb]; linarith
            gcongr
        _ = 1 / 4 := by ring
    linarith
  -- Construct and uniquely identify the fixed point `r`
  have hnormT2 : ‖T ^ 2‖ < 1 := by
    have : ‖T ^ 2‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => by
      rw [pow_two]; exact hT2 a
    linarith
  have hu2 : IsUnit (1 - T ^ 2) := (Units.oneSub (T ^ 2) hnormT2).isUnit
  have hcomm : Commute (1 - T) (1 + T) :=
    (Commute.one_right (1 - T)).add_right ((Commute.one_left T).sub_left (Commute.refl T))
  have hfac : (1 - T) * (1 + T) = 1 - T ^ 2 := by
    rw [sub_mul, one_mul, mul_add, mul_one, pow_two]; abel
  obtain ⟨U, hU⟩ := ((hcomm.isUnit_mul_iff).mp (hfac ▸ hu2)).1
  set y : l1Z3 := diagL2ToL1 m hm hmC hC₀0 ((mFourierBasis (d := Fin 3)).repr g)
  set r : l1Z3 := (↑U⁻¹ : l1Z3 →L[ℂ] l1Z3) y
  have hrfix : r = y + T r := by
    have h1 : r - T r = y := by
      change ((1 - T) * ↑U⁻¹) y = y
      rw [← hU, Units.mul_inv]; rfl
    rw [← h1]; abel
  have hrc : ∀ n, r n = m n * (mFourierBasis (d := Fin 3)).repr (g + potMulL1 Q hQ r) n := by
    intro n
    rw [congrArg (fun a : l1Z3 => a n) hrfix]
    change m n * _ + m n * _ = m n * _
    rw [map_add, ← mul_add]; rfl
  have hreq : synthL1 r = faddeevTorusOpG ζ b h hL (g + potMulL1 Q hQ r) :=
    (synthL1_eq_faddeevTorusOpG_iff h hL _ r).mpr hrc
  have huniq : ∀ r' : l1Z3, synthL1 r' = faddeevTorusOpG ζ b h hL (g + potMulL1 Q hQ r') →
      r' = r := by
    intro r' hr'
    have hr'c := (synthL1_eq_faddeevTorusOpG_iff h hL _ r').mp hr'
    have hd : r' - r = 0 + T (r' - r) := by
      ext n
      rw [zero_add, iterL1_apply]
      change r' n - r n = m n * (mFourierBasis (d := Fin 3)).repr (potMulL1 Q hQ (r' - r)) n
      rw [hr'c n, hrc n, map_sub, map_add, map_add, map_sub]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply]
      ring
    have h0 := norm_le_of_fixedPoint Q hQ m hm hmC hC₀0 hT2 hd
    rw [norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hdef : cgoRemainderL2 k hX η ζ b h hL = synthL1 r := by
    classical
    have H : ∃ r' : l1Z3, synthL1 r' = faddeevTorusOpG ζ b h hL (g + potMulL1 Q hQ r') := ⟨r, hreq⟩
    have hch : H.choose = r := huniq _ H.choose_spec
    simp only [cgoRemainderL2, ← hgdef, ← hQdef, H, ↓reduceDIte, hch]
  have hr1 : ‖r‖ ≤ elemL2CgoK1 k L M₂ := by
    have hbase := norm_le_of_fixedPoint Q hQ m hm hmC hC₀0 hT2 hrfix
    have hy_le : ‖y‖ ≤ C₀ * l2Norm Q := by
      rw [← hg]
      exact (norm_diagL2ToL1_le m hm hmC hC₀0 _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    calc ‖r‖ ≤ 2 * (1 + C₀ * l2Norm Q) * (C₀ * l2Norm Q) :=
          hbase.trans (mul_le_mul_of_nonneg_left hy_le (by positivity))
      _ ≤ elemL2CgoK1 k L M₂ := by unfold elemL2CgoK1; gcongr
  have hr2 : ‖l1ToL2 r‖ ≤ elemL2CgoK2 k L M₂ * δ := by
    have h1 : ‖l1ToL2 y‖ ≤ δ * l2Norm Q := by
      have := norm_l1ToL2_diag_le m hm hmC hC₀0 hδ0 hmδ ((mFourierBasis (d := Fin 3)).repr g)
      rwa [LinearIsometryEquiv.norm_map, hg] at this
    have h2 := norm_l1ToL2_iterL1_le Q hQ m hm hmC hC₀0 hδ0 hmδ r
    calc ‖l1ToL2 r‖ = ‖l1ToL2 y + l1ToL2 (T r)‖ := by rw [← map_add, ← hrfix]
      _ ≤ ‖l1ToL2 y‖ + ‖l1ToL2 (T r)‖ := norm_add_le _ _
      _ ≤ δ * l2Norm Q + δ * (l2Norm Q * ‖r‖) := add_le_add h1 h2
      _ = l2Norm Q * (1 + ‖r‖) * δ := by ring
      _ ≤ elemL2CgoK2 k L M₂ * δ := by unfold elemL2CgoK2; gcongr
  rw [hdef]
  exact ⟨(ae_norm_synthL1_le r).mono fun _ hτ => hτ.trans hr1, by rw [norm_synthL1]; exact hr2⟩

/-- **EXPLICIT `L²` FOURIER RATE FOR `cgoScatteringTransformL2` (3D):**
eliminates both existential constants (`∃ c₀ C`) and all `ξ`/frame dependence from
`exists_norm_cgoScatteringTransformL2_sub_fourier_le`. -/
theorem norm_cgoScatteringTransformL2_sub_fourier_le_elem {k R L M₂ B : ℝ} {X : Set R3}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (η : Lp ℂ 2 (volume : Measure R3)) (hη : ‖η‖ ≤ M₂) (hB : 0 ≤ B)
    (htail : ∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget k L M₂ ^ 2)
    (ξ : R3) {s : ℝ} (hs : elemL2CgoThreshold3D k L M₂ B ≤ s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
        𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      elemL2CgoRateConst3D k L M₂ / s := by
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg η).trans hη
  have hs1 : 1 ≤ s := (one_le_elemL2CgoThreshold3D k L M₂ B).trans hs
  have hs0 : 0 < s := by linarith
  obtain ⟨-, hr2⟩ := norm_cgoRemainderL2_le_elem hk hX η hη (cgoFrame ξ) hL hB htail
    (cgoVec2 ξ k s) (admissible_cgoVec2 ξ k hs0) hs (cdot_cgoVec2_self ξ k s)
  have hbound := norm_torusPairing_sub_fourier_le hX hXsub k η ξ s hRL hL
    (cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs0) hL) 0
    le_rfl (by
      filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ h0
      rw [h0, Pi.zero_apply, norm_zero])
  rw [cgoScatteringTransformL2_eq_pairing hX hR hk.ne' η ξ hs0 hL hRL]
  refine hbound.trans ?_
  rw [norm_zero, add_zero, zero_mul, add_zero]
  have hq1 : l2Norm (torusContrastL2 1 X η (cgoFrame ξ) L) ≤ L ^ (-(3 / 2 : ℝ)) * M₂ := by
    have h := l2Norm_torusContrastL2_le 1 hX η (cgoFrame ξ) hL
    simp only [one_pow, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hη (by positivity))
  have hLpow : L ^ 3 * L ^ (-(3 / 2 : ℝ)) * L = L ^ (5 / 2 : ℝ) := by
    calc L ^ 3 * L ^ (-(3 / 2 : ℝ)) * L
        = L ^ (3 : ℝ) * L ^ (-(3 / 2 : ℝ)) * L ^ (1 : ℝ) := by
            rw [Real.rpow_one]; congr 2; exact_mod_cast (Real.rpow_natCast L 3).symm
      _ = L ^ (3 + -(3 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      _ = L ^ (5 / 2 : ℝ) := by norm_num
  calc L ^ 3 * l2Norm (torusContrastL2 1 X η (cgoFrame ξ) L) *
        ‖cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs0) hL‖
      ≤ L ^ 3 * (L ^ (-(3 / 2 : ℝ)) * M₂) *
          (elemL2CgoK2 k L M₂ * (L / (2 * Real.pi * s))) := by
        gcongr
    _ = (L ^ 3 * L ^ (-(3 / 2 : ℝ)) * L) * M₂ * elemL2CgoK2 k L M₂ / (2 * Real.pi) / s := by ring
    _ = elemL2CgoRateConst3D k L M₂ / s := by rw [hLpow]; rfl

end ExplicitL2CGO

/-! ### Section 4: tail-free elementary closed forms for unbounded `L^p` (`2 < p < ∞`) and `L^∞` -/

section TailFree

/-- Elementary truncation cutoff `B(k, L, M₂, M_p, p)` discharging the `L²` tail via Chebyshev
for any unbounded contrast `η ∈ L^p(X)` with `2 < p < ∞`. -/
def elemLpCutoff3D (k L M₂ M_p p : ℝ) : ℝ :=
  max 1 ((M_p ^ p / elemL2CgoTailTarget k L M₂ ^ 2) ^ (1 / (p - 2)))

theorem elemLpCutoff3D_pos (k L M₂ M_p p : ℝ) : 0 < elemLpCutoff3D k L M₂ M_p p :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- **Tail-free explicit `L^p` (`2 < p < ∞`) CGO Fourier rate (3D):**
for unbounded `η ∈ L²(ℝ³) ∩ L^p(X)` with `‖η‖₂ ≤ M₂` and `∫_X ‖η‖^p ≤ M_p^p`, both threshold and
rate constant are 100% elementary and independent of `ξ`, `b`, and `η`. -/
theorem norm_cgoScatteringTransformL2_sub_fourier_le_elem_Lp {k R L M₂ M_p p : ℝ} {X : Set R3}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hp : 2 < p) (hMp : 0 ≤ M_p) (η : Lp ℂ 2 (volume : Measure R3))
    (hη : ‖η‖ ≤ M₂) (hintp : IntegrableOn (fun x : R3 => ‖(η : R3 → ℂ) x‖ ^ p) X volume)
    (hLp : ∫ x in X, ‖(η : R3 → ℂ) x‖ ^ p ≤ M_p ^ p) (ξ : R3) {s : ℝ}
    (hs : elemL2CgoThreshold3D k L M₂ (elemLpCutoff3D k L M₂ M_p p) ≤ s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
        𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      elemL2CgoRateConst3D k L M₂ / s := by
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg η).trans hη
  set B := elemLpCutoff3D k L M₂ M_p p
  have hB : 0 < B := elemLpCutoff3D_pos k L M₂ M_p p
  set T := elemL2CgoTailTarget k L M₂
  have hT : 0 < T := elemL2CgoTailTarget_pos hk hL hM₂
  have hp2 : 0 < p - 2 := by linarith
  set S : Set R3 := {x : R3 | B < ‖(η : R3 → ℂ) x‖}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable η).measurable.norm
  have hηsq : IntegrableOn (fun x : R3 => ‖(η : R3 → ℂ) x‖ ^ 2) (X ∩ S) volume :=
    ((Lp.memLp η).integrable_norm_pow two_ne_zero).integrableOn
  have hcheb : B ^ (p - 2) * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 ≤ M_p ^ p := by
    calc B ^ (p - 2) * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2
        = ∫ x in X ∩ S, B ^ (p - 2) * ‖(η : R3 → ℂ) x‖ ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ p := by
          refine setIntegral_mono_on (hηsq.const_mul _) (hintp.mono_set Set.inter_subset_left)
            (hX.inter hS) fun x hx => ?_
          have hBx : B < ‖(η : R3 → ℂ) x‖ := hx.2
          have h0 : 0 < ‖(η : R3 → ℂ) x‖ := hB.trans hBx
          calc B ^ (p - 2) * ‖(η : R3 → ℂ) x‖ ^ 2
              ≤ ‖(η : R3 → ℂ) x‖ ^ (p - 2) * ‖(η : R3 → ℂ) x‖ ^ (2 : ℝ) := by
                rw [Real.rpow_two]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hB.le hBx.le hp2.le) (by positivity)
            _ = ‖(η : R3 → ℂ) x‖ ^ p := by
                rw [← Real.rpow_add h0]; congr 1; ring
      _ ≤ ∫ x in X, ‖(η : R3 → ℂ) x‖ ^ p :=
          setIntegral_mono_set hintp (Eventually.of_forall fun _ => by positivity)
            (Eventually.of_forall fun _ hx => hx.1)
      _ ≤ M_p ^ p := hLp
  have hBpow : M_p ^ p / T ^ 2 ≤ B ^ (p - 2) := by
    have hle : (M_p ^ p / T ^ 2) ^ (1 / (p - 2)) ≤ B := le_max_right _ _
    have hpow := Real.rpow_le_rpow (by positivity) hle hp2.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp2.ne', Real.rpow_one] at hpow
  have htail : ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 ≤ T ^ 2 := by
    have hmul : M_p ^ p ≤ B ^ (p - 2) * T ^ 2 := (div_le_iff₀ (by positivity)).mp hBpow
    have hchain : B ^ (p - 2) * ∫ x in X ∩ S, ‖(η : R3 → ℂ) x‖ ^ 2 ≤ B ^ (p - 2) * T ^ 2 :=
      hcheb.trans hmul
    exact le_of_mul_le_mul_left hchain (Real.rpow_pos_of_pos hB _)
  exact norm_cgoScatteringTransformL2_sub_fourier_le_elem hk hX hR hXsub hRL η hη hB.le htail ξ hs

/-- **Tail-free explicit bounded-contrast CGO Fourier rate (3D):**
corollary when `‖η x‖ ≤ B` a.e. on `X` (the truncation tail vanishes identically). -/
theorem norm_cgoScatteringTransformL2_sub_fourier_le_elem_bounded {k R L M₂ B : ℝ} {X : Set R3}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (η : Lp ℂ 2 (volume : Measure R3)) (hη : ‖η‖ ≤ M₂) (hB : 0 ≤ B)
    (hbound : ∀ᵐ x ∂(volume : Measure R3).restrict X, ‖(η : R3 → ℂ) x‖ ≤ B)
    (ξ : R3) {s : ℝ} (hs : elemL2CgoThreshold3D k L M₂ B ≤ s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
        𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      elemL2CgoRateConst3D k L M₂ / s := by
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg η).trans hη
  have hzero : ∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 = 0 := by
    have hnull : (volume : Measure R3) (X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}) = 0 := by
      rw [ae_restrict_iff' hX] at hbound
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hbound)
      exact fun h => (not_lt.mpr (h hx.1)) hx.2
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  have htail : ∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget k L M₂ ^ 2 := by
    rw [hzero]; positivity
  exact norm_cgoScatteringTransformL2_sub_fourier_le_elem hk hX hR hXsub hRL η hη hB htail ξ hs

end TailFree

/-! ### Section 5: unified closed-form capstone -/

section Capstone

/-- **EXPLICIT `L²` / `L^p` CGO INVERSION CAPSTONE (AH8):**
bundles the frame-independent elementary Faddeev lattice sum bound, explicit `L²` remainder bounds,
explicit `L²` CGO Fourier rate (eliminating the existential `c₀, C` of
`SquareIntegrableCGOInversion3D`), tail-free unbounded `L^p` (`2 < p < ∞`) rate, and tail-free
bounded rate. -/
theorem explicit_L2_cgo_inversion_3D_capstone :
    -- 1. Elementary frame-independent Faddeev lattice-sum bound
    (∀ (k L : ℝ), 0 < L → ∀ (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (c : ℝ),
      FaddeevAdmissible ζ b c → 1 ≤ c → cdot ζ ζ = (k : ℂ) ^ 2 →
      Summable (fun n : Fin 3 → ℤ => ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2) ∧
        ∑' n : Fin 3 → ℤ, ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2 ≤ elemFaddeevLatticeConst3D k L ^ 2) ∧
    -- 2. Explicit elementary L² CGO remainder bounds (zero ∃, zero frame dependence)
    (∀ (k L M₂ B : ℝ) (_hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
      (η : Lp ℂ 2 (volume : Measure R3)) (_hη : ‖η‖ ≤ M₂)
      (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) (_hB : 0 ≤ B),
      (∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 ≤
        elemL2CgoTailTarget k L M₂ ^ 2) →
      ∀ (ζ : ComplexVec3) (c : ℝ) (h : FaddeevAdmissible ζ b c),
      elemL2CgoThreshold3D k L M₂ B ≤ c → cdot ζ ζ = (k : ℂ) ^ 2 →
      (∀ᵐ τ ∂torusMeasure3,
        ‖(cgoRemainderL2 k hX η ζ b h hL : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤ elemL2CgoK1 k L M₂) ∧
      ‖cgoRemainderL2 k hX η ζ b h hL‖ ≤ elemL2CgoK2 k L M₂ * (L / (2 * Real.pi * c))) ∧
    -- 3. Explicit elementary L² CGO Fourier rate (zero ∃ c₀ C, zero ξ-dependence)
    (∀ (k R L M₂ B : ℝ) (_hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (η : Lp ℂ 2 (volume : Measure R3)) (_hη : ‖η‖ ≤ M₂) (_hB : 0 ≤ B),
      (∫ x in X ∩ {x : R3 | B < ‖(η : R3 → ℂ) x‖}, ‖(η : R3 → ℂ) x‖ ^ 2 ≤
        elemL2CgoTailTarget k L M₂ ^ 2) →
      ∀ (ξ : R3) (s : ℝ), elemL2CgoThreshold3D k L M₂ B ≤ s →
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
          𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
        elemL2CgoRateConst3D k L M₂ / s) ∧
    -- 4. Tail-free unbounded L^p (2 < p < ∞) elementary CGO Fourier rate
    (∀ (k R L M₂ M_p p : ℝ) (_hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (_hp : 2 < p) (_hMp : 0 ≤ M_p)
      (η : Lp ℂ 2 (volume : Measure R3)) (_hη : ‖η‖ ≤ M₂),
      IntegrableOn (fun x : R3 => ‖(η : R3 → ℂ) x‖ ^ p) X volume →
      ∫ x in X, ‖(η : R3 → ℂ) x‖ ^ p ≤ M_p ^ p →
      ∀ (ξ : R3) (s : ℝ), elemL2CgoThreshold3D k L M₂ (elemLpCutoff3D k L M₂ M_p p) ≤ s →
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
          𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
        elemL2CgoRateConst3D k L M₂ / s) ∧
    -- 5. Tail-free bounded-contrast elementary CGO Fourier rate
    (∀ (k R L M₂ B : ℝ) (_hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (η : Lp ℂ 2 (volume : Measure R3)) (_hη : ‖η‖ ≤ M₂) (_hB : 0 ≤ B),
      (∀ᵐ x ∂(volume : Measure R3).restrict X, ‖(η : R3 → ℂ) x‖ ≤ B) →
      ∀ (ξ : R3) (s : ℝ), elemL2CgoThreshold3D k L M₂ B ≤ s →
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
          𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
        elemL2CgoRateConst3D k L M₂ / s) :=
  ⟨fun k _ hL ζ b _ hadm hc1 hζ => tsum_sq_norm_inv_faddeevEigG_le_elem k hL ζ b hadm hc1 hζ,
   fun _ _ _ _ hk _ hX η hη b hL hB htail ζ _ h hc hζ =>
     norm_cgoRemainderL2_le_elem hk hX η hη b hL hB htail ζ h hc hζ,
   fun _ _ _ _ _ hk _ hX hR hXsub hRL η hη hB htail ξ _ hs =>
     norm_cgoScatteringTransformL2_sub_fourier_le_elem hk hX hR hXsub hRL η hη hB htail ξ hs,
   fun _ _ _ _ _ _ hk _ hX hR hXsub hRL hp hMp η hη hintp hLp ξ _ hs =>
     norm_cgoScatteringTransformL2_sub_fourier_le_elem_Lp
       hk hX hR hXsub hRL hp hMp η hη hintp hLp ξ hs,
   fun _ _ _ _ _ hk _ hX hR hXsub hRL η hη hB hbound ξ _ hs =>
     norm_cgoScatteringTransformL2_sub_fourier_le_elem_bounded
       hk hX hR hXsub hRL η hη hB hbound ξ hs⟩

end Capstone

end MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D
