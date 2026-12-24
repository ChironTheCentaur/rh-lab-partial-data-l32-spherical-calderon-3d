/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCocycleSymplectic
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLDT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of the Almost Mathieu Lyapunov Exponent (Bourgain–Jitomirskaya 2002)

This module proves the Bourgain–Jitomirskaya (2002) joint continuity of the Lyapunov exponent
`L(ω, λ, E) = lyapunovExponent ω λ E` at every irrational frequency `ω`:

1. **Exact-multiplier avalanche steps (Lemmas 6–8):** combining `avalanche_principle_sl2`
   (`AlmostMathieuAvalanche`) with `ldt_almostMathieu` and `exists_shrunken_good_set`
   (`AlmostMathieuLDT`) gives sharp control of `L_{m N} - (2 L_{2 N} - L_N)` with no
   remainder blocks and no semi-algebraic geometry.
2. **Multi-scale approximation (Proposition 9) and joint continuity (Theorem 1):**
   `continuousAt_lyapunovExponent_joint_of_irrational` establishes continuity of
   `(ω, λ, E) ↦ lyapunovExponent ω λ E` at every `(ω₀, λ₀, E₀)` with `Irrational ω₀`, and
   `continuous_lyapunovExponent_energy_of_irrational` specializes this to continuity in energy.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont

open Filter MeasureTheory Topology
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
open scoped Matrix.Norms.Frobenius

/-! ## Section 1: Basic Bounds, Periodicity, and Avalanche Integration Lemmas -/

section AvalancheSteps

/-- Normalized finite-scale Lyapunov average `L_N(ω, λ, E) = lyapunovSum ω λ E N / N`. -/
private noncomputable abbrev Lavg (ω coupling E : ℝ) (N : ℕ) : ℝ :=
  lyapunovSum ω coupling E N / (N : ℝ)

/-- Uniform one-step log-norm bound `C₀(B, λ) = log √((B + 2 |λ|)² + 2)`. -/
private noncomputable abbrev C0bound (B coupling : ℝ) : ℝ :=
  Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2))

private theorem C0bound_ge_quarter (B coupling : ℝ) : 1 / 4 ≤ C0bound B coupling := by
  unfold C0bound
  have hM : Real.sqrt 2 ≤ Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |coupling|)])
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hlogsq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have hle := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hM
  linarith only [hlog2, hlogsq2, hle]

private theorem norm_almostMathieuCocycle_le_pow {ω coupling E B : ℝ} (hE : |E| ≤ B)
    (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖almostMathieuCocycle ω coupling x E N‖ ≤
      (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)) ^ N := by
  set M : ℝ := Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hT : ∀ (n : ℤ), ‖almostMathieuTransferMatrix ω coupling x E n‖ ≤ M := fun n =>
    (norm_almostMathieuTransferMatrix_le ω coupling x E n).trans
      (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg E, abs_nonneg coupling]))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    rw [zero_add, pow_one, almostMathieuCocycle_succ, almostMathieuCocycle_zero, Matrix.mul_one]
    exact hT 0
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, almostMathieuCocycle_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hT _) (ih (by omega)) (norm_nonneg _) hM0)

private theorem log_norm_cocycle_bounds {ω coupling E B : ℝ} (hE : |E| ≤ B)
    (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.log ‖almostMathieuCocycle ω coupling x E N‖ ∧
      Real.log ‖almostMathieuCocycle ω coupling x E N‖ ≤ (N : ℝ) * C0bound B coupling := by
  have h1 : 1 ≤ ‖almostMathieuCocycle ω coupling x E N‖ :=
    one_le_norm_almostMathieuCocycle ω coupling x E N
  refine ⟨Real.log_nonneg h1, ?_⟩
  have hle := Real.log_le_log (zero_lt_one.trans_le h1) (norm_almostMathieuCocycle_le_pow hE x hN)
  rwa [Real.log_pow] at hle

private theorem Lavg_bounds {ω coupling E B : ℝ} (hE : |E| ≤ B) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Lavg ω coupling E N ∧ Lavg ω coupling E N ≤ C0bound B coupling := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcont : Continuous fun x : ℝ => Real.log ‖almostMathieuCocycle ω coupling x E N‖ :=
    continuous_log_norm_almostMathieuCocycle ω coupling E N
  have hlo : 0 ≤ lyapunovSum ω coupling E N := by
    unfold lyapunovSum
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ =>
      (log_norm_cocycle_bounds hE x hN).1
  have hhi : lyapunovSum ω coupling E N ≤ (N : ℝ) * C0bound B coupling := by
    unfold lyapunovSum
    have hconst : (∫ _x in (0 : ℝ)..1, (N : ℝ) * C0bound B coupling) =
        (N : ℝ) * C0bound B coupling := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const fun x _ => (log_norm_cocycle_bounds hE x hN).2
  exact ⟨div_nonneg hlo hNpos.le, (div_le_iff₀ hNpos).mpr (by linarith only [hhi])⟩

private theorem lyapunovSum_mul_le (ω coupling E : ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    lyapunovSum ω coupling E (k * N) ≤ (k : ℝ) * lyapunovSum ω coupling E N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1 + 1) * N = (m + 1) * N + N by ring]
    have hsub := subadditive_lyapunovSum ω coupling E ((m + 1) * N) N
    have ih' := ih (by omega)
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith only [hsub, ih']

private theorem Lavg_mul_le (ω coupling E : ℝ) {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    Lavg ω coupling E (k * N) ≤ Lavg ω coupling E N := by
  unfold Lavg
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul := lyapunovSum_mul_le ω coupling E hk N
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hkpos hNpos) hNpos]
  nlinarith only [hmul, hNpos]

private theorem Lavg_two_mul_le (ω coupling E : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Lavg ω coupling E (2 * N) ≤ Lavg ω coupling E N :=
  Lavg_mul_le ω coupling E (by norm_num) hN

private theorem periodic_log_norm_cocycle (ω coupling E : ℝ) (N : ℕ) :
    Function.Periodic (fun x : ℝ => Real.log ‖almostMathieuCocycle ω coupling x E N‖) 1 := by
  intro x
  dsimp only
  have h := almostMathieuCocycle_phase_add_int ω coupling x E 1 N
  simp only [Int.cast_one] at h
  rw [h]

private theorem integral_log_norm_cocycle_shift (ω coupling E : ℝ) (N : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, Real.log ‖almostMathieuCocycle ω coupling (x + t) E N‖) =
      lyapunovSum ω coupling E N := by
  have hper := periodic_log_norm_cocycle ω coupling E N
  have h1 := hper.intervalIntegral_add_eq t 0
  have h2 : (∫ x in (0 : ℝ)..1, Real.log ‖almostMathieuCocycle ω coupling (x + t) E N‖) =
      ∫ x in t..(t + 1), Real.log ‖almostMathieuCocycle ω coupling x E N‖ := by
    rw [intervalIntegral.integral_comp_add_right
      (f := fun x => Real.log ‖almostMathieuCocycle ω coupling x E N‖), zero_add, add_comm 1 t]
  rw [h2, h1, zero_add]
  rfl

private theorem volume_real_shift_periodic {S : Set ℝ} (hSm : MeasurableSet S)
    (hSper : ∀ x : ℝ, x + 1 ∈ S ↔ x ∈ S) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + t ∈ S} =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S} := by
  let f : ℝ → ℝ := Set.indicator S (fun _ => (1 : ℝ))
  have hf_per : Function.Periodic f 1 := fun x => by
    dsimp only [f]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem ((hSper x).mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (fun h => hx ((hSper x).mp h)), Set.indicator_of_notMem hx]
  have hint_eq : (∫ x in (0 : ℝ)..1, f (x + t)) = ∫ x in (0 : ℝ)..1, f x := by
    have h1 := hf_per.intervalIntegral_add_eq t 0
    rw [zero_add] at h1
    rw [← h1, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 t]
  have hset1 : (∫ x in (0 : ℝ)..1, f (x + t)) =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + t ∈ S} := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have heq : (fun x : ℝ => f (x + t)) =
        Set.indicator {x : ℝ | x + t ∈ S} (fun _ => (1 : ℝ)) := by
      funext x; dsimp only [f]; by_cases h : x + t ∈ S <;> simp [h]
    have hSm' : MeasurableSet {x : ℝ | x + t ∈ S} := hSm.preimage (measurable_id.add_const t)
    rw [heq, MeasureTheory.setIntegral_indicator hSm',
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hset2 : (∫ x in (0 : ℝ)..1, f x) = volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S} := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [MeasureTheory.setIntegral_indicator hSm, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one]
    rfl
  rw [← hset1, ← hset2, hint_eq]

private theorem finMatProd_almostMathieuCocycle (ω coupling E x : ℝ) (N : ℕ) :
    ∀ m : ℕ,
      finMatProd (fun j : Fin m =>
        almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E N) =
      almostMathieuCocycle ω coupling x E (m * N)
  | 0 => by simp [finMatProd, almostMathieuCocycle_zero]
  | m + 1 => by
    simp only [finMatProd, Fin.val_castSucc, Fin.val_last]
    rw [finMatProd_almostMathieuCocycle ω coupling E x N m,
      show (m + 1) * N = m * N + N by ring, almostMathieuCocycle_add, Nat.cast_mul]

/-- Unified avalanche integration estimate: for any measurable good set `G ⊆ [0, 1]` on which
all `m` length-`N` blocks and `m - 1` length-`2N` blocks deviate from their averages by at most
`κ`, we have
`|L_{m N} - (2 L_{2 N} - L_N)| ≤ (2 / m) C₀ + 40 / (N μ) + 2 C₀ vol([0, 1] \ G)`. -/
private theorem avalanche_integral_bound {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {κ γ : ℝ} (_hκ0 : 0 < κ) (hγ0 : 0 < γ)
    (hLN_lb : γ / 2 ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16)
    (hκ_ub : κ ≤ γ / 40)
    (hN_exp : 5 ≤ (N : ℝ) * (Lavg ω coupling E N - κ))
    {G : Set ℝ} (hGm : MeasurableSet G) (hGsub : G ⊆ Set.Icc (0 : ℝ) 1)
    (hG_good : ∀ x ∈ G,
      (∀ j : Fin m,
        |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E N‖ / (N : ℝ) -
          Lavg ω coupling E N| ≤ κ) ∧
      (∀ j : Fin (m - 1),
        |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖ /
          ((2 * N : ℕ) : ℝ) - Lavg ω coupling E (2 * N)| ≤ κ)) :
    |Lavg ω coupling E (m * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      2 * C0bound B coupling / (m : ℝ) +
        40 / ((N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ))) +
        2 * C0bound B coupling * volume.real (Set.Icc (0 : ℝ) 1 \ G) := by
  set C₀ : ℝ := C0bound B coupling
  set LN : ℝ := Lavg ω coupling E N
  set L2N : ℝ := Lavg ω coupling E (2 * N)
  set μ : ℝ := Real.exp ((N : ℝ) * (LN - κ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmNpos : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
  have hμ_ge64 : 64 ≤ μ := by
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have hpow : (5 / 2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
    rw [← Real.exp_nat_mul] at hpow
    have h64 : (64 : ℝ) ≤ Real.exp 5 := by norm_num at hpow; linarith only [hpow]
    exact h64.trans (Real.exp_le_exp.mpr hN_exp)
  have hμ_pos : 0 < μ := by linarith only [hμ_ge64]
  let F : ℝ → ℝ := fun x =>
    Real.log ‖almostMathieuCocycle ω coupling x E (m * N)‖ +
      (∑ j : Fin (m - 2),
        Real.log ‖almostMathieuCocycle ω coupling (x + ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) * ω) E N‖) -
      (∑ j : Fin (m - 1),
        Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖)
  have hF_cont : Continuous F := by
    refine ((continuous_log_norm_almostMathieuCocycle ω coupling E (m * N)).add ?_).sub ?_
    · exact continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω coupling E N).comp
          (continuous_id.add continuous_const)
    · exact continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω coupling E (2 * N)).comp
          (continuous_id.add continuous_const)
  -- Pointwise avalanche bound on `G`.
  have hF_on_G : ∀ x ∈ G, |F x| ≤ 40 * (m : ℝ) / μ := by
    intro x hx
    obtain ⟨hN_good, h2N_good⟩ := hG_good x hx
    let A : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun j =>
      almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E N
    have hdet : ∀ j, (A j).det = 1 := fun j => det_almostMathieuCocycle _ _ _ _ _
    have hnorm : ∀ j, μ ≤ ‖A j‖ := fun j => by
      have h1 := (abs_le.mp (hN_good j)).1
      have hlog : (N : ℝ) * (LN - κ) ≤ Real.log ‖A j‖ := by
        have h2 := (le_div_iff₀ hNpos).mp
          (by linarith only [h1] : LN - κ ≤ Real.log ‖A j‖ / (N : ℝ))
        linarith only [h2]
      have hpos : 0 < ‖A j‖ := zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      calc μ = Real.exp ((N : ℝ) * (LN - κ)) := rfl
        _ ≤ Real.exp (Real.log ‖A j‖) := Real.exp_le_exp.mpr hlog
        _ = ‖A j‖ := Real.exp_log hpos
    have hpair_eq : ∀ (j : ℕ) (hj : j + 1 < m),
        A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩ =
          almostMathieuCocycle ω coupling (x + (j : ℝ) * (N : ℝ) * ω) E (2 * N) := fun j hj => by
      dsimp only [A]
      rw [show 2 * N = N + N by omega, almostMathieuCocycle_add,
        show x + ((j + 1 : ℕ) : ℝ) * (N : ℝ) * ω =
          x + (j : ℝ) * (N : ℝ) * ω + (N : ℝ) * ω by push_cast; ring]
    have hpair : ∀ (j : ℕ) (hj : j + 1 < m),
        (Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖ ≤
          ‖A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩‖ := by
      intro j hj
      rw [hpair_eq j hj]
      have hp1 : 0 < ‖A ⟨j + 1, hj⟩‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hp0 : 0 < ‖A ⟨j, by omega⟩‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hp2 : 0 < ‖almostMathieuCocycle ω coupling (x + (j : ℝ) * (N : ℝ) * ω) E (2 * N)‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hl1 : Real.log ‖A ⟨j + 1, hj⟩‖ ≤ (N : ℝ) * (LN + κ) := by
        have h := (abs_le.mp (hN_good ⟨j + 1, hj⟩)).2
        have h2 := (div_le_iff₀ hNpos).mp
          (by linarith only [h] : Real.log ‖A ⟨j + 1, hj⟩‖ / (N : ℝ) ≤ LN + κ)
        linarith only [h2]
      have hl0 : Real.log ‖A ⟨j, by omega⟩‖ ≤ (N : ℝ) * (LN + κ) := by
        have h := (abs_le.mp (hN_good ⟨j, by omega⟩)).2
        have h2 := (div_le_iff₀ hNpos).mp
          (by linarith only [h] : Real.log ‖A ⟨j, by omega⟩‖ / (N : ℝ) ≤ LN + κ)
        linarith only [h2]
      have hl2 : (2 * (N : ℝ)) * (L2N - κ) ≤
          Real.log ‖almostMathieuCocycle ω coupling (x + (j : ℝ) * (N : ℝ) * ω) E (2 * N)‖ := by
        have h := (abs_le.mp (h2N_good ⟨j, by omega⟩)).1
        have h2Npos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
        have h2 := (le_div_iff₀ h2Npos).mp
          (by linarith only [h] : L2N - κ ≤
            Real.log ‖almostMathieuCocycle ω coupling (x + (j : ℝ) * (N : ℝ) * ω) E (2 * N)‖ /
              ((2 * N : ℕ) : ℝ))
        push_cast at h2
        linarith only [h2]
      have hlog_lhs : Real.log ((Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖) ≤
          Real.log ‖almostMathieuCocycle ω coupling (x + (j : ℝ) * (N : ℝ) * ω) E (2 * N)‖ := by
        rw [Real.log_mul (by positivity) hp0.ne', Real.log_mul (by positivity) hp1.ne',
          Real.log_inv, Real.log_sqrt hμ_pos.le, Real.log_exp]
        have hgap : (N : ℝ) * (-(1 / 2) * (LN - κ) + (LN + κ) + (LN + κ)) ≤
            (N : ℝ) * (2 * (L2N - κ)) := by
          gcongr
          have hLN_lb' : γ / 2 ≤ LN := hLN_lb
          have hδ_ub' : LN - L2N ≤ γ / 16 := hδ_ub
          linarith only [hLN_lb', hδ_ub', hκ_ub, hγ0]
        linarith only [hl0, hl1, hl2, hgap]
      exact (Real.log_le_log_iff (by positivity) hp2).mp hlog_lhs
    have hav := avalanche_principle_sl2 hm A hμ_ge64 hdet hnorm hpair
    have hprod : finMatProd A = almostMathieuCocycle ω coupling x E (m * N) :=
      finMatProd_almostMathieuCocycle ω coupling E x N m
    have hsum2 : (∑ j : Fin (m - 1), Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖) =
        ∑ j : Fin (m - 1),
          Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖ :=
      Finset.sum_congr rfl fun j _ => by rw [hpair_eq j.1 (by omega)]
    rw [hprod, hsum2] at hav
    exact hav
  -- Universal rough bound `|F x| ≤ 2 * m * N * C₀`.
  have hF_rough : ∀ x : ℝ, |F x| ≤ 2 * (m : ℝ) * (N : ℝ) * C₀ := fun x => by
    have h1 := log_norm_cocycle_bounds (ω := ω) (coupling := coupling) hE x
      (Nat.mul_pos (by omega) hN : 1 ≤ m * N)
    have h2 : 0 ≤ ∑ j : Fin (m - 2),
        Real.log ‖almostMathieuCocycle ω coupling (x + ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) * ω) E N‖ ∧
        (∑ j : Fin (m - 2),
          Real.log ‖almostMathieuCocycle ω coupling (x + ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) * ω) E N‖) ≤
          ((m - 2 : ℕ) : ℝ) * ((N : ℝ) * C₀) := by
      refine ⟨Finset.sum_nonneg fun j _ => (log_norm_cocycle_bounds hE _ hN).1, ?_⟩
      calc ∑ j : Fin (m - 2), _
          ≤ ∑ _j : Fin (m - 2), ((N : ℝ) * C₀) :=
            Finset.sum_le_sum fun j _ => (log_norm_cocycle_bounds hE _ hN).2
        _ = ((m - 2 : ℕ) : ℝ) * ((N : ℝ) * C₀) := by simp [Finset.sum_const]
    have h3 : 0 ≤ ∑ j : Fin (m - 1),
        Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖ ∧
        (∑ j : Fin (m - 1),
          Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖) ≤
          ((m - 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) * C₀ := by
      refine ⟨Finset.sum_nonneg fun j _ =>
        (log_norm_cocycle_bounds hE _ (by omega : 1 ≤ 2 * N)).1, ?_⟩
      calc ∑ j : Fin (m - 1), _
          ≤ ∑ _j : Fin (m - 1), (((2 * N : ℕ) : ℝ) * C₀) :=
            Finset.sum_le_sum fun j _ => (log_norm_cocycle_bounds hE _ (by omega : 1 ≤ 2 * N)).2
        _ = ((m - 1 : ℕ) : ℝ) * (((2 * N : ℕ) : ℝ) * C₀) := by simp [Finset.sum_const]
        _ = ((m - 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) * C₀ := by ring
    have hm2 : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 2
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hNC0 : 0 ≤ (N : ℝ) * C₀ := by positivity
    have hmul1 : ((m - 2 : ℕ) : ℝ) * ((N : ℝ) * C₀) ≤ (m : ℝ) * (N : ℝ) * C₀ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm2 hNC0
    have hmul2 : ((m - 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) * C₀ ≤ 2 * (m : ℝ) * (N : ℝ) * C₀ := by
      push_cast; nlinarith only [hm1, hNC0]
    have h1hi : Real.log ‖almostMathieuCocycle ω coupling x E (m * N)‖ ≤
        (m : ℝ) * (N : ℝ) * C₀ := by
      have := h1.2; push_cast at this; linarith only [this]
    rw [abs_le]
    constructor <;> dsimp only [F] <;>
      linarith only [h1.1, h1hi, h2.1, h2.2, h3.1, h3.2, hmul1, hmul2]
  -- Exact integral of `F` on `[0, 1]`.
  have hint_F : (∫ x in (0 : ℝ)..1, F x) =
      ((m * N : ℕ) : ℝ) * (Lavg ω coupling E (m * N) - (2 * L2N - LN)) +
        2 * (N : ℝ) * (L2N - LN) := by
    have hi1 : IntervalIntegrable
        (fun x => Real.log ‖almostMathieuCocycle ω coupling x E (m * N)‖) volume 0 1 :=
      (continuous_log_norm_almostMathieuCocycle ω coupling E (m * N)).intervalIntegrable 0 1
    have hi2_each : ∀ j : Fin (m - 2), IntervalIntegrable
        (fun x => Real.log ‖almostMathieuCocycle ω coupling
          (x + ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) * ω) E N‖) volume 0 1 := fun j =>
      ((continuous_log_norm_almostMathieuCocycle ω coupling E N).comp
        (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi3_each : ∀ j : Fin (m - 1), IntervalIntegrable
        (fun x => Real.log ‖almostMathieuCocycle ω coupling
          (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖) volume 0 1 := fun j =>
      ((continuous_log_norm_almostMathieuCocycle ω coupling E (2 * N)).comp
        (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x => ∑ j : Fin (m - 2),
        Real.log ‖almostMathieuCocycle ω coupling (x + ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) * ω) E N‖)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω coupling E N).comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x => ∑ j : Fin (m - 1),
        Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω coupling E (2 * N)).comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 1
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_finsetSum fun j _ => hi2_each j,
      intervalIntegral.integral_finsetSum fun j _ => hi3_each j]
    simp_rw [integral_log_norm_cocycle_shift]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL1 : lyapunovSum ω coupling E (m * N) =
        ((m * N : ℕ) : ℝ) * Lavg ω coupling E (m * N) := by
      unfold Lavg; field_simp [hmNpos.ne']
    have hL2 : lyapunovSum ω coupling E N = (N : ℝ) * LN := by
      dsimp only [LN, Lavg]; field_simp [hNpos.ne']
    have hL3 : lyapunovSum ω coupling E (2 * N) = 2 * (N : ℝ) * L2N := by
      dsimp only [L2N, Lavg]; push_cast; field_simp [hNpos.ne']
    change lyapunovSum ω coupling E (m * N) + ((m - 2 : ℕ) : ℝ) * lyapunovSum ω coupling E N -
        ((m - 1 : ℕ) : ℝ) * lyapunovSum ω coupling E (2 * N) = _
    rw [hL1, hL2, hL3]
    have hm2R : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; simp
    have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hm2R, hm1R, Nat.cast_mul]; ring
  -- Integral upper bound by splitting `[0, 1] = G ∪ ([0, 1] \ G)`.
  have habs_int : |∫ x in (0 : ℝ)..1, F x| ≤
      40 * (m : ℝ) / μ + 2 * (m : ℝ) * (N : ℝ) * C₀ * volume.real (Set.Icc (0 : ℝ) 1 \ G) := by
    have h1 : |∫ x in (0 : ℝ)..1, F x| ≤ ∫ x in (0 : ℝ)..1, |F x| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hset : (∫ x in (0 : ℝ)..1, |F x|) = ∫ x in Set.Icc (0 : ℝ) 1, |F x| := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_Icc : IntegrableOn (fun x => |F x|) (Set.Icc (0 : ℝ) 1) volume :=
      hF_cont.abs.continuousOn.integrableOn_Icc
    have hunion : Set.Icc (0 : ℝ) 1 = G ∪ (Set.Icc (0 : ℝ) 1 \ G) :=
      (Set.union_sdiff_cancel hGsub).symm
    have hdisj : Disjoint G (Set.Icc (0 : ℝ) 1 \ G) := disjoint_sdiff_self_right
    have hsplit : (∫ x in Set.Icc (0 : ℝ) 1, |F x|) =
        (∫ x in G, |F x|) + ∫ x in Set.Icc (0 : ℝ) 1 \ G, |F x| := by
      conv_lhs => rw [hunion]
      exact MeasureTheory.setIntegral_union hdisj (measurableSet_Icc.diff hGm)
        (hint_Icc.mono_set hGsub) (hint_Icc.mono_set Set.sdiff_subset)
    have hfin_Icc : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
    have hint_G : (∫ x in G, |F x|) ≤ 40 * (m : ℝ) / μ := by
      calc (∫ x in G, |F x|)
          ≤ ∫ _x in G, (40 * (m : ℝ) / μ) :=
            MeasureTheory.setIntegral_mono_on (hint_Icc.mono_set hGsub)
              (integrableOn_const (lt_of_le_of_lt (measure_mono hGsub) hfin_Icc).ne) hGm hF_on_G
        _ = volume.real G * (40 * (m : ℝ) / μ) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (40 * (m : ℝ) / μ) := by
            gcongr
            have hvol := ENNReal.toReal_mono hfin_Icc.ne (measure_mono hGsub)
            simpa [Measure.real] using hvol
        _ = 40 * (m : ℝ) / μ := one_mul _
    have hint_diff : (∫ x in Set.Icc (0 : ℝ) 1 \ G, |F x|) ≤
        2 * (m : ℝ) * (N : ℝ) * C₀ * volume.real (Set.Icc (0 : ℝ) 1 \ G) := by
      calc (∫ x in Set.Icc (0 : ℝ) 1 \ G, |F x|)
          ≤ ∫ _x in Set.Icc (0 : ℝ) 1 \ G, (2 * (m : ℝ) * (N : ℝ) * C₀) :=
            MeasureTheory.setIntegral_mono_on (hint_Icc.mono_set Set.sdiff_subset)
              (integrableOn_const (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfin_Icc).ne)
              (measurableSet_Icc.diff hGm) fun x _ => hF_rough x
        _ = volume.real (Set.Icc (0 : ℝ) 1 \ G) * (2 * (m : ℝ) * (N : ℝ) * C₀) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        _ = 2 * (m : ℝ) * (N : ℝ) * C₀ * volume.real (Set.Icc (0 : ℝ) 1 \ G) := mul_comm _ _
    linarith only [h1, hset, hsplit, hint_G, hint_diff]
  -- Divide by `m * N` and fold the `(2 / m) * (L2N - LN)` boundary term.
  have hdiff_bound : |L2N - LN| ≤ C₀ := by
    have h1 := Lavg_bounds (ω := ω) (coupling := coupling) hE hN
    have h2 := Lavg_bounds (ω := ω) (coupling := coupling) hE (by omega : 1 ≤ 2 * N)
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have htri : ((m * N : ℕ) : ℝ) * |Lavg ω coupling E (m * N) - (2 * L2N - LN)| ≤
      |∫ x in (0 : ℝ)..1, F x| + 2 * (N : ℝ) * C₀ := by
    rw [hint_F]
    have hrew : ((m * N : ℕ) : ℝ) * (Lavg ω coupling E (m * N) - (2 * L2N - LN)) =
        (((m * N : ℕ) : ℝ) * (Lavg ω coupling E (m * N) - (2 * L2N - LN)) +
          2 * (N : ℝ) * (L2N - LN)) - 2 * (N : ℝ) * (L2N - LN) := by ring
    have h1 := abs_sub
      (((m * N : ℕ) : ℝ) * (Lavg ω coupling E (m * N) - (2 * L2N - LN)) +
        2 * (N : ℝ) * (L2N - LN))
      (2 * (N : ℝ) * (L2N - LN))
    rw [← hrew, abs_mul, abs_of_pos hmNpos] at h1
    have h2 : |2 * (N : ℝ) * (L2N - LN)| ≤ 2 * (N : ℝ) * C₀ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      exact mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
    linarith only [h1, h2]
  have htot := htri.trans (by linarith only [habs_int] :
    |∫ x in (0 : ℝ)..1, F x| + 2 * (N : ℝ) * C₀ ≤
      2 * (N : ℝ) * C₀ + 40 * (m : ℝ) / μ +
        2 * (m : ℝ) * (N : ℝ) * C₀ * volume.real (Set.Icc (0 : ℝ) 1 \ G))
  rw [← le_div_iff₀' hmNpos] at htot
  refine htot.trans (le_of_eq ?_)
  rw [Nat.cast_mul]
  field_simp [hmpos.ne', hNpos.ne', hμ_pos.ne']

/-- Union bound on the real Lebesgue measure of `m` shifted copies of `S1` and `m - 1` shifted
copies of `S2` inside `[0, 1]`, for 1-periodic measurable sets `S1, S2`. -/
private theorem volume_real_shift_union_le {S1 S2 G : Set ℝ}
    (hS1m : MeasurableSet S1) (hS2m : MeasurableSet S2)
    (hS1per : ∀ x : ℝ, x + 1 ∈ S1 ↔ x ∈ S1) (hS2per : ∀ x : ℝ, x + 1 ∈ S2 ↔ x ∈ S2)
    {m : ℕ} {step p : ℝ} (_hp : 0 ≤ p)
    (hsub : Set.Icc (0 : ℝ) 1 \ G ⊆
      (⋃ j : Fin m, {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}) ∪
      (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}))
    (hldt1 : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S1} ≤ p)
    (hldt2 : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S2} ≤ p) :
    volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤ 2 * (m : ℝ) * p := by
  have hfin_Icc : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hfin1 : ∀ j : Fin m,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1} ≠ ⊤ := fun _ =>
    (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) hfin_Icc).ne
  have hfin2 : ∀ j : Fin (m - 1),
      volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2} ≠ ⊤ := fun _ =>
    (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) hfin_Icc).ne
  have hB1 : volume (⋃ j : Fin m, {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}) ≤
      ∑ j : Fin m, volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1} :=
    measure_iUnion_fintype_le _ _
  have hB2 : volume (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}) ≤
      ∑ j : Fin (m - 1), volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2} :=
    measure_iUnion_fintype_le _ _
  have hvol_enn : volume (Set.Icc (0 : ℝ) 1 \ G) ≤
      (∑ j : Fin m, volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}) +
      (∑ j : Fin (m - 1), volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hB1 hB2))
  have hsum1_fin : (∑ j : Fin m,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => hfin1 j
  have hsum2_fin : (∑ j : Fin (m - 1),
      volume {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => hfin2 j
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum1_fin, hsum2_fin⟩) hvol_enn
  rw [ENNReal.toReal_add hsum1_fin hsum2_fin,
    ENNReal.toReal_sum fun j _ => hfin1 j, ENNReal.toReal_sum fun j _ => hfin2 j] at hreal
  have hs1 : (∑ j : Fin m,
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}) ≤ (m : ℝ) * p := by
    calc ∑ j : Fin m, volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S1}
        = ∑ _j : Fin m, volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S1} :=
          Finset.sum_congr rfl fun j _ => volume_real_shift_periodic hS1m hS1per _
      _ = (m : ℝ) * volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S1} := by simp [Finset.sum_const]
      _ ≤ (m : ℝ) * p := by gcongr
  have hs2 : (∑ j : Fin (m - 1),
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}) ≤ (m : ℝ) * p := by
    calc ∑ j : Fin (m - 1), volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * step ∈ S2}
        = ∑ _j : Fin (m - 1), volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S2} :=
          Finset.sum_congr rfl fun j _ => volume_real_shift_periodic hS2m hS2per _
      _ = ((m - 1 : ℕ) : ℝ) * volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S2} := by
          simp [Finset.sum_const]
      _ ≤ (m : ℝ) * p := by
          have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          exact mul_le_mul hm1 hldt2 (by positivity) (by positivity)
  change volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤ _
  dsimp only [Measure.real] at hs1 hs2 ⊢
  linarith only [hreal, hs1, hs2]

private theorem measurableSet_Icc_shift {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
    MeasurableSet {x ∈ Set.Icc (0 : ℝ) 1 | x + c ∈ S} :=
  measurableSet_Icc.inter (hS.preimage (measurable_id.add_const c))

/-- Construct the measurable good set `G ⊆ [0, 1]` avoiding `m` shifts of the length-`N` LDT bad
set and `m - 1` shifts of the length-`2N` LDT bad set, with bad-set measure `≤ 2 m p`. -/
private theorem exists_shifted_good_set (ω coupling E : ℝ) (N m : ℕ) {κ p : ℝ} (hp : 0 ≤ p)
    (hldt1 : volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
      |Real.log ‖almostMathieuCocycle ω coupling x E N‖ / (N : ℝ) -
        Lavg ω coupling E N| > κ} ≤ p)
    (hldt2 : volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
      |Real.log ‖almostMathieuCocycle ω coupling x E (2 * N)‖ / ((2 * N : ℕ) : ℝ) -
        Lavg ω coupling E (2 * N)| > κ} ≤ p) :
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ G,
        (∀ j : Fin m,
          |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E N‖ /
            (N : ℝ) - Lavg ω coupling E N| ≤ κ) ∧
        (∀ j : Fin (m - 1),
          |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖ /
            ((2 * N : ℕ) : ℝ) - Lavg ω coupling E (2 * N)| ≤ κ)) ∧
      volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤ 2 * (m : ℝ) * p := by
  let S1 : Set ℝ := {x : ℝ | |Real.log ‖almostMathieuCocycle ω coupling x E N‖ / (N : ℝ) -
      Lavg ω coupling E N| > κ}
  let S2 : Set ℝ := {x : ℝ | |Real.log ‖almostMathieuCocycle ω coupling x E (2 * N)‖ /
      ((2 * N : ℕ) : ℝ) - Lavg ω coupling E (2 * N)| > κ}
  have hS1m : MeasurableSet S1 :=
    (isOpen_lt continuous_const
      (((continuous_log_norm_almostMathieuCocycle ω coupling E N).div_const (N : ℝ)).sub
        continuous_const).abs).measurableSet
  have hS2m : MeasurableSet S2 :=
    (isOpen_lt continuous_const
      (((continuous_log_norm_almostMathieuCocycle ω coupling E (2 * N)).div_const
        ((2 * N : ℕ) : ℝ)).sub continuous_const).abs).measurableSet
  have hS1per : ∀ x : ℝ, x + 1 ∈ S1 ↔ x ∈ S1 := fun x => by
    dsimp only [S1]; simp only [Set.mem_ofPred_eq]
    have h := periodic_log_norm_cocycle ω coupling E N x; dsimp only at h; rw [h]
  have hS2per : ∀ x : ℝ, x + 1 ∈ S2 ↔ x ∈ S2 := fun x => by
    dsimp only [S2]; simp only [Set.mem_ofPred_eq]
    have h := periodic_log_norm_cocycle ω coupling E (2 * N) x; dsimp only at h; rw [h]
  let Bad1 : Set ℝ := ⋃ j : Fin m, {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * ((N : ℝ) * ω) ∈ S1}
  let Bad2 : Set ℝ :=
    ⋃ j : Fin (m - 1), {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * ((N : ℝ) * ω) ∈ S2}
  let G : Set ℝ := Set.Icc (0 : ℝ) 1 \ (Bad1 ∪ Bad2)
  have hBad1m : MeasurableSet Bad1 :=
    MeasurableSet.iUnion fun j => measurableSet_Icc_shift hS1m ((j.1 : ℝ) * ((N : ℝ) * ω))
  have hBad2m : MeasurableSet Bad2 :=
    MeasurableSet.iUnion fun j => measurableSet_Icc_shift hS2m ((j.1 : ℝ) * ((N : ℝ) * ω))
  refine ⟨G, measurableSet_Icc.diff (hBad1m.union hBad2m), Set.sdiff_subset, ?_, ?_⟩
  · intro x hx
    refine ⟨fun j => not_lt.mp fun hlt => hx.2 (Or.inl ?_),
      fun j => not_lt.mp fun hlt => hx.2 (Or.inr ?_)⟩
    · exact Set.mem_iUnion.mpr ⟨j, hx.1, by simpa [S1, mul_assoc] using hlt⟩
    · exact Set.mem_iUnion.mpr ⟨j, hx.1, by simpa [S2, mul_assoc] using hlt⟩
  · have hsub : Set.Icc (0 : ℝ) 1 \ G ⊆
        (⋃ j : Fin m, {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * ((N : ℝ) * ω) ∈ S1}) ∪
        (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0 : ℝ) 1 | x + (j.1 : ℝ) * ((N : ℝ) * ω) ∈ S2}) :=
      fun _ hx => by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
    have hS1eq : {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S1} =
        {x ∈ Set.Icc (0 : ℝ) 1 | |Real.log ‖almostMathieuCocycle ω coupling x E N‖ / (N : ℝ) -
          Lavg ω coupling E N| > κ} := by
      ext x; simp only [S1, Set.mem_ofPred_eq]
    have hS2eq : {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S2} =
        {x ∈ Set.Icc (0 : ℝ) 1 |
          |Real.log ‖almostMathieuCocycle ω coupling x E (2 * N)‖ / ((2 * N : ℕ) : ℝ) -
            Lavg ω coupling E (2 * N)| > κ} := by
      ext x; simp only [S2, Set.mem_ofPred_eq]
    have hldt1' : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S1} ≤ p := by rwa [hS1eq]
    have hldt2' : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | x ∈ S2} ≤ p := by rwa [hS2eq]
    exact volume_real_shift_union_le hS1m hS2m hS1per hS2per hp hsub hldt1' hldt2'

/-- **BJ02 Lemma 6 (Exact-Multiplier Avalanche Step):** using `ldt_almostMathieu` and union bound
on `m` shifted copies of `Ω_N` and `m - 1` shifted copies of `Ω_{2 N}`. -/
private theorem avalanche_step {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ ^ 2 * (q : ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N m : ℕ} (hm : 2 ≤ m)
    (hN : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16) :
    |Lavg ω coupling E (m * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      2 * C0bound B coupling / (m : ℝ) +
        40 * Real.exp (-(800 * (q : ℝ))) +
        4 * (m : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 400) := by
  have hC₀_ge : 1 / 4 ≤ C0bound B coupling := C0bound_ge_quarter B coupling
  have hC₀_pos : 0 < C0bound B coupling := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_exp_big : 800 * (q : ℝ) ≤ (N : ℝ) * (Lavg ω coupling E N - κ) := by
    have hdiff : (2 / 5 : ℝ) * γ ≤ Lavg ω coupling E N - κ := by
      linarith only [hLN_lb, hκ_ub, hγ0]
    have hN_lb : 2000 * (q : ℝ) / γ ≤ (N : ℝ) := by
      have h1 : 2000 * (q : ℝ) / γ ≤ 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 := by
        rw [div_le_div_iff₀ hγ0 (pow_pos hκ0 2)]
        have hκ2 : κ ^ 2 ≤ γ / 40 := by nlinarith only [hκ0, hκ_ub, hκ1]
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge]
        have ha : 2000 * (q : ℝ) * κ ^ 2 ≤ 50 * (q : ℝ) * γ := by nlinarith only [hκ2, hq0]
        have hb : 50 * (q : ℝ) * γ ≤ 200 * C0bound B coupling * (q : ℝ) * γ := by
          have h1 : 50 * (q : ℝ) ≤ 200 * C0bound B coupling * (q : ℝ) := by
            nlinarith only [hC₀_ge, hq0]
          exact mul_le_mul_of_nonneg_right h1 hγ0.le
        linarith only [ha, hb]
      linarith only [h1, hN]
    have hmul := mul_le_mul hN_lb hdiff (by positivity) hNpos.le
    have hcancel : 2000 * (q : ℝ) / γ * ((2 / 5 : ℝ) * γ) = 800 * (q : ℝ) := by
      field_simp [hγ0.ne']; ring
    linarith only [hmul, hcancel]
  have hN_exp5 : 5 ≤ (N : ℝ) * (Lavg ω coupling E N - κ) := by linarith only [hN_exp_big, hq_ge]
  have hldt1 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN
  have hN2 : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ ((2 * N : ℕ) : ℝ) := by
    push_cast; linarith only [hN, hNpos]
  have hldt2 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN2
  obtain ⟨G, hGm, hGsub, hG_good, hvol_bad⟩ :=
    exists_shifted_good_set ω coupling E N m (by positivity) hldt1 hldt2
  have hav := avalanche_integral_bound hE hN1 hm hκ0 hγ0 hLN_lb hδ_ub hκ_ub hN_exp5
    hGm hGsub hG_good
  have hexp_term : 40 / ((N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ))) ≤
      40 * Real.exp (-(800 * (q : ℝ))) := by
    have h1 : Real.exp (800 * (q : ℝ)) ≤
        (N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ)) := by
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      calc Real.exp (800 * (q : ℝ)) = 1 * Real.exp (800 * (q : ℝ)) := (one_mul _).symm
        _ ≤ (N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ)) :=
            mul_le_mul hN1R (Real.exp_le_exp.mpr hN_exp_big) (by positivity) hNpos.le
    rw [div_le_iff₀ (by positivity)]
    calc (40 : ℝ) = 40 * Real.exp (-(800 * (q : ℝ))) * Real.exp (800 * (q : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 40 * Real.exp (-(800 * (q : ℝ))) *
            ((N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ))) := by gcongr
  have hbad_term : 2 * C0bound B coupling * volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤
      4 * (m : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 400) := by
    have h1 := mul_le_mul_of_nonneg_left hvol_bad (by linarith only [hC₀_pos] :
      (0 : ℝ) ≤ 2 * C0bound B coupling)
    have hrew : 2 * C0bound B coupling * (2 * (m : ℝ) * Real.exp (-(κ * (q : ℝ)) / 400)) =
        4 * (m : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 400) := by ring
    exact h1.trans_eq hrew
  exact hav.trans (add_le_add (add_le_add le_rfl hexp_term) hbad_term)

/-- **BJ02 Lemma 8 (Liouville Jump via Shrunken Good Set):** when `q ∣ N`, `j N (a / q) ∈ ℤ`, so
`exists_shrunken_good_set` removes the factor of `m` from `exp (-κ q / 400)`. -/
private theorem avalanche_liouville_jump {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ ^ 2 * (q : ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N m : ℕ} (hm : 2 ≤ m) (hdvd : q ∣ N)
    (hN : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16)
    {η : ℝ} (hη0 : 0 < η) (hη_ge : (m : ℝ) * (N : ℝ) * |ω - (a : ℝ) / q| ≤ η) :
    |Lavg ω coupling E (m * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      2 * C0bound B coupling / (m : ℝ) +
        40 * Real.exp (-(800 * (q : ℝ))) +
        2 * C0bound B coupling * (2 * Real.exp (-(κ * (q : ℝ)) / 400) + 50 * (N : ℝ) * η) := by
  set C₀ : ℝ := C0bound B coupling
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge]
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_exp_big : 800 * (q : ℝ) ≤ (N : ℝ) * (Lavg ω coupling E N - κ) := by
    have hdiff : (2 / 5 : ℝ) * γ ≤ Lavg ω coupling E N - κ := by
      linarith only [hLN_lb, hκ_ub, hγ0]
    have hN_lb : 2000 * (q : ℝ) / γ ≤ (N : ℝ) := by
      have h1 : 2000 * (q : ℝ) / γ ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [div_le_div_iff₀ hγ0 (pow_pos hκ0 2)]
        have hκ2 : κ ^ 2 ≤ γ / 40 := by nlinarith only [hκ0, hκ_ub, hκ1]
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge]
        have ha : 2000 * (q : ℝ) * κ ^ 2 ≤ 50 * (q : ℝ) * γ := by nlinarith only [hκ2, hq0]
        have hb : 50 * (q : ℝ) * γ ≤ 200 * C₀ * (q : ℝ) * γ := by
          have h1 : 50 * (q : ℝ) ≤ 200 * C₀ * (q : ℝ) := by nlinarith only [hC₀_ge, hq0]
          exact mul_le_mul_of_nonneg_right h1 hγ0.le
        linarith only [ha, hb]
      linarith only [h1, hN]
    have hmul := mul_le_mul hN_lb hdiff (by positivity) hNpos.le
    have hcancel : 2000 * (q : ℝ) / γ * ((2 / 5 : ℝ) * γ) = 800 * (q : ℝ) := by
      field_simp [hγ0.ne']; ring
    linarith only [hmul, hcancel]
  have hN_exp5 : 5 ≤ (N : ℝ) * (Lavg ω coupling E N - κ) := by linarith only [hN_exp_big, hq_ge]
  obtain ⟨c, hcN⟩ := hdvd
  obtain ⟨G, hGm, hGsub, hG_nbhd, hG_vol⟩ :=
    exists_shrunken_good_set ω coupling E hN1 hκ0 hη0
  have hG_good : ∀ x ∈ G,
      (∀ j : Fin m,
        |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E N‖ / (N : ℝ) -
          Lavg ω coupling E N| ≤ κ) ∧
      (∀ j : Fin (m - 1),
        |Real.log ‖almostMathieuCocycle ω coupling (x + (j.1 : ℝ) * (N : ℝ) * ω) E (2 * N)‖ /
          ((2 * N : ℕ) : ℝ) - Lavg ω coupling E (2 * N)| ≤ κ) := by
    intro x hx
    have hshift_lt : ∀ j : ℕ, j < m →
        ∃ k : ℤ, |(x + (j : ℝ) * (N : ℝ) * ω) - x - (k : ℝ)| < η := fun j hj => by
      refine ⟨(j : ℤ) * (c : ℤ) * a, ?_⟩
      have hrew : (x + (j : ℝ) * (N : ℝ) * ω) - x - (((j : ℤ) * (c : ℤ) * a : ℤ) : ℝ) =
          (j : ℝ) * (N : ℝ) * (ω - (a : ℝ) / (q : ℝ)) := by
        rw [hcN]; push_cast; field_simp [hq_pos.ne']; ring
      rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hNpos]
      by_cases hδ0 : |ω - (a : ℝ) / (q : ℝ)| = 0
      · rw [hδ0, mul_zero]; exact hη0
      · have hδpos : 0 < |ω - (a : ℝ) / (q : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ0)
        have hjlt : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
        calc (j : ℝ) * (N : ℝ) * |ω - (a : ℝ) / (q : ℝ)|
            < (m : ℝ) * (N : ℝ) * |ω - (a : ℝ) / (q : ℝ)| := by gcongr
          _ ≤ η := hη_ge
    exact ⟨fun j => (hG_nbhd x hx _ (hshift_lt j.1 j.2)).1,
      fun j => (hG_nbhd x hx _ (hshift_lt j.1 (by omega))).2⟩
  have hav := avalanche_integral_bound hE hN1 hm hκ0 hγ0 hLN_lb hδ_ub hκ_ub hN_exp5
    hGm hGsub hG_good
  have hldt1 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN
  have hN2 : 200 * C₀ * (q : ℝ) / κ ^ 2 ≤ ((2 * N : ℕ) : ℝ) := by
    push_cast; linarith only [hN, hNpos]
  have hldt2 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN2
  have hvol_le : volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤
      2 * Real.exp (-(κ * (q : ℝ)) / 400) + 50 * (N : ℝ) * η := by
    linarith only [hG_vol, hldt1, hldt2]
  have hexp_term : 40 / ((N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ))) ≤
      40 * Real.exp (-(800 * (q : ℝ))) := by
    have h1 : Real.exp (800 * (q : ℝ)) ≤
        (N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ)) := by
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      calc Real.exp (800 * (q : ℝ)) = 1 * Real.exp (800 * (q : ℝ)) := (one_mul _).symm
        _ ≤ (N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ)) :=
            mul_le_mul hN1R (Real.exp_le_exp.mpr hN_exp_big) (by positivity) hNpos.le
    rw [div_le_iff₀ (by positivity)]
    calc (40 : ℝ) = 40 * Real.exp (-(800 * (q : ℝ))) * Real.exp (800 * (q : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 40 * Real.exp (-(800 * (q : ℝ))) *
            ((N : ℝ) * Real.exp ((N : ℝ) * (Lavg ω coupling E N - κ))) := by gcongr
  have hbad_term : 2 * C₀ * volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤
      2 * C₀ * (2 * Real.exp (-(κ * (q : ℝ)) / 400) + 50 * (N : ℝ) * η) :=
    mul_le_mul_of_nonneg_left hvol_le (by positivity)
  linarith only [hav, hexp_term, hbad_term]

/-- Elementary step bound for one exact-multiplier jump by `D = ⌈exp (κ q / 1600)⌉`:
gives both `|L_{D N} - (2 L_{2 N} - L_N)| ≤ 200 C₀ exp (-κ q / 1600)` and
`0 ≤ L_{D N} - L_{2 D N} ≤ 600 C₀ exp (-κ q / 1600)`. -/
private theorem avalanche_step_D {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ ^ 2 * (q : ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N : ℕ} (hN : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16) :
    let D : ℕ := Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
    2 ≤ D ∧
    |Lavg ω coupling E (D * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      200 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ∧
    Lavg ω coupling E (D * N) - Lavg ω coupling E (2 * (D * N)) ≤
      600 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) := by
  intro D
  set C₀ : ℝ := C0bound B coupling
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hD_ge_exp : Real.exp (κ * (q : ℝ) / 1600) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le_exp : (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := by
    have h1 : (1 : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1 : ℝ) < Real.exp (κ * (q : ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have hD_gt1 : (1 : ℝ) < (D : ℝ) := lt_of_lt_of_le hgt hD_ge_exp
    have hD_gt1N : 1 < D := by exact_mod_cast hD_gt1
    omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have h1 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hD2 hN hLN_lb hδ_ub
  have h2 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub
    (by omega : 2 ≤ 2 * D) hN hLN_lb hδ_ub
  have hterm1 : 2 * C₀ / (D : ℝ) ≤ 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
    rw [div_le_iff₀ hDpos]
    calc 2 * C₀ = 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) * Real.exp (κ * (q : ℝ) / 1600) := by
          rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) * (D : ℝ) := by gcongr
  have hterm2 : 40 * Real.exp (-(800 * (q : ℝ))) ≤
      160 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
    have hexp : Real.exp (-(800 * (q : ℝ))) ≤ Real.exp (-(κ * (q : ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
    have h40 : (40 : ℝ) ≤ 160 * C₀ := by linarith only [hC₀_ge]
    exact mul_le_mul h40 hexp (by positivity) (by positivity)
  have hterm3 : 4 * (D : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) ≤
      8 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
    calc 4 * (D : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400)
        ≤ 4 * (2 * Real.exp (κ * (q : ℝ) / 1600)) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) := by
          gcongr
      _ = 8 * C₀ * Real.exp (-(3 * (κ * (q : ℝ))) / 1600) := by
          rw [show 4 * (2 * Real.exp (κ * (q : ℝ) / 1600)) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) =
            8 * C₀ * (Real.exp (κ * (q : ℝ) / 1600) * Real.exp (-(κ * (q : ℝ)) / 400)) by ring,
            ← Real.exp_add]
          congr 2; ring
      _ ≤ 8 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hκq_ge])) (by positivity)
  have hbound1 : |Lavg ω coupling E (D * N) -
      (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      200 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
    have hsum : 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) +
        160 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) +
        8 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) ≤
        200 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
      have hexp0 : 0 ≤ C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by positivity
      linarith only [hexp0]
    linarith only [h1, hterm1, hterm2, hterm3, hsum]
  have hbound2 : |Lavg ω coupling E (2 * (D * N)) -
      (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      400 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
    rw [show 2 * (D * N) = (2 * D) * N by ring]
    have h2t1 : 2 * C₀ / ((2 * D : ℕ) : ℝ) ≤ 2 * C₀ / (D : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hDpos (by push_cast; linarith only [hDpos])
    have h2t3 : 4 * ((2 * D : ℕ) : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) =
        2 * (4 * (D : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400)) := by push_cast; ring
    have hsum : 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) +
        160 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) +
        2 * (8 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600)) ≤
        400 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
      have hexp0 : 0 ≤ C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by positivity
      linarith only [hexp0]
    linarith only [h2, h2t1, h2t3, hterm1, hterm2, hterm3, hsum]
  refine ⟨hD2, hbound1, ?_⟩
  have htri : |Lavg ω coupling E (D * N) - Lavg ω coupling E (2 * (D * N))| ≤
      |Lavg ω coupling E (D * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| +
      |Lavg ω coupling E (2 * (D * N)) -
        (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| := by
    have h := abs_sub_le (Lavg ω coupling E (D * N))
      (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)
      (Lavg ω coupling E (2 * (D * N)))
    rw [abs_sub_comm (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)] at h
    exact h
  have hle := (le_abs_self _).trans htri
  linarith only [hle, hbound1, hbound2]

/-- **BJ02 Lemma 7 (Iterated Exact-Multiplier Avalanche):** iterating `N → D N` `r ≥ 1` times
at fixed `(a, q)` with `D = ⌈exp (κ q / 1600)⌉`. -/
private theorem avalanche_iterated {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ ^ 2 * (q : ℝ)) (hκ_ub : κ ≤ γ / 40)
    (herr_ub : 600 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ γ / 16)
    {N r : ℕ} (hr : 1 ≤ r)
    (hN : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hδ0 : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16)
    (hLN_lb : γ / 2 + 2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
      1400 * (r : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ≤
        Lavg ω coupling E N) :
    let D : ℕ := Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
    |Lavg ω coupling E (D ^ r * N) - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        1400 * (r : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ∧
    Lavg ω coupling E (D ^ r * N) - Lavg ω coupling E (2 * (D ^ r * N)) ≤
      600 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) := by
  intro D
  set C₀ : ℝ := C0bound B coupling
  set e0 : ℝ := 200 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
  have he0_nn : 0 ≤ e0 := by positivity
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hD2 : 2 ≤ D := by
    have hgt : (1 : ℝ) < Real.exp (κ * (q : ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h1 : (1 : ℝ) < (D : ℝ) := lt_of_lt_of_le hgt (Nat.le_ceil _)
    have h2 : 1 < D := by exact_mod_cast h1
    omega
  have hN1 : 1 ≤ N := by
    have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]
        nlinarith only [C0bound_ge_quarter B coupling, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hδ0_nn : 0 ≤ Lavg ω coupling E N - Lavg ω coupling E (2 * N) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hN1)
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ r →
      |Lavg ω coupling E (D ^ k * N) - Lavg ω coupling E N| ≤
        2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) + 7 * (k : ℝ) * e0 ∧
      Lavg ω coupling E (D ^ k * N) - Lavg ω coupling E (2 * (D ^ k * N)) ≤ 3 * e0 := by
    intro k hk hkr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction j with
    | zero =>
      rw [zero_add, pow_one]
      have hLN0 : γ / 2 ≤ Lavg ω coupling E N := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h7 : 0 ≤ 1400 * (r : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by positivity
        linarith only [hLN_lb, hδ0_nn, h7]
      obtain ⟨_, hs1, hs2⟩ := avalanche_step_D hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hN hLN0 hδ0
      refine ⟨?_, by dsimp only [e0]; linarith only [hs2]⟩
      have htri : |Lavg ω coupling E (D * N) - Lavg ω coupling E N| ≤
          |Lavg ω coupling E (D * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| +
          2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) := by
        have hrew : Lavg ω coupling E (D * N) - Lavg ω coupling E N =
            (Lavg ω coupling E (D * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)) -
            2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) := by ring
        rw [hrew]
        have h := abs_sub
          (Lavg ω coupling E (D * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N))
          (2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)))
        rw [abs_of_nonneg
          (show 0 ≤ 2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) by
            linarith only [hδ0_nn])] at h
        exact h
      push_cast; dsimp only [e0]; linarith only [htri, hs1, he0_nn]
    | succ j ih =>
      obtain ⟨ih_drift, ih_δ⟩ := ih (by omega) (by omega)
      set Nk : ℕ := D ^ (j + 1) * N
      have hNk_ge : 200 * C₀ * (q : ℝ) / κ ^ 2 ≤ (Nk : ℝ) := by
        have hle : N ≤ Nk := Nat.le_mul_of_pos_left N (pow_pos (by omega : 0 < D) (j + 1))
        exact hN.trans (by exact_mod_cast hle)
      have hNk_lb : γ / 2 ≤ Lavg ω coupling E Nk := by
        have hkj : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r)
        have h7 : 7 * ((j + 1 : ℕ) : ℝ) * e0 ≤
            1400 * (r : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
          dsimp only [e0]
          have h1 : 7 * ((j + 1 : ℕ) : ℝ) * (200 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600)) =
              1400 * ((j + 1 : ℕ) : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by ring
          rw [h1]; gcongr
        have habs := (abs_le.mp ih_drift).1
        linarith only [hLN_lb, h7, habs]
      have hNk_δ : Lavg ω coupling E Nk - Lavg ω coupling E (2 * Nk) ≤ γ / 16 := by
        have h3 : 3 * e0 = 600 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by dsimp only [e0]; ring
        linarith only [ih_δ, h3, herr_ub]
      obtain ⟨_, hs1, hs2⟩ :=
        avalanche_step_D hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hNk_ge hNk_lb hNk_δ
      have hpow_eq : D ^ (j + 1 + 1) * N = D * Nk := by dsimp only [Nk]; rw [pow_succ']; ring
      rw [hpow_eq]
      have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by omega) _) hN1
      have hδk_nn : 0 ≤ Lavg ω coupling E Nk - Lavg ω coupling E (2 * Nk) :=
        sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hNk1)
      have hstep_drift : |Lavg ω coupling E (D * Nk) - Lavg ω coupling E Nk| ≤ 7 * e0 := by
        have hrew : Lavg ω coupling E (D * Nk) - Lavg ω coupling E Nk =
            (Lavg ω coupling E (D * Nk) - (2 * Lavg ω coupling E (2 * Nk) - Lavg ω coupling E Nk)) -
            2 * (Lavg ω coupling E Nk - Lavg ω coupling E (2 * Nk)) := by ring
        rw [hrew]
        have h := abs_sub
          (Lavg ω coupling E (D * Nk) - (2 * Lavg ω coupling E (2 * Nk) - Lavg ω coupling E Nk))
          (2 * (Lavg ω coupling E Nk - Lavg ω coupling E (2 * Nk)))
        rw [abs_of_nonneg
          (show 0 ≤ 2 * (Lavg ω coupling E Nk - Lavg ω coupling E (2 * Nk)) by
            linarith only [hδk_nn])] at h
        dsimp only [e0] at ih_δ ⊢
        linarith only [h, hs1, ih_δ]
      have htri : |Lavg ω coupling E (D * Nk) - Lavg ω coupling E N| ≤
          |Lavg ω coupling E (D * Nk) - Lavg ω coupling E Nk| +
          |Lavg ω coupling E Nk - Lavg ω coupling E N| := abs_sub_le _ _ _
      refine ⟨?_, by dsimp only [e0]; linarith only [hs2]⟩
      push_cast at ih_drift ⊢
      linarith only [htri, hstep_drift, ih_drift]
  obtain ⟨h1, h2⟩ := hind r hr le_rfl
  dsimp only [e0] at h1 h2
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

end AvalancheSteps

/-! ## Section 2: Multi-Scale Approximation (Proposition 9) and Joint Continuity (Theorem 1) -/

section Continuity

/-- Monotonicity of `200 * C₀ * q / κ² ≤ exp (q / 20)` in `q` for `q ≥ 20`. -/
private theorem exp_div_20_mono {A : ℝ} (_hA : 0 ≤ A) {q q' : ℕ} (hq20 : 20 ≤ q) (hqq' : q ≤ q')
    (h : A * (q : ℝ) ≤ Real.exp ((q : ℝ) / 20)) :
    A * (q' : ℝ) ≤ Real.exp ((q' : ℝ) / 20) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq20R : (20 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq20
  have hqq'R : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq'
  have hratio : (q' : ℝ) / (q : ℝ) ≤ Real.exp (((q' : ℝ) - (q : ℝ)) / 20) := by
    have h1 := Real.add_one_le_exp (((q' : ℝ) - (q : ℝ)) / 20)
    have h2 : ((q' : ℝ) - (q : ℝ)) / (q : ℝ) ≤ ((q' : ℝ) - (q : ℝ)) / 20 :=
      div_le_div_of_nonneg_left (by linarith only [hqq'R]) (by norm_num) hq20R
    have h3 : (q' : ℝ) / (q : ℝ) = ((q' : ℝ) - (q : ℝ)) / (q : ℝ) + 1 := by
      field_simp [hqpos.ne']; ring
    linarith only [h1, h2, h3]
  calc A * (q' : ℝ) = (A * (q : ℝ)) * ((q' : ℝ) / (q : ℝ)) := by field_simp [hqpos.ne']
    _ ≤ Real.exp ((q : ℝ) / 20) * Real.exp (((q' : ℝ) - (q : ℝ)) / 20) :=
        mul_le_mul h hratio (by positivity) (by positivity)
    _ = Real.exp ((q' : ℝ) / 20) := by rw [← Real.exp_add]; congr 1; ring

/-- Scale-invariant threshold package for Proposition 9 (all conditions are monotone in `q`). -/
private structure ScaleThresholds (B coupling κ γ : ℝ) (q : ℕ) : Prop where
  hqκ : 1000 ≤ κ ^ 2 * (q : ℝ)
  hq_exp : (10 : ℝ) ^ 9 * C0bound B coupling / κ ≤ Real.exp (κ * (q : ℝ) / 3200)
  hq_lin : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ Real.exp ((q : ℝ) / 20)
  hq_small : Real.exp (-(κ * (q : ℝ)) / 6400) ≤ min (1 / 2) (γ / 16)

private theorem ScaleThresholds.mono {B coupling κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q q' : ℕ} (hqq' : q ≤ q') (ht : ScaleThresholds B coupling κ γ q) :
    ScaleThresholds B coupling κ γ q' := by
  have hqq'R : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq'
  have hq_ge : 1000 ≤ (q : ℝ) := by
    have h1 : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
    nlinarith only [hκ0, hκ1, h1]
  have hq20 : 20 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (20 : ℝ) ≤ (q : ℝ))
  have hC₀_pos : 0 < C0bound B coupling :=
    lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [ht.hqκ, hqq'R, hκ0]
  · exact ht.hq_exp.trans (Real.exp_le_exp.mpr (by nlinarith only [hκ0, hqq'R]))
  · have hlin := exp_div_20_mono (A := 200 * C0bound B coupling / κ ^ 2) (by positivity) hq20 hqq'
      (by have := ht.hq_lin; rw [show 200 * C0bound B coupling / κ ^ 2 * (q : ℝ) =
        200 * C0bound B coupling * (q : ℝ) / κ ^ 2 by ring]; exact this)
    rwa [show 200 * C0bound B coupling / κ ^ 2 * (q' : ℝ) =
      200 * C0bound B coupling * (q' : ℝ) / κ ^ 2 by ring] at hlin
  · exact (Real.exp_le_exp.mpr (by nlinarith only [hκ0, hqq'R])).trans ht.hq_small

/-- Minimal power `r ≥ 1` with `T ≤ D ^ r * N` satisfies `r ≤ Rmax` and `D ^ (r - 1) * N < T`
whenever `r ≥ 2`. -/
private theorem exists_min_pow_ge {D N Rmax : ℕ} {T : ℝ} (_hD : 2 ≤ D) (_hN : 1 ≤ N)
    (hreach : T ≤ ((D ^ Rmax * N : ℕ) : ℝ)) (hRmax : 1 ≤ Rmax) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Rmax ∧ T ≤ ((D ^ r * N : ℕ) : ℝ) ∧
      (r = 1 ∨ ((D ^ (r - 1) * N : ℕ) : ℝ) < T) := by
  classical
  have hex : ∃ r : ℕ, 1 ≤ r ∧ T ≤ ((D ^ r * N : ℕ) : ℝ) := ⟨Rmax, hRmax, hreach⟩
  let r := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_le : r ≤ Rmax := Nat.find_min' hex ⟨hRmax, hreach⟩
  refine ⟨r, hr_spec.1, hr_le, hr_spec.2, ?_⟩
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  · right
    by_contra hge
    push Not at hge
    have hmin := Nat.find_min hex (show r - 1 < r by omega)
    exact hmin ⟨by omega, hge⟩

/-- For any `ScaleThresholds`, `1400 * R * C₀ * exp (-κ q / 1600) ≤ (1/30) exp (-κ q / 6400)`
whenever `R ≤ 20000 / κ + 2`. -/
private theorem iterated_err_le_scale_err {B coupling κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q : ℕ} (ht : ScaleThresholds B coupling κ γ q) {r : ℕ} (hr : (r : ℝ) ≤ 20000 / κ + 2) :
    1400 * (r : ℝ) * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ≤
      (1 / 30 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B coupling
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hr_ub : (r : ℝ) ≤ 20002 / κ := by
    have h2 : (2 : ℝ) ≤ 2 / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    have hsplit : 20000 / κ + 2 / κ = 20002 / κ := by ring
    linarith only [hr, h2, hsplit]
  have hcoeff : 1400 * (r : ℝ) * C₀ ≤ (1 / 30 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) := by
    have h1 : 1400 * (r : ℝ) * C₀ ≤ 1400 * (20002 / κ) * C₀ := by gcongr
    have h2 : 1400 * (20002 / κ) * C₀ = 28002800 * (C₀ / κ) := by ring
    have h3 : (1 / 30 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) = ((10 : ℝ) ^ 9 / 30) * (C₀ / κ) := by ring
    have hCκ : 0 ≤ C₀ / κ := by positivity
    linarith only [h1, h2, h3, hCκ]
  have hexp_split : Real.exp (-(κ * (q : ℝ)) / 1600) =
      Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkill : ((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q : ℝ)) / 3200) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right ht.hq_exp
      (Real.exp_pos (-(κ * (q : ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q : ℝ) / 3200 + -(κ * (q : ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h1
    exact h1
  have hexp_mono : Real.exp (-(κ * (q : ℝ)) / 3200) ≤ Real.exp (-(κ * (q : ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  calc 1400 * (r : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600)
      ≤ ((1 / 30 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ)) *
          (Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200)) := by
        rw [← hexp_split]; gcongr
    _ = (1 / 30 : ℝ) * (((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q : ℝ)) / 3200)) *
          Real.exp (-(κ * (q : ℝ)) / 3200) := by ring
    _ ≤ (1 / 30 : ℝ) * 1 * Real.exp (-(κ * (q : ℝ)) / 6400) := by gcongr
    _ = (1 / 30 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by ring

/-- Helper: single-step `600 * C₀ * exp (-κ q / 1600) ≤ (1/100) exp (-κ q / 6400)`. -/
private theorem step_err_le_scale_err {B coupling κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q : ℕ} (ht : ScaleThresholds B coupling κ γ q) :
    600 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
  have hcoeff : 600 * C0bound B coupling ≤
      (1 / 100 : ℝ) * ((10 : ℝ) ^ 9 * C0bound B coupling / κ) := by
    have hC₀_pos : 0 < C0bound B coupling :=
      lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
    have h1κ : C0bound B coupling ≤ C0bound B coupling / κ := by
      rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
    have hrew : (1 / 100 : ℝ) * ((10 : ℝ) ^ 9 * C0bound B coupling / κ) =
        10 ^ 7 * (C0bound B coupling / κ) := by ring
    linarith only [h1κ, hC₀_pos, hrew]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hexp_split : Real.exp (-(κ * (q : ℝ)) / 1600) =
      Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkill : ((10 : ℝ) ^ 9 * C0bound B coupling / κ) * Real.exp (-(κ * (q : ℝ)) / 3200) ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right ht.hq_exp (Real.exp_pos (-(κ * (q : ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q : ℝ) / 3200 + -(κ * (q : ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h'
    exact h'
  have hexp_mono : Real.exp (-(κ * (q : ℝ)) / 3200) ≤ Real.exp (-(κ * (q : ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  calc 600 * C0bound B coupling * Real.exp (-(κ * (q : ℝ)) / 1600)
      ≤ ((1 / 100 : ℝ) * ((10 : ℝ) ^ 9 * C0bound B coupling / κ)) *
          (Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200)) := by
        rw [← hexp_split]; gcongr
    _ = (1 / 100 : ℝ) * (((10 : ℝ) ^ 9 * C0bound B coupling / κ) *
          Real.exp (-(κ * (q : ℝ)) / 3200)) * Real.exp (-(κ * (q : ℝ)) / 3200) := by ring
    _ ≤ (1 / 100 : ℝ) * 1 * Real.exp (-(κ * (q : ℝ)) / 6400) := by gcongr
    _ = (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by ring

/-- Helper: one divisibility jump `N → m₀ * N` with `m₀ = q * ⌈exp (κ q / 1600)⌉` so
`q ∣ m₀ * N`. -/
private theorem avalanche_div_jump {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    (ht : ScaleThresholds B coupling κ γ q)
    {N : ℕ} (hN : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 16) :
    let m₀ : ℕ := q * Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
    q ∣ m₀ * N ∧
    (m₀ : ℝ) ≤ 2 * (q : ℝ) * Real.exp (κ * (q : ℝ) / 1600) ∧
    |Lavg ω coupling E (m₀ * N) - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ∧
    Lavg ω coupling E (m₀ * N) - Lavg ω coupling E (2 * (m₀ * N)) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
  intro m₀
  set C₀ : ℝ := C0bound B coupling
  set D : ℕ := Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge]
  have hD_ge_exp : Real.exp (κ * (q : ℝ) / 1600) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le_exp : (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := by
    have h1 : (1 : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1 : ℝ) < Real.exp (κ * (q : ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h1 : (1 : ℝ) < (D : ℝ) := lt_of_lt_of_le hgt hD_ge_exp
    have h2 : 1 < D := by exact_mod_cast h1
    omega
  have hq2 : 2 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (2 : ℝ) ≤ (q : ℝ))
  have hm0_2 : 2 ≤ m₀ := by dsimp only [m₀]; nlinarith only [hq2, hD2]
  have hm0_ub : (m₀ : ℝ) ≤ 2 * (q : ℝ) * Real.exp (κ * (q : ℝ) / 1600) := by
    dsimp only [m₀]; push_cast
    have := mul_le_mul_of_nonneg_left hD_le_exp hqpos.le
    linarith only [this]
  have hm0_lb : Real.exp (κ * (q : ℝ) / 1600) ≤ (m₀ : ℝ) := by
    dsimp only [m₀]; push_cast
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge]
    nlinarith only [h1, hD_ge_exp]
  have h1 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub hm0_2 hN hLN_lb hδ_ub
  have h2 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
    (by omega : 2 ≤ 2 * m₀) hN hLN_lb hδ_ub
  -- Key elementary bound `q * exp (-κ q / 1600) ≤ 1600 / κ`.
  have hq_exp_bound : (q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ 1600 / κ := by
    have hlin := Real.add_one_le_exp (κ * (q : ℝ) / 1600)
    have hpos : κ * (q : ℝ) / 1600 ≤ Real.exp (κ * (q : ℝ) / 1600) := by linarith only [hlin]
    rw [le_div_iff₀ hκ0]
    have hmul := mul_le_mul_of_nonneg_right hpos (Real.exp_pos (-(κ * (q : ℝ)) / 1600)).le
    rw [← Real.exp_add, show κ * (q : ℝ) / 1600 + -(κ * (q : ℝ)) / 1600 = 0 by ring,
      Real.exp_zero] at hmul
    have hrew : (q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600) * κ =
        1600 * (κ * (q : ℝ) / 1600 * Real.exp (-(κ * (q : ℝ)) / 1600)) := by ring
    linarith only [hmul, hrew]
  have hkill : ((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q : ℝ)) / 3200) ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right ht.hq_exp (Real.exp_pos (-(κ * (q : ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q : ℝ) / 3200 + -(κ * (q : ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h'
    exact h'
  have hexp_mono : Real.exp (-(κ * (q : ℝ)) / 3200) ≤ Real.exp (-(κ * (q : ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  have hterm1 : 2 * C₀ / (m₀ : ℝ) ≤ (1 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    have hm0pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have ha : 2 * C₀ / (m₀ : ℝ) ≤ 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by
      rw [div_le_iff₀ hm0pos]
      calc 2 * C₀ = 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) * Real.exp (κ * (q : ℝ) / 1600) := by
            rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 2 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) * (m₀ : ℝ) := by gcongr
    have hb := step_err_le_scale_err hκ0 hκ1 ht
    have hnn : 0 ≤ C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := by positivity
    linarith only [ha, hb, hnn]
  have hterm2 : 40 * Real.exp (-(800 * (q : ℝ))) ≤
      (1 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    have hexp : Real.exp (-(800 * (q : ℝ))) ≤ Real.exp (-(κ * (q : ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
    have h40 : (40 : ℝ) ≤ 160 * C₀ := by linarith only [hC₀_ge]
    have ha : 40 * Real.exp (-(800 * (q : ℝ))) ≤ 160 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) :=
      mul_le_mul h40 hexp (by positivity) (by positivity)
    have hb : 160 * C₀ ≤ (1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) := by
      have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
      have hrew : (1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) = 10 ^ 6 * (C₀ / κ) := by ring
      linarith only [h1κ, hC₀_pos, hrew]
    have hexp_split : Real.exp (-(κ * (q : ℝ)) / 1600) =
        Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 40 * Real.exp (-(800 * (q : ℝ)))
        ≤ 160 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) := ha
      _ ≤ ((1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ)) *
            (Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 3200)) := by
          rw [← hexp_split]; gcongr
      _ = (1 / 1000 : ℝ) * (((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q : ℝ)) / 3200)) *
            Real.exp (-(κ * (q : ℝ)) / 3200) := by ring
      _ ≤ (1 / 1000 : ℝ) * 1 * Real.exp (-(κ * (q : ℝ)) / 6400) := by gcongr
      _ = (1 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by ring
  have hterm3 : 4 * (m₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) ≤
      (1 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    have ha : 4 * (m₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) ≤
        8 * C₀ * ((q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600)) *
          Real.exp (-(κ * (q : ℝ)) / 800) := by
      calc 4 * (m₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400)
          ≤ 4 * (2 * (q : ℝ) * Real.exp (κ * (q : ℝ) / 1600)) * C₀ *
              Real.exp (-(κ * (q : ℝ)) / 400) := by gcongr
        _ = 8 * C₀ * ((q : ℝ) * (Real.exp (κ * (q : ℝ) / 1600) *
              Real.exp (-(κ * (q : ℝ)) / 400))) := by ring
        _ = 8 * C₀ * ((q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600)) *
              Real.exp (-(κ * (q : ℝ)) / 800) := by
            have hrhs : 8 * C₀ * ((q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600)) *
                Real.exp (-(κ * (q : ℝ)) / 800) =
                8 * C₀ * ((q : ℝ) * (Real.exp (-(κ * (q : ℝ)) / 1600) *
                  Real.exp (-(κ * (q : ℝ)) / 800))) := by ring
            rw [hrhs, ← Real.exp_add, ← Real.exp_add]
            congr 3; ring
    have hb : 8 * C₀ * ((q : ℝ) * Real.exp (-(κ * (q : ℝ)) / 1600)) ≤
        (1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) := by
      have h' := mul_le_mul_of_nonneg_left hq_exp_bound (by positivity : (0 : ℝ) ≤ 8 * C₀)
      have hrew : 8 * C₀ * (1600 / κ) = 12800 * (C₀ / κ) := by ring
      have hrew2 : (1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) = 1000000 * (C₀ / κ) := by ring
      have hCκ : 0 ≤ C₀ / κ := by positivity
      linarith only [h', hrew, hrew2, hCκ]
    have hsplit : Real.exp (-(κ * (q : ℝ)) / 800) ≤
        Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hκq_ge])
    calc 4 * (m₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400)
        ≤ ((1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ)) * Real.exp (-(κ * (q : ℝ)) / 800) :=
          ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
      _ ≤ ((1 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ)) *
            (Real.exp (-(κ * (q : ℝ)) / 3200) * Real.exp (-(κ * (q : ℝ)) / 6400)) := by gcongr
      _ = (1 / 1000 : ℝ) * (((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q : ℝ)) / 3200)) *
            Real.exp (-(κ * (q : ℝ)) / 6400) := by ring
      _ ≤ (1 / 1000 : ℝ) * 1 * Real.exp (-(κ * (q : ℝ)) / 6400) := by gcongr
      _ = (1 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by ring
  have hb1 : |Lavg ω coupling E (m₀ * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      (3 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    linarith only [h1, hterm1, hterm2, hterm3]
  have hb2 : |Lavg ω coupling E (2 * (m₀ * N)) -
      (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| ≤
      (6 / 1000 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    rw [show 2 * (m₀ * N) = (2 * m₀) * N by ring]
    have hm0pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have h2t1 : 2 * C₀ / ((2 * m₀ : ℕ) : ℝ) ≤ 2 * C₀ / (m₀ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm0pos (by push_cast; linarith only [hm0pos])
    have h2t3 : 4 * ((2 * m₀ : ℕ) : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400) =
        2 * (4 * (m₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 400)) := by push_cast; ring
    have he_nn : 0 ≤ Real.exp (-(κ * (q : ℝ)) / 6400) := by positivity
    linarith only [h2, h2t1, h2t3, hterm1, hterm2, hterm3, he_nn]
  have hN1 : 1 ≤ N := by
    have h1' : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1'
  have hδ_nn : 0 ≤ Lavg ω coupling E N - Lavg ω coupling E (2 * N) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hN1)
  have hdrift : |Lavg ω coupling E (m₀ * N) - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    have hrew : Lavg ω coupling E (m₀ * N) - Lavg ω coupling E N =
        (Lavg ω coupling E (m₀ * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)) -
        2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) := by ring
    rw [hrew]
    have h := abs_sub
      (Lavg ω coupling E (m₀ * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N))
      (2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)))
    rw [abs_of_nonneg
      (show 0 ≤ 2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) by
        linarith only [hδ_nn])] at h
    have he_nn : 0 ≤ Real.exp (-(κ * (q : ℝ)) / 6400) := by positivity
    linarith only [h, hb1, he_nn]
  have hδ_next : Lavg ω coupling E (m₀ * N) - Lavg ω coupling E (2 * (m₀ * N)) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
    have htri : |Lavg ω coupling E (m₀ * N) - Lavg ω coupling E (2 * (m₀ * N))| ≤
        |Lavg ω coupling E (m₀ * N) - (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| +
        |Lavg ω coupling E (2 * (m₀ * N)) -
          (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)| := by
      have h := abs_sub_le (Lavg ω coupling E (m₀ * N))
        (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)
        (Lavg ω coupling E (2 * (m₀ * N)))
      rw [abs_sub_comm (2 * Lavg ω coupling E (2 * N) - Lavg ω coupling E N)] at h
      exact h
    have he_nn : 0 ≤ Real.exp (-(κ * (q : ℝ)) / 6400) := by positivity
    linarith only [(le_abs_self _).trans htri, hb1, hb2, he_nn]
  exact ⟨⟨D * N, by dsimp only [m₀]; ring⟩, hm0_ub, hdrift, hδ_next⟩

/-- Advancing-scale conclusion of a single Bourgain–Jitomirskaya Proposition 9 step. -/
private def Prop9Next (ω coupling E B κ : ℝ) (q N : ℕ) : Prop :=
  ∃ (a' : ℤ) (q' N' : ℕ),
    2 * q ≤ q' ∧
    Int.gcd a' q' = 1 ∧
    |ω - (a' : ℝ) / q'| < 1 / ((q' : ℝ) ^ 2) ∧
    200 * C0bound B coupling * (q' : ℝ) / κ ^ 2 ≤ (N' : ℝ) ∧
    (N' : ℝ) ≤ Real.exp ((q' : ℝ) / 10) ∧
    |Lavg ω coupling E N' - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 5 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ∧
    Lavg ω coupling E N' - Lavg ω coupling E (2 * N') ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400)

/-- Case I of `prop9_step`: `exp q < q₁ ≤ exp (10 q)`. Jump `N → D^r N` via Lemma 7 at `(a, q)`. -/
private theorem prop9_step_case1 {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a : ℤ} {q N : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    (ht : ScaleThresholds B coupling κ γ q)
    (hN_lo : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ Real.exp ((q : ℝ) / 10))
    (hLN_lb : (5 / 8 : ℝ) * γ ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 32)
    {a₁ : ℤ} {q₁ : ℕ} (hq_le_q₁ : q ≤ q₁) (hq₁_exp : (q₁ : ℝ) ≤ Real.exp (10 * (q : ℝ)))
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁ : ℝ) / q₁| < 1 / ((q₁ : ℝ) ^ 2))
    (hcase1 : Real.exp (q : ℝ) < (q₁ : ℝ)) :
    Prop9Next ω coupling E B κ q N := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  set δ0 : ℝ := Lavg ω coupling E N - Lavg ω coupling E (2 * N)
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN_lo]
    exact_mod_cast h1
  have herr_q : 600 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [h1, hEq_γ, hEq_pos]
  have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  set D : ℕ := Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
  have hD_ge_exp : Real.exp (κ * (q : ℝ) / 1600) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le_exp : (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := by
    have h1 : (1 : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1 : ℝ) < Real.exp (κ * (q : ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h2 : 1 < D := by exact_mod_cast (lt_of_lt_of_le hgt hD_ge_exp)
    omega
  let Rmax : ℕ := Nat.ceil (16000 / κ)
  have hRmax_1 : 1 ≤ Rmax := by
    have : (1 : ℝ) ≤ 16000 / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    exact_mod_cast (this.trans (Nat.le_ceil _))
  have hRmax_ub : (Rmax : ℝ) ≤ 20000 / κ + 2 := by
    have h1 : (Rmax : ℝ) ≤ 16000 / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 0 ≤ 4000 / κ := by positivity
    have h3 : 16000 / κ + 4000 / κ = 20000 / κ := by ring
    linarith only [h1, h2, h3]
  have hreach : 200 * C₀ * (q₁ : ℝ) / κ ^ 2 ≤ ((D ^ Rmax * N : ℕ) : ℝ) := by
    have hDR : Real.exp (10 * (q : ℝ)) ≤ (D : ℝ) ^ Rmax := by
      have h1 : Real.exp ((Rmax : ℝ) * (κ * (q : ℝ) / 1600)) ≤ (D : ℝ) ^ Rmax := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hD_ge_exp Rmax
      have h2 : 10 * (q : ℝ) ≤ (Rmax : ℝ) * (κ * (q : ℝ) / 1600) := by
        have hRge : 16000 / κ ≤ (Rmax : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q : ℝ) / 1600)
        have hcancel : 16000 / κ * (κ * (q : ℝ) / 1600) = 10 * (q : ℝ) := by
          field_simp [hκ0.ne']; ring
        linarith only [hmul, hcancel]
      exact (Real.exp_le_exp.mpr h2).trans h1
    push_cast
    have h1 : (q₁ : ℝ) ≤ (D : ℝ) ^ Rmax * (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge]
      calc (q₁ : ℝ) ≤ Real.exp (10 * (q : ℝ)) := hq₁_exp
        _ ≤ (D : ℝ) ^ Rmax := hDR
        _ = (D : ℝ) ^ Rmax * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) ^ Rmax * (q : ℝ) := by gcongr
    calc 200 * C₀ * (q₁ : ℝ) / κ ^ 2
        ≤ (D : ℝ) ^ Rmax * (200 * C₀ * (q : ℝ) / κ ^ 2) := by
          have hrew : (D : ℝ) ^ Rmax * (200 * C₀ * (q : ℝ) / κ ^ 2) =
              200 * C₀ * ((D : ℝ) ^ Rmax * (q : ℝ)) / κ ^ 2 := by ring
          rw [hrew]; gcongr
      _ ≤ (D : ℝ) ^ Rmax * (N : ℝ) := by gcongr
  obtain ⟨r, hr1, hr_le, hN'_lo, hr_min⟩ := exists_min_pow_ge hD2 hN1 hreach hRmax_1
  have hr_ub : (r : ℝ) ≤ 20000 / κ + 2 :=
    (by exact_mod_cast hr_le : (r : ℝ) ≤ (Rmax : ℝ)).trans hRmax_ub
  have hit_err := iterated_err_le_scale_err hκ0 hκ1 ht hr_ub
  have hLN_av : γ / 2 + 2 * δ0 +
      1400 * (r : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ Lavg ω coupling E N := by
    linarith only [hLN_lb, hδ_ub, hit_err, hEq_γ, hEq_pos]
  obtain ⟨hdrift, hδ_next⟩ := avalanche_iterated hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
    herr_q hr1 hN_lo (by linarith only [hδ_ub, hγ0]) hLN_av
  have h2q : 2 * q ≤ q₁ := by
    have h1 : 2 * (q : ℝ) < (q₁ : ℝ) := by
      have hsq : 2 * (q : ℝ) ≤ Real.exp (q : ℝ) := by
        have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        nlinarith only [h2, hq_ge]
      linarith only [hsq, hcase1]
    have h2 : 2 * q < q₁ := by exact_mod_cast h1
    omega
  have hN'_hi : ((D ^ r * N : ℕ) : ℝ) ≤ Real.exp ((q₁ : ℝ) / 10) := by
    have hD_small : (D : ℝ) ≤ Real.exp ((q₁ : ℝ) / 20) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      have hq₁_gt_q : 20 * (q : ℝ) ≤ (q₁ : ℝ) := by
        have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        nlinarith only [h2, hq_ge, hcase1]
      calc (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := hD_le_exp
        _ ≤ Real.exp 1 * Real.exp (κ * (q : ℝ) / 1600) := by gcongr
        _ = Real.exp (1 + κ * (q : ℝ) / 1600) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((q₁ : ℝ) / 20) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge, hq₁_gt_q])
    rcases hr_min with rfl | hprev_lt
    · rw [pow_one, Nat.cast_mul]
      have hq_le_q1 : (q : ℝ) / 10 ≤ (q₁ : ℝ) / 20 := by
        have h2 : 2 * (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h2q
        linarith only [h2]
      calc (D : ℝ) * (N : ℝ) ≤ Real.exp ((q₁ : ℝ) / 20) * Real.exp ((q : ℝ) / 10) :=
            mul_le_mul hD_small hN_hi (by positivity) (by positivity)
        _ ≤ Real.exp ((q₁ : ℝ) / 20) * Real.exp ((q₁ : ℝ) / 20) := by gcongr
        _ = Real.exp ((q₁ : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    · have hsplit : ((D ^ r * N : ℕ) : ℝ) = (D : ℝ) * ((D ^ (r - 1) * N : ℕ) : ℝ) := by
        have : D ^ r * N = D * (D ^ (r - 1) * N) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr1]
        rw [this, Nat.cast_mul]
      rw [hsplit]
      calc (D : ℝ) * ((D ^ (r - 1) * N : ℕ) : ℝ)
          ≤ Real.exp ((q₁ : ℝ) / 20) * Real.exp ((q₁ : ℝ) / 20) :=
            mul_le_mul hD_small (hprev_lt.le.trans ht₁.hq_lin) (by positivity) (by positivity)
        _ = Real.exp ((q₁ : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨a₁, q₁, D ^ r * N, h2q, hcop₁, happ₁_sq, hN'_lo, hN'_hi, ?_, ?_⟩
  · linarith only [hdrift, hit_err, hEq_pos]
  · have hs := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [hδ_next, hs, hEq_pos]

/-- Subcase IIa of `prop9_step` (`ω = a₁ / q₁` exact rational): jump to `N_div` and send `m → ∞`. -/
private theorem prop9_step_case2a {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N : ℕ} (ht : ScaleThresholds B coupling κ γ q)
    {a₁ : ℤ} {q₁ Ntmp : ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁ : ℝ) / q₁| < 1 / ((q₁ : ℝ) ^ 2))
    (hNtmp_lo : 200 * C0bound B coupling * (q₁ : ℝ) / κ ^ 2 ≤ (Ntmp : ℝ))
    (hLtmp_lb : (11 / 20 : ℝ) * γ ≤ Lavg ω coupling E Ntmp)
    (hδ_tmp_Eq : Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω coupling E Ntmp - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 30 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    (hδ_zero : |ω - (a₁ : ℝ) / (q₁ : ℝ)| = 0) :
    |lyapunovExponent ω coupling E - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 5 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq₁_ge : 1000 ≤ (q₁ : ℝ) := by
    have hqq1 : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
    linarith only [hqq1, hq_ge]
  have hq₁_1 : 1 ≤ q₁ := by
    have h1 : (1 : ℝ) ≤ (q₁ : ℝ) := by linarith only [hq₁_ge]
    exact_mod_cast h1
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hEq₁_le_Eq : Real.exp (-(κ * (q₁ : ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  obtain ⟨hdvd, _, hdiv_drift, hdiv_δ⟩ := avalanche_div_jump hE hcop₁ happ₁_sq
    hκ0 hκ1 hγ0 hκ_ub ht₁ hNtmp_lo (by linarith only [hLtmp_lb, hγ0])
    (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos])
  set m₀ : ℕ := q₁ * Nat.ceil (Real.exp (κ * (q₁ : ℝ) / 1600))
  set Ndiv : ℕ := m₀ * Ntmp
  have hD1_pos : 1 ≤ Nat.ceil (Real.exp (κ * (q₁ : ℝ) / 1600)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos hq₁_1 hD1_pos
  have hNdiv_1 : 1 ≤ Ndiv := Nat.mul_pos hm₀_pos hNtmp1
  have hNdiv_pos : (0 : ℝ) < (Ndiv : ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
  have hNdiv_lo : 200 * C₀ * (q₁ : ℝ) / κ ^ 2 ≤ (Ndiv : ℝ) :=
    hNtmp_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ntmp hm₀_pos)
  have hLdiv_lb : γ / 2 ≤ Lavg ω coupling E Ndiv := by
    have habs := (abs_le.mp hdiv_drift).1
    linarith only [hLtmp_lb, hδ_tmp_Eq, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hδdiv_ub : Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv) ≤ γ / 16 := by
    linarith only [hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos]
  set η : ℝ := Real.exp (-(κ * (q₁ : ℝ)) / 400) / (50 * (Ndiv : ℝ))
  have hη_pos : 0 < η := by positivity
  have hlim_bound : ∀ m : ℕ, 2 ≤ m →
      |Lavg ω coupling E (m * Ndiv) - Lavg ω coupling E Ndiv| ≤
        2 * C₀ / (m : ℝ) +
          (2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) +
            40 * Real.exp (-(800 * (q₁ : ℝ))) +
            6 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400)) := by
    intro m hm
    have hη_ge : (m : ℝ) * (Ndiv : ℝ) * |ω - (a₁ : ℝ) / (q₁ : ℝ)| ≤ η := by
      rw [hδ_zero, mul_zero]; exact hη_pos.le
    have hj := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
      hm hdvd hNdiv_lo hLdiv_lb hδdiv_ub hη_pos hη_ge
    have h50 : 50 * (Ndiv : ℝ) * η = Real.exp (-(κ * (q₁ : ℝ)) / 400) := by
      dsimp only [η]; field_simp [hNdiv_pos.ne']
    rw [h50] at hj
    have hδd_nn : 0 ≤ Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv) :=
      sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hNdiv_1)
    have hrew : Lavg ω coupling E (m * Ndiv) - Lavg ω coupling E Ndiv =
        (Lavg ω coupling E (m * Ndiv) -
          (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)) -
        2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) := by ring
    rw [hrew]
    have htri := abs_sub
      (Lavg ω coupling E (m * Ndiv) -
        (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv))
      (2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)))
    rw [abs_of_nonneg
      (show 0 ≤ 2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) by
        linarith only [hδd_nn])] at htri
    linarith only [htri, hj]
  set B_lim : ℝ :=
    2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) +
      40 * Real.exp (-(800 * (q₁ : ℝ))) +
      6 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400)
  have hL_vs_div : |lyapunovExponent ω coupling E - Lavg ω coupling E Ndiv| ≤ B_lim := by
    have htend1 : Tendsto (fun m : ℕ => |Lavg ω coupling E (m * Ndiv) - Lavg ω coupling E Ndiv|)
        atTop (𝓝 |lyapunovExponent ω coupling E - Lavg ω coupling E Ndiv|) := by
      have hsub : Tendsto (fun m : ℕ => m * Ndiv) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
          hm.trans (Nat.le_mul_of_pos_right m hNdiv_1)⟩
      exact (((tendsto_lyapunovSum_div ω coupling E).comp hsub).sub_const _).abs
    have htend2 : Tendsto (fun m : ℕ => 2 * C₀ / (m : ℝ) + B_lim) atTop (𝓝 (0 + B_lim)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at htend2
    exact le_of_tendsto_of_tendsto htend1 htend2
      (Filter.eventually_atTop.mpr ⟨2, fun m hm => hlim_bound m hm⟩)
  have h40_le : 40 * Real.exp (-(800 * (q₁ : ℝ))) +
      6 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤ (1 / 100 : ℝ) * Eq := by
    have hstep := step_err_le_scale_err hκ0 hκ1 ht₁
    have he1 : Real.exp (-(800 * (q₁ : ℝ))) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
    have he2 : Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hq₁_ge])
    have h40 : (40 : ℝ) ≤ 160 * C₀ := by linarith only [hC₀_ge]
    have h1 : 40 * Real.exp (-(800 * (q₁ : ℝ))) ≤
        160 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) :=
      mul_le_mul h40 he1 (by positivity) (by positivity)
    have h2 : 6 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤
        6 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by gcongr
    have hnn : 0 ≤ C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by positivity
    linarith only [h1, h2, hstep, hEq₁_le_Eq, hnn]
  have htri1 : |lyapunovExponent ω coupling E - Lavg ω coupling E N| ≤
      |lyapunovExponent ω coupling E - Lavg ω coupling E Ndiv| +
      |Lavg ω coupling E Ndiv - Lavg ω coupling E Ntmp| +
      |Lavg ω coupling E Ntmp - Lavg ω coupling E N| := by
    have ha := abs_sub_le (lyapunovExponent ω coupling E) (Lavg ω coupling E Ndiv)
      (Lavg ω coupling E N)
    have hb := abs_sub_le (Lavg ω coupling E Ndiv) (Lavg ω coupling E Ntmp)
      (Lavg ω coupling E N)
    linarith only [ha, hb]
  linarith only [htri1, hL_vs_div, h40_le, hdiv_δ, hdiv_drift, hδ_tmp_Eq, hdrift_tmp,
    hEq₁_le_Eq, hEq_pos]

/-- Subcase IIb-1 of `prop9_step` (`1 / δ ≤ exp (3 q₁)`): jump `Ntmp → D₁^r Ntmp` via Lemma 7. -/
private theorem prop9_step_case2b1 {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N : ℕ} (ht : ScaleThresholds B coupling κ γ q)
    {a₁ : ℤ} {q₁ Ntmp : ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁ : ℝ) / q₁| < 1 / ((q₁ : ℝ) ^ 2))
    (hNtmp_lo : 200 * C0bound B coupling * (q₁ : ℝ) / κ ^ 2 ≤ (Ntmp : ℝ))
    (hNtmp_hi : (Ntmp : ℝ) ≤ Real.exp ((q₁ : ℝ) / 9))
    (hLtmp_lb : (11 / 20 : ℝ) * γ ≤ Lavg ω coupling E Ntmp)
    (hδ_tmp_Eq : Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω coupling E Ntmp - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 30 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    {a' : ℤ} {q' : ℕ} (hcop' : Int.gcd a' q' = 1)
    (happ'_sq : |ω - (a' : ℝ) / q'| < 1 / ((q' : ℝ) ^ 2))
    (hq'_ub : (q' : ℝ) ≤ 3 / |ω - (a₁ : ℝ) / (q₁ : ℝ)|)
    (h10q₁_le_q' : 20 * (q₁ : ℝ) ≤ (q' : ℝ))
    (hδ_pos : 0 < |ω - (a₁ : ℝ) / (q₁ : ℝ)|)
    (hδ_mod : 1 / |ω - (a₁ : ℝ) / (q₁ : ℝ)| ≤ Real.exp (3 * (q₁ : ℝ))) :
    Prop9Next ω coupling E B κ q N := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁ : ℝ) / (q₁ : ℝ)|
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_le_q' : q₁ ≤ q' :=
    (Nat.cast_le (α := ℝ)).mp (by linarith only [h10q₁_le_q', hq₁_ge])
  have h2q_le_q' : 2 * q ≤ q' := by
    have h1 : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [h1, h10q₁_le_q', hq₁_ge])
  have ht' : ScaleThresholds B coupling κ γ q' := ht₁.mono hκ0 hκ1 hq₁_le_q'
  have hEq₁_le_Eq : Real.exp (-(κ * (q₁ : ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  have herr_q₁ : 600 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht₁
    linarith only [h1, hEq₁_le_Eq, hEq_γ, hEq_pos]
  set D₁ : ℕ := Nat.ceil (Real.exp (κ * (q₁ : ℝ) / 1600))
  have hD₁_ge : Real.exp (κ * (q₁ : ℝ) / 1600) ≤ (D₁ : ℝ) := Nat.le_ceil _
  have hD₁_le : (D₁ : ℝ) ≤ 2 * Real.exp (κ * (q₁ : ℝ) / 1600) := by
    have h1 : (1 : ℝ) ≤ Real.exp (κ * (q₁ : ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D₁ : ℝ) ≤ Real.exp (κ * (q₁ : ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD₁2 : 2 ≤ D₁ := by
    have hgt : (1 : ℝ) < Real.exp (κ * (q₁ : ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq₁_ge])
    have h2 : 1 < D₁ := by exact_mod_cast (lt_of_lt_of_le hgt hD₁_ge)
    omega
  have hD₁_small_q' : (D₁ : ℝ) ≤ Real.exp ((q' : ℝ) / 20) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    calc (D₁ : ℝ) ≤ 2 * Real.exp (κ * (q₁ : ℝ) / 1600) := hD₁_le
      _ ≤ Real.exp 1 * Real.exp (κ * (q₁ : ℝ) / 1600) := by gcongr
      _ = Real.exp (1 + κ * (q₁ : ℝ) / 1600) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((q' : ℝ) / 20) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge, h10q₁_le_q'])
  let R₁ : ℕ := Nat.ceil (6400 / κ)
  have hR₁_1 : 1 ≤ R₁ := by
    have : (1 : ℝ) ≤ 6400 / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    exact_mod_cast (this.trans (Nat.le_ceil _))
  have hR₁_ub : (R₁ : ℝ) ≤ 20000 / κ + 2 := by
    have h1 : (R₁ : ℝ) ≤ 6400 / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 0 ≤ 13600 / κ := by positivity
    have h3 : 6400 / κ + 13600 / κ = 20000 / κ := by ring
    linarith only [h1, h2, h3]
  have hreach₁ : 200 * C₀ * (q' : ℝ) / κ ^ 2 ≤ ((D₁ ^ R₁ * Ntmp : ℕ) : ℝ) := by
    have hDR : Real.exp (4 * (q₁ : ℝ)) ≤ (D₁ : ℝ) ^ R₁ := by
      have h1 : Real.exp ((R₁ : ℝ) * (κ * (q₁ : ℝ) / 1600)) ≤ (D₁ : ℝ) ^ R₁ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hD₁_ge R₁
      have h2 : 4 * (q₁ : ℝ) ≤ (R₁ : ℝ) * (κ * (q₁ : ℝ) / 1600) := by
        have hRge : 6400 / κ ≤ (R₁ : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q₁ : ℝ) / 1600)
        have hcancel : 6400 / κ * (κ * (q₁ : ℝ) / 1600) = 4 * (q₁ : ℝ) := by
          field_simp [hκ0.ne']; ring
        linarith only [hmul, hcancel]
      exact (Real.exp_le_exp.mpr h2).trans h1
    have hq'_exp4 : (q' : ℝ) ≤ Real.exp (4 * (q₁ : ℝ)) := by
      have h3 : (3 : ℝ) ≤ Real.exp (q₁ : ℝ) := by
        have := Real.add_one_le_exp (q₁ : ℝ); linarith only [this, hq₁_ge]
      calc (q' : ℝ) ≤ 3 / δ := hq'_ub
        _ = 3 * (1 / δ) := by ring
        _ ≤ Real.exp (q₁ : ℝ) * Real.exp (3 * (q₁ : ℝ)) := by gcongr
        _ = Real.exp (4 * (q₁ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    push_cast
    have h1 : (q' : ℝ) ≤ (D₁ : ℝ) ^ R₁ * (q₁ : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q₁ : ℝ) := by linarith only [hq₁_ge]
      calc (q' : ℝ) ≤ Real.exp (4 * (q₁ : ℝ)) := hq'_exp4
        _ ≤ (D₁ : ℝ) ^ R₁ := hDR
        _ = (D₁ : ℝ) ^ R₁ * 1 := (mul_one _).symm
        _ ≤ (D₁ : ℝ) ^ R₁ * (q₁ : ℝ) := by gcongr
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
    calc 200 * C₀ * (q' : ℝ) / κ ^ 2
        ≤ (D₁ : ℝ) ^ R₁ * (200 * C₀ * (q₁ : ℝ) / κ ^ 2) := by
          have hrew : (D₁ : ℝ) ^ R₁ * (200 * C₀ * (q₁ : ℝ) / κ ^ 2) =
              200 * C₀ * ((D₁ : ℝ) ^ R₁ * (q₁ : ℝ)) / κ ^ 2 := by ring
          rw [hrew]; gcongr
      _ ≤ (D₁ : ℝ) ^ R₁ * (Ntmp : ℝ) := by gcongr
  obtain ⟨r₁, hr₁1, hr₁_le, hN'_lo, hr₁_min⟩ := exists_min_pow_ge hD₁2 hNtmp1 hreach₁ hR₁_1
  have hr₁_ub : (r₁ : ℝ) ≤ 20000 / κ + 2 :=
    (by exact_mod_cast hr₁_le : (r₁ : ℝ) ≤ (R₁ : ℝ)).trans hR₁_ub
  have hit₁ := iterated_err_le_scale_err hκ0 hκ1 ht₁ hr₁_ub
  have hLN_av₁ : γ / 2 + 2 * (Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp)) +
      1400 * (r₁ : ℝ) * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) ≤ Lavg ω coupling E Ntmp := by
    linarith only [hLtmp_lb, hδ_tmp_Eq, hit₁, hEq₁_le_Eq, hEq_γ, hEq_pos, hγ0]
  obtain ⟨hdrift₁, hδ_next₁⟩ := avalanche_iterated hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    herr_q₁ hr₁1 hNtmp_lo (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos]) hLN_av₁
  have hN'_hi : ((D₁ ^ r₁ * Ntmp : ℕ) : ℝ) ≤ Real.exp ((q' : ℝ) / 10) := by
    rcases hr₁_min with rfl | hprev_lt
    · rw [pow_one, Nat.cast_mul]
      calc (D₁ : ℝ) * (Ntmp : ℝ)
          ≤ Real.exp ((q' : ℝ) / 20) * Real.exp ((q₁ : ℝ) / 9) :=
            mul_le_mul hD₁_small_q' hNtmp_hi (by positivity) (by positivity)
        _ ≤ Real.exp ((q' : ℝ) / 20) * Real.exp ((q' : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [h10q₁_le_q'])) (by positivity)
        _ = Real.exp ((q' : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    · have hsplit : ((D₁ ^ r₁ * Ntmp : ℕ) : ℝ) =
          (D₁ : ℝ) * ((D₁ ^ (r₁ - 1) * Ntmp : ℕ) : ℝ) := by
        have : D₁ ^ r₁ * Ntmp = D₁ * (D₁ ^ (r₁ - 1) * Ntmp) := by
          calc D₁ ^ r₁ * Ntmp = D₁ ^ (r₁ - 1 + 1) * Ntmp := by rw [Nat.sub_add_cancel hr₁1]
            _ = D₁ * (D₁ ^ (r₁ - 1) * Ntmp) := by rw [pow_succ']; ring
        rw [this, Nat.cast_mul]
      rw [hsplit]
      calc (D₁ : ℝ) * ((D₁ ^ (r₁ - 1) * Ntmp : ℕ) : ℝ)
          ≤ Real.exp ((q' : ℝ) / 20) * Real.exp ((q' : ℝ) / 20) :=
            mul_le_mul hD₁_small_q' (hprev_lt.le.trans ht'.hq_lin)
              (by positivity) (by positivity)
        _ = Real.exp ((q' : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
  have htri := abs_sub_le (Lavg ω coupling E (D₁ ^ r₁ * Ntmp))
    (Lavg ω coupling E Ntmp) (Lavg ω coupling E N)
  have hstep₁ := step_err_le_scale_err hκ0 hκ1 ht₁
  refine ⟨a', q', D₁ ^ r₁ * Ntmp, h2q_le_q', hcop', happ'_sq, hN'_lo, hN'_hi, ?_, ?_⟩
  · linarith only [htri, hdrift₁, hit₁, hδ_tmp_Eq, hdrift_tmp, hEq₁_le_Eq, hEq_pos]
  · linarith only [hδ_next₁, hstep₁, hEq₁_le_Eq, hEq_pos]

/-- Helper for Subcase IIb-2 of `prop9_step`: perform the divisibility jump `Ntmp → Ndiv` and the
Lemma 8 Liouville jump `Ndiv → N'' = m * Ndiv` when `1 / δ > exp (3 q₁)`. -/
private theorem prop9_step_case2b2_liouville {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q : ℕ} (ht : ScaleThresholds B coupling κ γ q)
    {a₁ : ℤ} {q₁ Ntmp q' : ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁ : ℝ) / q₁| < 1 / ((q₁ : ℝ) ^ 2))
    (hNtmp_lo : 200 * C0bound B coupling * (q₁ : ℝ) / κ ^ 2 ≤ (Ntmp : ℝ))
    (hNtmp_hi : (Ntmp : ℝ) ≤ Real.exp ((q₁ : ℝ) / 9))
    (hLtmp_lb : (11 / 20 : ℝ) * γ ≤ Lavg ω coupling E Ntmp)
    (hδ_tmp_Eq : Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    (hq'_lb : 2 / (3 * (q₁ : ℝ) * |ω - (a₁ : ℝ) / (q₁ : ℝ)|) ≤ (q' : ℝ))
    (h10q₁_le_q' : 20 * (q₁ : ℝ) ≤ (q' : ℝ))
    (hδ_pos : 0 < |ω - (a₁ : ℝ) / (q₁ : ℝ)|)
    (hδ_mod : Real.exp (3 * (q₁ : ℝ)) < 1 / |ω - (a₁ : ℝ) / (q₁ : ℝ)|) :
    ∃ (Ndiv N'' : ℕ),
      1 ≤ Ndiv ∧
      1 ≤ N'' ∧
      200 * C0bound B coupling * (q₁ : ℝ) / κ ^ 2 ≤ (N'' : ℝ) ∧
      (N'' : ℝ) ≤ Real.exp ((q' : ℝ) / 10) ∧
      (Ndiv : ℝ) ≤ Real.exp ((q₁ : ℝ) / 4) ∧
      Real.exp (-(κ * (q₁ : ℝ)) / 800) /
        (200 * C0bound B coupling * (Ndiv : ℝ) * |ω - (a₁ : ℝ) / (q₁ : ℝ)|) ≤ (N'' : ℝ) ∧
      (51 / 100 : ℝ) * γ ≤ Lavg ω coupling E N'' ∧
      |Lavg ω coupling E N'' - Lavg ω coupling E Ntmp| ≤
        (6 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ∧
      Lavg ω coupling E N'' - Lavg ω coupling E (2 * N'') ≤
        (1 / 100 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁ : ℝ) / (q₁ : ℝ)|
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith only [hq₁_ge]
  have hq₁_1 : 1 ≤ q₁ := by
    have h1 : (1 : ℝ) ≤ (q₁ : ℝ) := by linarith only [hq₁_ge]
    exact_mod_cast h1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by linarith only [h10q₁_le_q', hq₁_pos]
  have hEq₁_le_Eq : Real.exp (-(κ * (q₁ : ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  set D₁ : ℕ := Nat.ceil (Real.exp (κ * (q₁ : ℝ) / 1600))
  have hD₁_pos : 1 ≤ D₁ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  obtain ⟨hdvd, hm₀_ub, hdiv_drift, hdiv_δ⟩ := avalanche_div_jump hE hcop₁ happ₁_sq
    hκ0 hκ1 hγ0 hκ_ub ht₁ hNtmp_lo (by linarith only [hLtmp_lb, hγ0])
    (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos])
  set m₀ : ℕ := q₁ * D₁
  set Ndiv : ℕ := m₀ * Ntmp
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos hq₁_1 hD₁_pos
  have hNdiv1 : 1 ≤ Ndiv := Nat.mul_pos hm₀_pos hNtmp1
  have hNdiv_pos : (0 : ℝ) < (Ndiv : ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
  have hNdiv_lo : 200 * C₀ * (q₁ : ℝ) / κ ^ 2 ≤ (Ndiv : ℝ) :=
    hNtmp_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ntmp hm₀_pos)
  have hLdiv_lb : (13 / 25 : ℝ) * γ ≤ Lavg ω coupling E Ndiv := by
    have habs := (abs_le.mp hdiv_drift).1
    linarith only [hLtmp_lb, hδ_tmp_Eq, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hδdiv_ub : Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv) ≤ γ / 16 := by
    linarith only [hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos]
  have hNdiv_hi : (Ndiv : ℝ) ≤ Real.exp ((q₁ : ℝ) / 4) := by
    have h2q_exp : 2 * (q₁ : ℝ) ≤ Real.exp ((q₁ : ℝ) / 10) := by
      have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (q₁ : ℝ) / 10) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      nlinarith only [h2, hq₁_ge]
    calc (Ndiv : ℝ) = (m₀ : ℝ) * (Ntmp : ℝ) := by dsimp only [Ndiv]; push_cast; rfl
      _ ≤ (2 * (q₁ : ℝ) * Real.exp (κ * (q₁ : ℝ) / 1600)) * Real.exp ((q₁ : ℝ) / 9) :=
          mul_le_mul hm₀_ub hNtmp_hi (by positivity) (by positivity)
      _ ≤ (Real.exp ((q₁ : ℝ) / 10) * Real.exp (κ * (q₁ : ℝ) / 1600)) *
            Real.exp ((q₁ : ℝ) / 9) := by gcongr
      _ = Real.exp ((q₁ : ℝ) / 10 + κ * (q₁ : ℝ) / 1600 + (q₁ : ℝ) / 9) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((q₁ : ℝ) / 4) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
  set Mreal : ℝ := Real.exp (-(κ * (q₁ : ℝ)) / 800) / (100 * C₀ * (Ndiv : ℝ) ^ 2 * δ)
  have hMreal_ge : Real.exp (2 * (q₁ : ℝ)) ≤ Mreal := by
    have hC100 : 100 * C₀ ≤ Real.exp (κ * (q₁ : ℝ) / 3200) := by
      have h1 : 100 * C₀ ≤ (10 : ℝ) ^ 9 * C₀ / κ := by
        have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
        have hrew : (10 : ℝ) ^ 9 * C₀ / κ = 10 ^ 9 * (C₀ / κ) := by ring
        linarith only [h1κ, hC₀_pos, hrew]
      exact h1.trans ht₁.hq_exp
    have hden : 100 * C₀ * (Ndiv : ℝ) ^ 2 ≤ Real.exp ((3 / 4 : ℝ) * (q₁ : ℝ)) := by
      have hsq : (Ndiv : ℝ) ^ 2 ≤ Real.exp ((q₁ : ℝ) / 2) := by
        calc (Ndiv : ℝ) ^ 2 ≤ (Real.exp ((q₁ : ℝ) / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hNdiv_hi 2
          _ = Real.exp ((q₁ : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc 100 * C₀ * (Ndiv : ℝ) ^ 2
          ≤ Real.exp (κ * (q₁ : ℝ) / 3200) * Real.exp ((q₁ : ℝ) / 2) :=
            mul_le_mul hC100 hsq (by positivity) (by positivity)
        _ = Real.exp (κ * (q₁ : ℝ) / 3200 + (q₁ : ℝ) / 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((3 / 4 : ℝ) * (q₁ : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
    dsimp only [Mreal]
    rw [le_div_iff₀ (by positivity)]
    have hδ_lt : δ < Real.exp (-(3 * (q₁ : ℝ))) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
      have h1 := (lt_div_iff₀ hδ_pos).mp hδ_mod
      linarith only [h1]
    calc Real.exp (2 * (q₁ : ℝ)) * (100 * C₀ * (Ndiv : ℝ) ^ 2 * δ)
        = Real.exp (2 * (q₁ : ℝ)) * (100 * C₀ * (Ndiv : ℝ) ^ 2) * δ := by ring
      _ ≤ Real.exp (2 * (q₁ : ℝ)) * Real.exp ((3 / 4 : ℝ) * (q₁ : ℝ)) *
            Real.exp (-(3 * (q₁ : ℝ))) := by gcongr
      _ = Real.exp (-(1 / 4 : ℝ) * (q₁ : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(κ * (q₁ : ℝ)) / 800) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
  let m : ℕ := Nat.floor Mreal
  have hMreal_pos : 0 ≤ Mreal := (Real.exp_pos _).le.trans hMreal_ge
  have hm_le : (m : ℝ) ≤ Mreal := Nat.floor_le hMreal_pos
  have hm_ge_half : Mreal / 2 ≤ (m : ℝ) := by
    have hexp2 : (2 : ℝ) ≤ Real.exp (2 * (q₁ : ℝ)) := by
      have h1 := Real.add_one_le_exp (2 * (q₁ : ℝ)); linarith only [h1, hq₁_ge]
    have hM2 : (2 : ℝ) ≤ Mreal := hexp2.trans hMreal_ge
    have hfl : Mreal - 1 < (m : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one Mreal)
    have hhalf : Mreal / 2 ≤ Mreal - 1 := by linarith only [hM2]
    exact hhalf.trans hfl.le
  have hm_ge_exp : Real.exp (2 * (q₁ : ℝ)) / 2 ≤ (m : ℝ) :=
    (div_le_div_of_nonneg_right hMreal_ge (by norm_num)).trans hm_ge_half
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ Real.exp (2 * (q₁ : ℝ)) / 2 := by
      have h2 := Real.add_one_le_exp (2 * (q₁ : ℝ)); linarith only [h2, hq₁_ge]
    exact_mod_cast (h1.trans hm_ge_exp)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set η : ℝ := (m : ℝ) * (Ndiv : ℝ) * δ
  have hη_pos : 0 < η := by positivity
  have hj1 := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    hm2 hdvd hNdiv_lo (by linarith only [hLdiv_lb, hγ0]) hδdiv_ub hη_pos le_rfl
  have hj2 := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    (by omega : 2 ≤ 2 * m) hdvd hNdiv_lo (by linarith only [hLdiv_lb, hγ0]) hδdiv_ub
    (by positivity : 0 < 2 * η) (by dsimp only [η]; push_cast; linarith only [hη_pos])
  have hη_bound : 2 * C₀ * (50 * (Ndiv : ℝ) * η) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 800) := by
    have h1 := (le_div_iff₀
      (by positivity : (0 : ℝ) < 100 * C₀ * (Ndiv : ℝ) ^ 2 * δ)).mp hm_le
    have hrew : 2 * C₀ * (50 * (Ndiv : ℝ) * η) =
        (m : ℝ) * (100 * C₀ * (Ndiv : ℝ) ^ 2 * δ) := by dsimp only [η]; ring
    linarith only [h1, hrew]
  have hEq1_small : Real.exp (-(κ * (q₁ : ℝ)) / 800) ≤
      (1 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
    have h1 : (1000 : ℝ) ≤ Real.exp (7 * (κ * (q₁ : ℝ)) / 6400) := by
      have hbig : (1000 : ℝ) ≤ (10 : ℝ) ^ 9 * C₀ / κ := by
        have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
        have hrew : (10 : ℝ) ^ 9 * C₀ / κ = 10 ^ 9 * (C₀ / κ) := by ring
        linarith only [h1κ, hC₀_ge, hrew]
      have hle : Real.exp (κ * (q₁ : ℝ) / 3200) ≤ Real.exp (7 * (κ * (q₁ : ℝ)) / 6400) :=
        Real.exp_le_exp.mpr (by linarith only [hκq₁_ge])
      exact hbig.trans (ht₁.hq_exp.trans hle)
    rw [show (1 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) =
      Real.exp (-(κ * (q₁ : ℝ)) / 6400) / 1000 by ring, le_div_iff₀ (by norm_num)]
    calc Real.exp (-(κ * (q₁ : ℝ)) / 800) * 1000
        ≤ Real.exp (-(κ * (q₁ : ℝ)) / 800) * Real.exp (7 * (κ * (q₁ : ℝ)) / 6400) := by gcongr
      _ = Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by rw [← Real.exp_add]; congr 1; ring
  have hj_err1 : 2 * C₀ / (m : ℝ) + 40 * Real.exp (-(800 * (q₁ : ℝ))) +
      2 * C₀ * (2 * Real.exp (-(κ * (q₁ : ℝ)) / 400) + 50 * (Ndiv : ℝ) * η) ≤
      (4 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
    have ht1 : 2 * C₀ / (m : ℝ) ≤ (1 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
      have hm_big : Real.exp (κ * (q₁ : ℝ) / 1600) ≤ (m : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp (q₁ : ℝ) := by
          have := Real.add_one_le_exp (q₁ : ℝ); linarith only [this, hq₁_ge]
        have h1 : 2 * Real.exp (κ * (q₁ : ℝ) / 1600) ≤ Real.exp (2 * (q₁ : ℝ)) := by
          calc 2 * Real.exp (κ * (q₁ : ℝ) / 1600)
              ≤ Real.exp (q₁ : ℝ) * Real.exp (κ * (q₁ : ℝ) / 1600) := by gcongr
            _ = Real.exp ((q₁ : ℝ) + κ * (q₁ : ℝ) / 1600) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (2 * (q₁ : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
        linarith only [h1, hm_ge_exp]
      have ha : 2 * C₀ / (m : ℝ) ≤ 2 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by
        rw [div_le_iff₀ hm_pos]
        calc 2 * C₀ = 2 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) *
                Real.exp (κ * (q₁ : ℝ) / 1600) := by
              rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 2 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) * (m : ℝ) := by gcongr
      have hb := step_err_le_scale_err hκ0 hκ1 ht₁
      have hnn : 0 ≤ C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by positivity
      linarith only [ha, hb, hnn]
    have ht2 : 40 * Real.exp (-(800 * (q₁ : ℝ))) +
        4 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤
        (2 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
      have he1 : Real.exp (-(800 * (q₁ : ℝ))) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 1600) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
      have he2 : Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 1600) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ0, hq₁_ge])
      have h40 : (40 : ℝ) ≤ 160 * C₀ := by linarith only [hC₀_ge]
      have ha : 40 * Real.exp (-(800 * (q₁ : ℝ))) +
          4 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤
          164 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by
        have h1 := mul_le_mul h40 he1 (by positivity) (by positivity)
        have h2 : 4 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400) ≤
            4 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := by gcongr
        linarith only [h1, h2]
      have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
      have hkill : ((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q₁ : ℝ)) / 3200) ≤ 1 := by
        have h' := mul_le_mul_of_nonneg_right ht₁.hq_exp
          (Real.exp_pos (-(κ * (q₁ : ℝ)) / 3200)).le
        rw [← Real.exp_add, show κ * (q₁ : ℝ) / 3200 + -(κ * (q₁ : ℝ)) / 3200 = 0 by ring,
          Real.exp_zero] at h'
        exact h'
      have hsplit : Real.exp (-(κ * (q₁ : ℝ)) / 1600) =
          Real.exp (-(κ * (q₁ : ℝ)) / 3200) * Real.exp (-(κ * (q₁ : ℝ)) / 3200) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmono : Real.exp (-(κ * (q₁ : ℝ)) / 3200) ≤ Real.exp (-(κ * (q₁ : ℝ)) / 6400) :=
        Real.exp_le_exp.mpr (by linarith only [hκq₁_ge])
      have hc : 164 * C₀ ≤ (2 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) := by
        have hrew : (2 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ) =
            2 * 10 ^ 6 * (C₀ / κ) := by ring
        linarith only [h1κ, hC₀_pos, hrew]
      calc 40 * Real.exp (-(800 * (q₁ : ℝ))) + 4 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 400)
          ≤ 164 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) := ha
        _ ≤ ((2 / 1000 : ℝ) * ((10 : ℝ) ^ 9 * C₀ / κ)) *
              (Real.exp (-(κ * (q₁ : ℝ)) / 3200) * Real.exp (-(κ * (q₁ : ℝ)) / 3200)) := by
            rw [← hsplit]; gcongr
        _ = (2 / 1000 : ℝ) * (((10 : ℝ) ^ 9 * C₀ / κ) * Real.exp (-(κ * (q₁ : ℝ)) / 3200)) *
              Real.exp (-(κ * (q₁ : ℝ)) / 3200) := by ring
        _ ≤ (2 / 1000 : ℝ) * 1 * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by gcongr
        _ = (2 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by ring
    linarith only [ht1, ht2, hη_bound, hEq1_small]
  set N'' : ℕ := m * Ndiv
  have hN''1 : 1 ≤ N'' := Nat.mul_pos (by omega) hNdiv1
  have hN''_lo : 200 * C₀ * (q₁ : ℝ) / κ ^ 2 ≤ (N'' : ℝ) :=
    hNdiv_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ndiv (by omega : 0 < m))
  have hδdiv_nn : 0 ≤ Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hNdiv1)
  have hN''_drift : |Lavg ω coupling E N'' - Lavg ω coupling E Ndiv| ≤
      2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) +
        (4 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
    have hrew : Lavg ω coupling E N'' - Lavg ω coupling E Ndiv =
        (Lavg ω coupling E N'' -
          (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)) -
        2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) := by ring
    rw [hrew]
    have h := abs_sub
      (Lavg ω coupling E N'' - (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv))
      (2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)))
    rw [abs_of_nonneg
      (show 0 ≤ 2 * (Lavg ω coupling E Ndiv - Lavg ω coupling E (2 * Ndiv)) by
        linarith only [hδdiv_nn])] at h
    linarith only [h, hj1, hj_err1]
  have hN''_δ : Lavg ω coupling E N'' - Lavg ω coupling E (2 * N'') ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
    have hj2' : |Lavg ω coupling E (2 * N'') -
        (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)| ≤
        (6 / 1000 : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by
      rw [show 2 * N'' = (2 * m) * Ndiv by dsimp only [N'']; ring]
      have h2t1 : 2 * C₀ / ((2 * m : ℕ) : ℝ) ≤ 2 * C₀ / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos (by push_cast; linarith only [hm_pos])
      have h2η : 2 * C₀ * (50 * (Ndiv : ℝ) * (2 * η)) =
          2 * (2 * C₀ * (50 * (Ndiv : ℝ) * η)) := by ring
      have hnn : 0 ≤ Real.exp (-(κ * (q₁ : ℝ)) / 6400) := by positivity
      linarith only [hj2, h2t1, h2η, hj_err1, hη_bound, hEq1_small, hnn]
    have htri : |Lavg ω coupling E N'' - Lavg ω coupling E (2 * N'')| ≤
        |Lavg ω coupling E N'' -
          (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)| +
        |Lavg ω coupling E (2 * N'') -
          (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)| := by
      have h := abs_sub_le (Lavg ω coupling E N'')
        (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)
        (Lavg ω coupling E (2 * N''))
      rw [abs_sub_comm (2 * Lavg ω coupling E (2 * Ndiv) - Lavg ω coupling E Ndiv)] at h
      exact h
    linarith only [(le_abs_self _).trans htri, hj1, hj_err1, hj2']
  have hN''_ub_q' : (N'' : ℝ) ≤ Real.exp ((q' : ℝ) / 10) := by
    have h1 : (N'' : ℝ) ≤ 1 / δ := by
      have h100 : (1 : ℝ) ≤ 100 * C₀ * (Ndiv : ℝ) := by
        have hNdiv1R : (1 : ℝ) ≤ (Ndiv : ℝ) := by exact_mod_cast hNdiv1
        nlinarith only [hC₀_ge, hNdiv1R]
      have he1 : Real.exp (-(κ * (q₁ : ℝ)) / 800) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hκq₁_ge])
      have hm_inv : (m : ℝ) ≤ 1 / ((Ndiv : ℝ) * δ) := by
        refine hm_le.trans ?_
        dsimp only [Mreal]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : Real.exp (-(κ * (q₁ : ℝ)) / 800) * ((Ndiv : ℝ) * δ) ≤
            1 * ((Ndiv : ℝ) * δ) := by gcongr
        have hmul2 : (Ndiv : ℝ) * δ ≤ 100 * C₀ * (Ndiv : ℝ) ^ 2 * δ := by
          have hrew : 100 * C₀ * (Ndiv : ℝ) ^ 2 * δ =
              (100 * C₀ * (Ndiv : ℝ)) * ((Ndiv : ℝ) * δ) := by ring
          rw [hrew]; nlinarith only [h100, mul_pos hNdiv_pos hδ_pos]
        linarith only [hmul, hmul2]
      have hmul := mul_le_mul_of_nonneg_right hm_inv hNdiv_pos.le
      have hrew : 1 / ((Ndiv : ℝ) * δ) * (Ndiv : ℝ) = 1 / δ := by
        field_simp [hNdiv_pos.ne', hδ_pos.ne']
      have hcast : (N'' : ℝ) = (m : ℝ) * (Ndiv : ℝ) := by dsimp only [N'']; push_cast; rfl
      linarith only [hmul, hrew, hcast]
    have h2 : 1 / δ ≤ (q' : ℝ) ^ 2 := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (q₁ : ℝ) * δ)).mp hq'_lb
      have h1δ : 1 / δ ≤ (3 / 2 : ℝ) * (q₁ : ℝ) * (q' : ℝ) := by
        rw [div_le_iff₀ hδ_pos]; linarith only [hmul]
      have h32 : (3 / 2 : ℝ) * (q₁ : ℝ) ≤ (q' : ℝ) := by linarith only [h10q₁_le_q', hq₁_pos]
      nlinarith only [h1δ, h32, hq'_pos]
    have h3 : (q' : ℝ) ^ 2 ≤ Real.exp ((q' : ℝ) / 10) := by
      have hq'_ge : (20000 : ℝ) ≤ (q' : ℝ) := by linarith only [h10q₁_le_q', hq₁_ge]
      have h4 : 1 + (q' : ℝ) / 10 + ((q' : ℝ) / 10) ^ 2 / 2 + ((q' : ℝ) / 10) ^ 3 / 6 ≤
          Real.exp ((q' : ℝ) / 10) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (q' : ℝ) / 10) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
        linarith only [h]
      have hcub : ((q' : ℝ) / 10) ^ 3 / 6 = (q' : ℝ) * (q' : ℝ) ^ 2 / 6000 := by ring
      nlinarith only [h4, hcub, hq'_ge, sq_nonneg (q' : ℝ)]
    linarith only [h1, h2, h3]
  have hN''_lb : Real.exp (-(κ * (q₁ : ℝ)) / 800) / (200 * C₀ * (Ndiv : ℝ) * δ) ≤ (N'' : ℝ) := by
    have hcast : (N'' : ℝ) = (m : ℝ) * (Ndiv : ℝ) := by dsimp only [N'']; push_cast; rfl
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right hm_ge_half hNdiv_pos.le
    have hrew : Mreal / 2 * (Ndiv : ℝ) =
        Real.exp (-(κ * (q₁ : ℝ)) / 800) / (200 * C₀ * (Ndiv : ℝ) * δ) := by
      dsimp only [Mreal]; field_simp [hC₀_pos.ne', hNdiv_pos.ne', hδ_pos.ne']; ring
    linarith only [h1, hrew]
  have hLN''_lb : (51 / 100 : ℝ) * γ ≤ Lavg ω coupling E N'' := by
    have habs := (abs_le.mp hN''_drift).1
    linarith only [hLdiv_lb, hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hN''_vs_tmp : |Lavg ω coupling E N'' - Lavg ω coupling E Ntmp| ≤ (6 / 100 : ℝ) * Eq := by
    have htri := abs_sub_le (Lavg ω coupling E N'') (Lavg ω coupling E Ndiv)
      (Lavg ω coupling E Ntmp)
    linarith only [htri, hN''_drift, hdiv_δ, hdiv_drift, hδ_tmp_Eq, hEq₁_le_Eq, hEq_pos]
  exact ⟨Ndiv, N'', hNdiv1, hN''1, hN''_lo, hN''_ub_q', hNdiv_hi, hN''_lb, hLN''_lb,
    hN''_vs_tmp, hN''_δ⟩

/-- Subcase IIb-2 of `prop9_step` (`1 / δ > exp (3 q₁)`): combine `prop9_step_case2b2_liouville`
with a final Lemma 7 jump (if `N'' < 200 C₀ q' / κ²`). -/
private theorem prop9_step_case2b2 {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N : ℕ} (ht : ScaleThresholds B coupling κ γ q)
    {a₁ : ℤ} {q₁ Ntmp : ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁ : ℝ) / q₁| < 1 / ((q₁ : ℝ) ^ 2))
    (hNtmp_lo : 200 * C0bound B coupling * (q₁ : ℝ) / κ ^ 2 ≤ (Ntmp : ℝ))
    (hNtmp_hi : (Ntmp : ℝ) ≤ Real.exp ((q₁ : ℝ) / 9))
    (hLtmp_lb : (11 / 20 : ℝ) * γ ≤ Lavg ω coupling E Ntmp)
    (hδ_tmp_Eq : Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp) ≤
      (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω coupling E Ntmp - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 30 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400))
    {a' : ℤ} {q' : ℕ} (hcop' : Int.gcd a' q' = 1)
    (happ'_sq : |ω - (a' : ℝ) / q'| < 1 / ((q' : ℝ) ^ 2))
    (hq'_lb : 2 / (3 * (q₁ : ℝ) * |ω - (a₁ : ℝ) / (q₁ : ℝ)|) ≤ (q' : ℝ))
    (hq'_ub : (q' : ℝ) ≤ 3 / |ω - (a₁ : ℝ) / (q₁ : ℝ)|)
    (h10q₁_le_q' : 20 * (q₁ : ℝ) ≤ (q' : ℝ))
    (hδ_pos : 0 < |ω - (a₁ : ℝ) / (q₁ : ℝ)|)
    (hδ_mod : Real.exp (3 * (q₁ : ℝ)) < 1 / |ω - (a₁ : ℝ) / (q₁ : ℝ)|) :
    Prop9Next ω coupling E B κ q N := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁ : ℝ) / (q₁ : ℝ)|
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁ : ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_le_q' : q₁ ≤ q' :=
    (Nat.cast_le (α := ℝ)).mp (by linarith only [h10q₁_le_q', hq₁_ge])
  have h2q_le_q' : 2 * q ≤ q' := by
    have h1 : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [h1, h10q₁_le_q', hq₁_ge])
  have ht' : ScaleThresholds B coupling κ γ q' := ht₁.mono hκ0 hκ1 hq₁_le_q'
  have hEq₁_le_Eq : Real.exp (-(κ * (q₁ : ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  have herr_q₁ : 600 * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht₁
    linarith only [h1, hEq₁_le_Eq, hEq_γ, hEq_pos]
  obtain ⟨Ndiv, N'', hNdiv1, hN''1, hN''_lo, hN''_ub_q', hNdiv_hi, hN''_lb, hLN''_lb,
      hN''_vs_tmp, hN''_δ⟩ :=
    prop9_step_case2b2_liouville hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
      hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hq'_lb h10q₁_le_q' hδ_pos hδ_mod
  by_cases hN''_ge : 200 * C₀ * (q' : ℝ) / κ ^ 2 ≤ (N'' : ℝ)
  · have htri := abs_sub_le (Lavg ω coupling E N'') (Lavg ω coupling E Ntmp)
      (Lavg ω coupling E N)
    refine ⟨a', q', N'', h2q_le_q', hcop', happ'_sq, hN''_ge, hN''_ub_q', ?_, ?_⟩
    · linarith only [htri, hN''_vs_tmp, hdrift_tmp, hEq_pos]
    · linarith only [hN''_δ, hEq₁_le_Eq, hEq_pos]
  · set D₁ : ℕ := Nat.ceil (Real.exp (κ * (q₁ : ℝ) / 1600))
    have hD₁_ge : Real.exp (κ * (q₁ : ℝ) / 1600) ≤ (D₁ : ℝ) := Nat.le_ceil _
    have hD₁_le : (D₁ : ℝ) ≤ 2 * Real.exp (κ * (q₁ : ℝ) / 1600) := by
      have h1 : (1 : ℝ) ≤ Real.exp (κ * (q₁ : ℝ) / 1600) := Real.one_le_exp (by positivity)
      have h2 : (D₁ : ℝ) ≤ Real.exp (κ * (q₁ : ℝ) / 1600) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h1, h2]
    have hD₁2 : 2 ≤ D₁ := by
      have hgt : (1 : ℝ) < Real.exp (κ * (q₁ : ℝ) / 1600) :=
        Real.one_lt_exp_iff.mpr (by linarith only [hκq₁_ge])
      have h2 : 1 < D₁ := by exact_mod_cast (lt_of_lt_of_le hgt hD₁_ge)
      omega
    have hD₁_small_q' : (D₁ : ℝ) ≤ Real.exp ((q' : ℝ) / 20) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      calc (D₁ : ℝ) ≤ 2 * Real.exp (κ * (q₁ : ℝ) / 1600) := hD₁_le
        _ ≤ Real.exp 1 * Real.exp (κ * (q₁ : ℝ) / 1600) := by gcongr
        _ = Real.exp (1 + κ * (q₁ : ℝ) / 1600) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((q' : ℝ) / 20) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge, h10q₁_le_q'])
    have hNdiv_pos : (0 : ℝ) < (Ndiv : ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
    let R₂ : ℕ := Nat.ceil (1600 / κ)
    have hR₂_1 : 1 ≤ R₂ := by
      have : (1 : ℝ) ≤ 1600 / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have hR₂_ub : (R₂ : ℝ) ≤ 20000 / κ + 2 := by
      have h1 : (R₂ : ℝ) ≤ 1600 / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 0 ≤ 18400 / κ := by positivity
      have h3 : 1600 / κ + 18400 / κ = 20000 / κ := by ring
      linarith only [h1, h2, h3]
    have hreach₂ : 200 * C₀ * (q' : ℝ) / κ ^ 2 ≤ ((D₁ ^ R₂ * N'' : ℕ) : ℝ) := by
      have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B coupling)
      have hDR : Real.exp (q₁ : ℝ) ≤ (D₁ : ℝ) ^ R₂ := by
        have h1 : Real.exp ((R₂ : ℝ) * (κ * (q₁ : ℝ) / 1600)) ≤ (D₁ : ℝ) ^ R₂ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) hD₁_ge R₂
        have h2 : (q₁ : ℝ) ≤ (R₂ : ℝ) * (κ * (q₁ : ℝ) / 1600) := by
          have hRge : 1600 / κ ≤ (R₂ : ℝ) := Nat.le_ceil _
          have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q₁ : ℝ) / 1600)
          have hcancel : 1600 / κ * (κ * (q₁ : ℝ) / 1600) = (q₁ : ℝ) := by field_simp [hκ0.ne']
          linarith only [hmul, hcancel]
        exact (Real.exp_le_exp.mpr h2).trans h1
      have hratio : 200 * C₀ * (q' : ℝ) / κ ^ 2 ≤
          Real.exp (q₁ : ℝ) *
            (Real.exp (-(κ * (q₁ : ℝ)) / 800) / (200 * C₀ * (Ndiv : ℝ) * δ)) := by
        have h1 : 200 * C₀ * (q' : ℝ) / κ ^ 2 ≤ 600 * C₀ / (κ ^ 2 * δ) := by
          have h := mul_le_mul_of_nonneg_left hq'_ub (by positivity : 0 ≤ 200 * C₀ / κ ^ 2)
          have hrew1 : 200 * C₀ / κ ^ 2 * (q' : ℝ) = 200 * C₀ * (q' : ℝ) / κ ^ 2 := by ring
          have hrew2 : 200 * C₀ / κ ^ 2 * (3 / δ) = 600 * C₀ / (κ ^ 2 * δ) := by ring
          linarith only [h, hrew1, hrew2]
        refine h1.trans ?_
        rw [show Real.exp (q₁ : ℝ) *
            (Real.exp (-(κ * (q₁ : ℝ)) / 800) / (200 * C₀ * (Ndiv : ℝ) * δ)) =
            (Real.exp (q₁ : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 800)) /
              (200 * C₀ * (Ndiv : ℝ) * δ) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq_coeff : (120000 : ℝ) * C₀ ^ 2 / κ ^ 2 ≤ Real.exp (κ * (q₁ : ℝ) / 1600) := by
          have h1' : (120000 : ℝ) * C₀ ^ 2 / κ ^ 2 ≤ ((10 : ℝ) ^ 9 * C₀ / κ) ^ 2 := by
            have hrew1 : (120000 : ℝ) * C₀ ^ 2 / κ ^ 2 = 120000 * (C₀ / κ) ^ 2 := by ring
            have hrew2 : ((10 : ℝ) ^ 9 * C₀ / κ) ^ 2 = (10 : ℝ) ^ 18 * (C₀ / κ) ^ 2 := by ring
            rw [hrew1, hrew2]; nlinarith only [sq_nonneg (C₀ / κ)]
          have h2' : ((10 : ℝ) ^ 9 * C₀ / κ) ^ 2 ≤ (Real.exp (κ * (q₁ : ℝ) / 3200)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) ht₁.hq_exp 2
          rw [← Real.exp_nat_mul] at h2'
          have harg : (2 : ℕ) * (κ * (q₁ : ℝ) / 3200) = κ * (q₁ : ℝ) / 1600 := by push_cast; ring
          rw [harg] at h2'
          exact h1'.trans h2'
        have hbig : 120000 * C₀ ^ 2 / κ ^ 2 * (Ndiv : ℝ) ≤
            Real.exp (q₁ : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 800) := by
          calc 120000 * C₀ ^ 2 / κ ^ 2 * (Ndiv : ℝ)
              ≤ Real.exp (κ * (q₁ : ℝ) / 1600) * Real.exp ((q₁ : ℝ) / 4) :=
                mul_le_mul hsq_coeff hNdiv_hi (by positivity) (by positivity)
            _ = Real.exp (κ * (q₁ : ℝ) / 1600 + (q₁ : ℝ) / 4) := (Real.exp_add _ _).symm
            _ ≤ Real.exp ((q₁ : ℝ) + -(κ * (q₁ : ℝ)) / 800) :=
                Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
            _ = Real.exp (q₁ : ℝ) * Real.exp (-(κ * (q₁ : ℝ)) / 800) := Real.exp_add _ _
        have hmul := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ κ ^ 2 * δ)
        have hrewL : 120000 * C₀ ^ 2 / κ ^ 2 * (Ndiv : ℝ) * (κ ^ 2 * δ) =
            600 * C₀ * (200 * C₀ * (Ndiv : ℝ) * δ) := by field_simp [hκ0.ne']; ring
        linarith only [hmul, hrewL]
      push_cast
      exact hratio.trans (mul_le_mul hDR hN''_lb (by positivity) (by positivity))
    obtain ⟨r₂, hr₂1, hr₂_le, hN'_lo, hr₂_min⟩ := exists_min_pow_ge hD₁2 hN''1 hreach₂ hR₂_1
    have hr₂_ub : (r₂ : ℝ) ≤ 20000 / κ + 2 :=
      (by exact_mod_cast hr₂_le : (r₂ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_ub
    have hit₂ := iterated_err_le_scale_err hκ0 hκ1 ht₁ hr₂_ub
    have hLN_av₂ : γ / 2 + 2 * (Lavg ω coupling E N'' - Lavg ω coupling E (2 * N'')) +
        1400 * (r₂ : ℝ) * C₀ * Real.exp (-(κ * (q₁ : ℝ)) / 1600) ≤
          Lavg ω coupling E N'' := by
      linarith only [hLN''_lb, hN''_δ, hit₂, hEq₁_le_Eq, hEq_γ, hEq_pos, hγ0]
    obtain ⟨hdrift₂, hδ_next₂⟩ := avalanche_iterated hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ
      hκ_ub herr_q₁ hr₂1 hN''_lo (by linarith only [hN''_δ, hEq₁_le_Eq, hEq_γ, hEq_pos])
      hLN_av₂
    have hN'_hi : ((D₁ ^ r₂ * N'' : ℕ) : ℝ) ≤ Real.exp ((q' : ℝ) / 10) := by
      rcases hr₂_min with rfl | hprev_lt
      · rw [pow_one, Nat.cast_mul]
        have hN''_lt : (N'' : ℝ) ≤ Real.exp ((q' : ℝ) / 20) :=
          (lt_of_not_ge hN''_ge).le.trans ht'.hq_lin
        calc (D₁ : ℝ) * (N'' : ℝ) ≤ Real.exp ((q' : ℝ) / 20) * Real.exp ((q' : ℝ) / 20) :=
              mul_le_mul hD₁_small_q' hN''_lt (by positivity) (by positivity)
          _ = Real.exp ((q' : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
      · have hsplit : ((D₁ ^ r₂ * N'' : ℕ) : ℝ) =
            (D₁ : ℝ) * ((D₁ ^ (r₂ - 1) * N'' : ℕ) : ℝ) := by
          have : D₁ ^ r₂ * N'' = D₁ * (D₁ ^ (r₂ - 1) * N'') := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr₂1]
          rw [this, Nat.cast_mul]
        rw [hsplit]
        calc (D₁ : ℝ) * ((D₁ ^ (r₂ - 1) * N'' : ℕ) : ℝ)
            ≤ Real.exp ((q' : ℝ) / 20) * Real.exp ((q' : ℝ) / 20) :=
              mul_le_mul hD₁_small_q' (hprev_lt.le.trans ht'.hq_lin)
                (by positivity) (by positivity)
          _ = Real.exp ((q' : ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    have htri1 := abs_sub_le (Lavg ω coupling E (D₁ ^ r₂ * N''))
      (Lavg ω coupling E N'') (Lavg ω coupling E N)
    have htri2 := abs_sub_le (Lavg ω coupling E N'')
      (Lavg ω coupling E Ntmp) (Lavg ω coupling E N)
    have hstep₁ := step_err_le_scale_err hκ0 hκ1 ht₁
    refine ⟨a', q', D₁ ^ r₂ * N'', h2q_le_q', hcop', happ'_sq, hN'_lo, hN'_hi, ?_, ?_⟩
    · linarith only [htri1, htri2, hdrift₂, hit₂, hN''_δ, hN''_vs_tmp, hdrift_tmp,
        hEq₁_le_Eq, hEq_pos]
    · linarith only [hδ_next₂, hstep₁, hEq₁_le_Eq, hEq_pos]

/-- Single multi-scale step of Bourgain–Jitomirskaya Proposition 9: from a valid scale `(a, q, N)`
either we reach `lyapunovExponent ω coupling E` directly (Case IIa, rational `ω`), or we advance
to a strictly larger scale `(a', q', N')` with `2 * q ≤ q'` and error `≤ 2 δ + (1/5) E_q`. -/
private theorem prop9_step {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a : ℤ} {q N : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    (ht : ScaleThresholds B coupling κ γ q)
    (hN_lo : 200 * C0bound B coupling * (q : ℝ) / κ ^ 2 ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ Real.exp ((q : ℝ) / 10))
    (hLN_lb : (5 / 8 : ℝ) * γ ≤ Lavg ω coupling E N)
    (hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 32) :
    |lyapunovExponent ω coupling E - Lavg ω coupling E N| ≤
      2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
        (1 / 5 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ∨
    Prop9Next ω coupling E B κ q N := by
  set C₀ : ℝ := C0bound B coupling
  set Eq : ℝ := Real.exp (-(κ * (q : ℝ)) / 6400)
  set δ0 : ℝ := Lavg ω coupling E N - Lavg ω coupling E (2 * N)
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN_lo]
    exact_mod_cast h1
  have herr_q : 600 * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [h1, hEq_γ, hEq_pos]
  let Q : ℕ := Nat.floor (Real.exp (10 * (q : ℝ)))
  have hQ_ge_half : Real.exp (10 * (q : ℝ)) / 2 ≤ (Q : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp (10 * (q : ℝ)) := by
      have := Real.add_one_le_exp (10 * (q : ℝ)); linarith only [this, hq_ge]
    have h2 : Real.exp (10 * (q : ℝ)) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (10 * (q : ℝ))); linarith only [this]
    linarith only [h1, h2]
  have hQ_le : (Q : ℝ) ≤ Real.exp (10 * (q : ℝ)) := Nat.floor_le (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (Q : ℝ) := by
      have := Real.add_one_le_exp (10 * (q : ℝ)); linarith only [this, hq_ge, hQ_ge_half]
    exact_mod_cast h1
  obtain ⟨a₁, q₁, hq₁_1, hq₁_leQ, hcop₁, happ₁⟩ := exists_coprime_rat_approx ω hQ1
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have happ₁_exp : |ω - (a₁ : ℝ) / (q₁ : ℝ)| < 2 / ((q₁ : ℝ) * Real.exp (10 * (q : ℝ))) := by
    calc |ω - (a₁ : ℝ) / (q₁ : ℝ)| < 1 / ((q₁ : ℝ) * (Q : ℝ)) := happ₁
      _ ≤ 1 / ((q₁ : ℝ) * (Real.exp (10 * (q : ℝ)) / 2)) := by gcongr
      _ = 2 / ((q₁ : ℝ) * Real.exp (10 * (q : ℝ))) := by ring
  have happ₁_sq : |ω - (a₁ : ℝ) / (q₁ : ℝ)| < 1 / ((q₁ : ℝ) ^ 2) := by
    calc |ω - (a₁ : ℝ) / (q₁ : ℝ)| < 1 / ((q₁ : ℝ) * (Q : ℝ)) := happ₁
      _ ≤ 1 / ((q₁ : ℝ) * (q₁ : ℝ)) := by gcongr
      _ = 1 / ((q₁ : ℝ) ^ 2) := by ring
  have hq₁_exp : (q₁ : ℝ) ≤ Real.exp (10 * (q : ℝ)) :=
    (by exact_mod_cast hq₁_leQ : (q₁ : ℝ) ≤ (Q : ℝ)).trans hQ_le
  have hq_le_q₁ : q ≤ q₁ := by
    by_contra hlt; push Not at hlt
    have hne : (a₁ : ℝ) / (q₁ : ℝ) ≠ (a : ℝ) / (q : ℝ) := by
      intro heq
      have hmulZ : a₁ * (q : ℤ) = a * (q₁ : ℤ) := by
        have h1 : (a₁ : ℝ) * (q : ℝ) = (a : ℝ) * (q₁ : ℝ) :=
          (div_eq_div_iff hq₁_pos.ne' hqpos.ne').mp heq
        exact_mod_cast h1
      have hdvd : (q : ℤ) ∣ (q₁ : ℤ) := by
        have hcopZ : IsCoprime (q : ℤ) a :=
          (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
        exact hcopZ.dvd_of_dvd_mul_left ⟨a₁, by linarith only [hmulZ]⟩
      have hle : q ≤ q₁ := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd)
      omega
    have hsep : 1 / ((q₁ : ℝ) * (q : ℝ)) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a : ℝ) / (q : ℝ)| := by
      have hnum_ne : a₁ * (q : ℤ) - a * (q₁ : ℤ) ≠ 0 := by
        intro h0; apply hne
        have h1 : (a₁ : ℝ) * (q : ℝ) = (a : ℝ) * (q₁ : ℝ) := by
          exact_mod_cast sub_eq_zero.mp h0
        field_simp [hq₁_pos.ne', hqpos.ne']; linarith only [h1]
      have hnum_ge : (1 : ℝ) ≤ |((a₁ * (q : ℤ) - a * (q₁ : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have hrew : (a₁ : ℝ) / (q₁ : ℝ) - (a : ℝ) / (q : ℝ) =
          ((a₁ * (q : ℤ) - a * (q₁ : ℤ) : ℤ) : ℝ) / ((q₁ : ℝ) * (q : ℝ)) := by
        push_cast; field_simp [hq₁_pos.ne', hqpos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hq₁_pos hqpos)]
      exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁_pos hqpos).le
    have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a : ℝ) / (q : ℝ)| ≤
        |ω - (a₁ : ℝ) / (q₁ : ℝ)| + |ω - (a : ℝ) / (q : ℝ)| := by
      have h := abs_sub_le ((a₁ : ℝ) / (q₁ : ℝ)) ω ((a : ℝ) / (q : ℝ))
      rw [abs_sub_comm ((a₁ : ℝ) / (q₁ : ℝ)) ω] at h
      exact h
    have hlt_sum : 1 / ((q₁ : ℝ) * (q : ℝ)) <
        2 / ((q₁ : ℝ) * Real.exp (10 * (q : ℝ))) + 1 / ((q : ℝ) ^ 2) := by
      linarith only [hsep, htri, happ₁_exp, happ]
    have hmul := mul_lt_mul_of_pos_left hlt_sum (mul_pos hq₁_pos hqpos)
    have hsimp1 : (q₁ : ℝ) * (q : ℝ) * (1 / ((q₁ : ℝ) * (q : ℝ))) = 1 := by
      field_simp [hq₁_pos.ne', hqpos.ne']
    have hsimp2 : (q₁ : ℝ) * (q : ℝ) *
        (2 / ((q₁ : ℝ) * Real.exp (10 * (q : ℝ))) + 1 / (q : ℝ) ^ 2) =
        2 * (q : ℝ) / Real.exp (10 * (q : ℝ)) + (q₁ : ℝ) / (q : ℝ) := by
      field_simp [hq₁_pos.ne', hqpos.ne', (Real.exp_pos (10 * (q : ℝ))).ne']
    rw [hsimp1, hsimp2] at hmul
    have hq₁_le : (q₁ : ℝ) ≤ (q : ℝ) - 1 := by
      have h' : ((q₁ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hlt : q₁ + 1 ≤ q)
      push_cast at h'; linarith only [h']
    have hfrac1 : (q₁ : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hqpos.ne']]
      exact div_le_div_of_nonneg_right hq₁_le hqpos.le
    have hfrac2 : 2 * (q : ℝ) / Real.exp (10 * (q : ℝ)) ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) hqpos]
      have hsq : 1 + 10 * (q : ℝ) + (10 * (q : ℝ)) ^ 2 / 2 ≤ Real.exp (10 * (q : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * (q : ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      nlinarith only [hsq, hq_ge]
    linarith only [hmul, hfrac1, hfrac2]
  by_cases hcase1 : Real.exp (q : ℝ) < (q₁ : ℝ)
  · exact Or.inr (prop9_step_case1 hE hκ0 hκ1 hγ0 hκ_ub hcop happ ht hN_lo hN_hi hLN_lb hδ_ub
      hq_le_q₁ hq₁_exp hcop₁ happ₁_sq hcase1)
  · push Not at hcase1
    have ht₁ : ScaleThresholds B coupling κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
    set D : ℕ := Nat.ceil (Real.exp (κ * (q : ℝ) / 1600))
    have hD_ge_exp : Real.exp (κ * (q : ℝ) / 1600) ≤ (D : ℝ) := Nat.le_ceil _
    have hD_le_exp : (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := by
      have h1 : (1 : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) := Real.one_le_exp (by positivity)
      have h2 : (D : ℝ) ≤ Real.exp (κ * (q : ℝ) / 1600) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h1, h2]
    have hD2 : 2 ≤ D := by
      have hgt : (1 : ℝ) < Real.exp (κ * (q : ℝ) / 1600) :=
        Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
      have h2 : 1 < D := by exact_mod_cast (lt_of_lt_of_le hgt hD_ge_exp)
      omega
    let Rtmp : ℕ := Nat.ceil (1600 / κ)
    have hRtmp_1 : 1 ≤ Rtmp := by
      have : (1 : ℝ) ≤ 1600 / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have hRtmp_ub : (Rtmp : ℝ) ≤ 20000 / κ + 2 := by
      have h1 : (Rtmp : ℝ) ≤ 1600 / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 0 ≤ 18400 / κ := by positivity
      have h3 : 1600 / κ + 18400 / κ = 20000 / κ := by ring
      linarith only [h1, h2, h3]
    have hreach_tmp : 200 * C₀ * (q₁ : ℝ) / κ ^ 2 ≤ ((D ^ Rtmp * N : ℕ) : ℝ) := by
      have hDR : Real.exp (q : ℝ) ≤ (D : ℝ) ^ Rtmp := by
        have h1 : Real.exp ((Rtmp : ℝ) * (κ * (q : ℝ) / 1600)) ≤ (D : ℝ) ^ Rtmp := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) hD_ge_exp Rtmp
        have h2 : (q : ℝ) ≤ (Rtmp : ℝ) * (κ * (q : ℝ) / 1600) := by
          have hRge : 1600 / κ ≤ (Rtmp : ℝ) := Nat.le_ceil _
          have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q : ℝ) / 1600)
          have hcancel : 1600 / κ * (κ * (q : ℝ) / 1600) = (q : ℝ) := by field_simp [hκ0.ne']
          linarith only [hmul, hcancel]
        exact (Real.exp_le_exp.mpr h2).trans h1
      push_cast
      have h1 : (q₁ : ℝ) ≤ (D : ℝ) ^ Rtmp * (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge]
        calc (q₁ : ℝ) ≤ Real.exp (q : ℝ) := hcase1
          _ ≤ (D : ℝ) ^ Rtmp := hDR
          _ = (D : ℝ) ^ Rtmp * 1 := (mul_one _).symm
          _ ≤ (D : ℝ) ^ Rtmp * (q : ℝ) := by gcongr
      calc 200 * C₀ * (q₁ : ℝ) / κ ^ 2
          ≤ (D : ℝ) ^ Rtmp * (200 * C₀ * (q : ℝ) / κ ^ 2) := by
            have hrew : (D : ℝ) ^ Rtmp * (200 * C₀ * (q : ℝ) / κ ^ 2) =
                200 * C₀ * ((D : ℝ) ^ Rtmp * (q : ℝ)) / κ ^ 2 := by ring
            rw [hrew]; gcongr
        _ ≤ (D : ℝ) ^ Rtmp * (N : ℝ) := by gcongr
    obtain ⟨r₀, hr₀1, hr₀_le, hNtmp_lo, hr₀_min⟩ := exists_min_pow_ge hD2 hN1 hreach_tmp hRtmp_1
    set Ntmp : ℕ := D ^ r₀ * N
    have hNtmp1 : 1 ≤ Ntmp := Nat.mul_pos (pow_pos (by omega) _) hN1
    have hr₀_ub : (r₀ : ℝ) ≤ 20000 / κ + 2 :=
      (by exact_mod_cast hr₀_le : (r₀ : ℝ) ≤ (Rtmp : ℝ)).trans hRtmp_ub
    have hit_tmp := iterated_err_le_scale_err hκ0 hκ1 ht hr₀_ub
    have hLN_av_tmp : γ / 2 + 2 * δ0 +
        1400 * (r₀ : ℝ) * C₀ * Real.exp (-(κ * (q : ℝ)) / 1600) ≤ Lavg ω coupling E N := by
      linarith only [hLN_lb, hδ_ub, hit_tmp, hEq_γ, hEq_pos]
    obtain ⟨hdrift_tmp0, hδ_tmp⟩ := avalanche_iterated hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
      herr_q hr₀1 hN_lo (by linarith only [hδ_ub, hγ0]) hLN_av_tmp
    have hdrift_tmp : |Lavg ω coupling E Ntmp - Lavg ω coupling E N| ≤
        2 * δ0 + (1 / 30 : ℝ) * Eq := by linarith only [hdrift_tmp0, hit_tmp]
    have hδ_tmp_Eq : Lavg ω coupling E Ntmp - Lavg ω coupling E (2 * Ntmp) ≤
        (1 / 100 : ℝ) * Eq := by
      have hs := step_err_le_scale_err hκ0 hκ1 ht
      linarith only [hδ_tmp, hs]
    have hLtmp_lb : (11 / 20 : ℝ) * γ ≤ Lavg ω coupling E Ntmp := by
      have habs := (abs_le.mp hdrift_tmp).1
      linarith only [hLN_lb, hδ_ub, hEq_γ, hEq_pos, habs]
    have hNtmp_hi : (Ntmp : ℝ) ≤ Real.exp ((q₁ : ℝ) / 9) := by
      have hq_le_q₁R : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq_le_q₁
      have hD_ub : (D : ℝ) ≤ Real.exp ((q : ℝ) / 90) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        calc (D : ℝ) ≤ 2 * Real.exp (κ * (q : ℝ) / 1600) := hD_le_exp
          _ ≤ Real.exp 1 * Real.exp (κ * (q : ℝ) / 1600) := by gcongr
          _ = Real.exp (1 + κ * (q : ℝ) / 1600) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((q : ℝ) / 90) := Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
      rcases hr₀_min with hr1 | hprev_lt
      · dsimp only [Ntmp]; rw [hr1, pow_one, Nat.cast_mul]
        calc (D : ℝ) * (N : ℝ) ≤ Real.exp ((q : ℝ) / 90) * Real.exp ((q : ℝ) / 10) :=
              mul_le_mul hD_ub hN_hi (by positivity) (by positivity)
          _ = Real.exp ((q : ℝ) / 9) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((q₁ : ℝ) / 9) := Real.exp_le_exp.mpr (by linarith only [hq_le_q₁R])
      · have hsplit : (Ntmp : ℝ) = (D : ℝ) * ((D ^ (r₀ - 1) * N : ℕ) : ℝ) := by
          have : Ntmp = D * (D ^ (r₀ - 1) * N) := by
            dsimp only [Ntmp]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr₀1]
          rw [this, Nat.cast_mul]
        rw [hsplit]
        calc (D : ℝ) * ((D ^ (r₀ - 1) * N : ℕ) : ℝ)
            ≤ Real.exp ((q : ℝ) / 90) * Real.exp ((q₁ : ℝ) / 20) :=
              mul_le_mul hD_ub (hprev_lt.le.trans ht₁.hq_lin) (by positivity) (by positivity)
          _ = Real.exp ((q : ℝ) / 90 + (q₁ : ℝ) / 20) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((q₁ : ℝ) / 9) := Real.exp_le_exp.mpr (by linarith only [hq_le_q₁R])
    set δ : ℝ := |ω - (a₁ : ℝ) / (q₁ : ℝ)|
    by_cases hδ_zero : δ = 0
    · exact Or.inl (prop9_step_case2a hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
        hNtmp_lo hLtmp_lb hδ_tmp_Eq hdrift_tmp hδ_zero)
    · right
      have hδ_pos : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ_zero)
      let Q' : ℕ := Nat.ceil (2 / δ)
      have hQ'_ge : 2 / δ ≤ (Q' : ℝ) := Nat.le_ceil _
      have hδ_small : δ < 1 := happ₁_sq.trans_le (by
        rw [div_le_one (pow_pos hq₁_pos 2)]
        have : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_1
        nlinarith only [this])
      have hQ'_le : (Q' : ℝ) ≤ 3 / δ := by
        have h1 : (Q' : ℝ) ≤ 2 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_small.le
        have hadd : 2 / δ + 1 / δ = 3 / δ := by ring
        linarith only [h1, h1δ, hadd]
      have hQ'1 : 1 ≤ Q' := by
        have h1 : (1 : ℝ) ≤ (Q' : ℝ) := by
          have : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_small]
          linarith only [this, hQ'_ge]
        exact_mod_cast h1
      obtain ⟨a', q', hq'1, hq'_leQ', hcop', happ'⟩ := exists_coprime_rat_approx ω hQ'1
      have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
      have happ'_sq : |ω - (a' : ℝ) / (q' : ℝ)| < 1 / ((q' : ℝ) ^ 2) := by
        calc |ω - (a' : ℝ) / (q' : ℝ)| < 1 / ((q' : ℝ) * (Q' : ℝ)) := happ'
          _ ≤ 1 / ((q' : ℝ) * (q' : ℝ)) := by gcongr
          _ = 1 / ((q' : ℝ) ^ 2) := by ring
      have happ'_half : |ω - (a' : ℝ) / (q' : ℝ)| < δ / (2 * (q' : ℝ)) := by
        calc |ω - (a' : ℝ) / (q' : ℝ)| < 1 / ((q' : ℝ) * (Q' : ℝ)) := happ'
          _ ≤ 1 / ((q' : ℝ) * (2 / δ)) := by gcongr
          _ = δ / (2 * (q' : ℝ)) := by field_simp [hq'_pos.ne', hδ_pos.ne']
      have hq'1R : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
      have hne' : (a' : ℝ) / (q' : ℝ) ≠ (a₁ : ℝ) / (q₁ : ℝ) := by
        intro heq
        have h1 : |ω - (a' : ℝ) / (q' : ℝ)| = δ := by rw [heq]
        have h2 : δ / (2 * (q' : ℝ)) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [hq'1R])
        linarith only [h1, happ'_half, h2, hδ_pos]
      have hq'_lb : 2 / (3 * (q₁ : ℝ) * δ) ≤ (q' : ℝ) := by
        have hsep : 1 / ((q' : ℝ) * (q₁ : ℝ)) ≤ |(a' : ℝ) / (q' : ℝ) - (a₁ : ℝ) / (q₁ : ℝ)| := by
          have hnum_ne : a' * (q₁ : ℤ) - a₁ * (q' : ℤ) ≠ 0 := by
            intro h0; apply hne'
            have : (a' : ℝ) * (q₁ : ℝ) = (a₁ : ℝ) * (q' : ℝ) := by
              exact_mod_cast sub_eq_zero.mp h0
            field_simp [hq'_pos.ne', hq₁_pos.ne']; linarith only [this]
          have hnum_ge : (1 : ℝ) ≤ |((a' * (q₁ : ℤ) - a₁ * (q' : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hnum_ne
          have hrew : (a' : ℝ) / (q' : ℝ) - (a₁ : ℝ) / (q₁ : ℝ) =
              ((a' * (q₁ : ℤ) - a₁ * (q' : ℤ) : ℤ) : ℝ) / ((q' : ℝ) * (q₁ : ℝ)) := by
            push_cast; field_simp [hq'_pos.ne', hq₁_pos.ne']
          rw [hrew, abs_div, abs_of_pos (mul_pos hq'_pos hq₁_pos)]
          exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq'_pos hq₁_pos).le
        have htri : |(a' : ℝ) / (q' : ℝ) - (a₁ : ℝ) / (q₁ : ℝ)| ≤
            |ω - (a' : ℝ) / (q' : ℝ)| + |ω - (a₁ : ℝ) / (q₁ : ℝ)| := by
          have h := abs_sub_le ((a' : ℝ) / (q' : ℝ)) ω ((a₁ : ℝ) / (q₁ : ℝ))
          rw [abs_sub_comm ((a' : ℝ) / (q' : ℝ)) ω] at h
          exact h
        have hhalf : δ / (2 * (q' : ℝ)) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [hq'1R])
        have hbound : 1 / ((q' : ℝ) * (q₁ : ℝ)) ≤ (3 / 2 : ℝ) * δ := by
          linarith only [hsep, htri, happ'_half, hhalf]
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (mul_pos hq'_pos hq₁_pos)).mp hbound
        linarith only [hmul]
      have hq'_ub : (q' : ℝ) ≤ 3 / δ :=
        (by exact_mod_cast hq'_leQ' : (q' : ℝ) ≤ (Q' : ℝ)).trans hQ'_le
      have hq'_exp10 : Real.exp (10 * (q : ℝ)) / 3 < (q' : ℝ) := by
        have h1 : (q₁ : ℝ) * δ < 2 / Real.exp (10 * (q : ℝ)) := by
          have h := mul_lt_mul_of_pos_left happ₁_exp hq₁_pos
          have hrew : (q₁ : ℝ) * (2 / ((q₁ : ℝ) * Real.exp (10 * (q : ℝ)))) =
              2 / Real.exp (10 * (q : ℝ)) := by
            field_simp [hq₁_pos.ne', (Real.exp_pos _).ne']
          linarith only [h, hrew]
        have h2 : Real.exp (10 * (q : ℝ)) / 3 < 2 / (3 * (q₁ : ℝ) * δ) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (10 * (q : ℝ)))
          rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
          linarith only [hmul]
        linarith only [h2, hq'_lb]
      have h10q₁_le_q' : 20 * (q₁ : ℝ) ≤ (q' : ℝ) := by
        have hpow : (60 : ℝ) * Real.exp (q : ℝ) ≤ Real.exp (10 * (q : ℝ)) := by
          have h1 : (60 : ℝ) ≤ Real.exp (9 * (q : ℝ)) := by
            have := Real.add_one_le_exp (9 * (q : ℝ)); linarith only [this, hq_ge]
          calc (60 : ℝ) * Real.exp (q : ℝ) ≤ Real.exp (9 * (q : ℝ)) * Real.exp (q : ℝ) := by gcongr
            _ = Real.exp (10 * (q : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        linarith only [hcase1, hpow, hq'_exp10]
      by_cases hδ_mod : 1 / δ ≤ Real.exp (3 * (q₁ : ℝ))
      · exact prop9_step_case2b1 hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
          hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hdrift_tmp hcop' happ'_sq hq'_ub h10q₁_le_q'
          hδ_pos hδ_mod
      · push Not at hδ_mod
        exact prop9_step_case2b2 hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
          hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hdrift_tmp hcop' happ'_sq hq'_lb hq'_ub
          h10q₁_le_q' hδ_pos hδ_mod

/-- **Bourgain–Jitomirskaya (2002) Proposition 9 (Multi-Scale Approximation):**
if `|E| ≤ B`, `|ω - a₀ / q₀| < 1 / q₀²` (`gcd(a₀, q₀) = 1`), `q₀` satisfies `ScaleThresholds`,
`200 C₀ q₀ / κ² ≤ N₀ ≤ exp (q₀ / 10)`, `L_{N₀} ≥ (3 / 4) γ`, and `L_{N₀} - L_{2 N₀} ≤ γ / 32`,
then
`|L(ω, λ, E) - L_{N₀}(ω, λ, E)| ≤ 2 (L_{N₀} - L_{2 N₀}) + exp (-κ q₀ / 6400)`. -/
private theorem lyapunov_approx_of_rat_approx {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a₀ : ℤ} {q₀ N₀ : ℕ} (hcop₀ : Int.gcd a₀ q₀ = 1)
    (happ₀ : |ω - (a₀ : ℝ) / q₀| < 1 / ((q₀ : ℝ) ^ 2))
    (ht₀ : ScaleThresholds B coupling κ γ q₀)
    (hN₀_lo : 200 * C0bound B coupling * (q₀ : ℝ) / κ ^ 2 ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ Real.exp ((q₀ : ℝ) / 10))
    (hLN₀_lb : (3 / 4 : ℝ) * γ ≤ Lavg ω coupling E N₀)
    (hδ₀_ub : Lavg ω coupling E N₀ - Lavg ω coupling E (2 * N₀) ≤ γ / 32) :
    |lyapunovExponent ω coupling E - Lavg ω coupling E N₀| ≤
      2 * (Lavg ω coupling E N₀ - Lavg ω coupling E (2 * N₀)) +
        Real.exp (-(κ * (q₀ : ℝ)) / 6400) := by
  classical
  by_contra hfail
  push Not at hfail
  set C₀ : ℝ := C0bound B coupling
  set E0 : ℝ := Real.exp (-(κ * (q₀ : ℝ)) / 6400)
  set δ₀ : ℝ := Lavg ω coupling E N₀ - Lavg ω coupling E (2 * N₀)
  have hC₀_ge : 1 / 4 ≤ C₀ := C0bound_ge_quarter B coupling
  have hκq₀_ge : 1000 ≤ κ * (q₀ : ℝ) := by nlinarith only [hκ0, hκ1, ht₀.hqκ]
  have hq₀_ge : 1000 ≤ (q₀ : ℝ) := by nlinarith only [hκ0, hκ1, hκq₀_ge]
  have hq₀1 : 1 ≤ q₀ := by
    have h1 : (1 : ℝ) ≤ (q₀ : ℝ) := by linarith only [hq₀_ge]
    exact_mod_cast h1
  have hE0_pos : 0 < E0 := Real.exp_pos _
  have hE0_half : E0 ≤ 1 / 2 := ht₀.hq_small.trans (min_le_left _ _)
  have hE0_γ : E0 ≤ γ / 16 := ht₀.hq_small.trans (min_le_right _ _)
  have hN₀1 : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q₀ : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq₀_ge, hκ0, hκ1]
      linarith only [this, hN₀_lo]
    exact_mod_cast h1
  have hδ₀_nn : 0 ≤ δ₀ := sub_nonneg.mpr (Lavg_two_mul_le ω coupling E hN₀1)
  -- Helper: `2^s * q₀ ≤ q → exp (-κ q / 6400) ≤ E0 * (1 / 2) ^ s`.
  have hEq_decay : ∀ (s q : ℕ), 2 ^ s * q₀ ≤ q →
      Real.exp (-(κ * (q : ℝ)) / 6400) ≤ E0 * (1 / 2 : ℝ) ^ s := by
    intro s q hq_pow
    have hs_le_pow_all : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ']; omega
    have hs_le_pow : s + 1 ≤ 2 ^ s := hs_le_pow_all s
    have hmul_le : (s + 1) * q₀ ≤ q := (Nat.mul_le_mul_right q₀ hs_le_pow).trans hq_pow
    have hmulR : ((s + 1 : ℕ) : ℝ) * (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmul_le
    calc Real.exp (-(κ * (q : ℝ)) / 6400)
        ≤ Real.exp (-(κ * (((s + 1 : ℕ) : ℝ) * (q₀ : ℝ))) / 6400) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hmulR])
      _ = Real.exp (((s + 1 : ℕ) : ℝ) * (-(κ * (q₀ : ℝ)) / 6400)) := by congr 1; ring
      _ = E0 ^ (s + 1) := Real.exp_nat_mul _ (s + 1)
      _ = E0 * E0 ^ s := pow_succ' E0 s
      _ ≤ E0 * (1 / 2 : ℝ) ^ s := by gcongr
  let Valid (s : ℕ) (st : ℤ × ℕ × ℕ) : Prop :=
    2 ^ s * q₀ ≤ st.2.1 ∧
    Int.gcd st.1 st.2.1 = 1 ∧
    |ω - (st.1 : ℝ) / st.2.1| < 1 / ((st.2.1 : ℝ) ^ 2) ∧
    200 * C₀ * (st.2.1 : ℝ) / κ ^ 2 ≤ (st.2.2 : ℝ) ∧
    (st.2.2 : ℝ) ≤ Real.exp ((st.2.1 : ℝ) / 10) ∧
    |Lavg ω coupling E st.2.2 - Lavg ω coupling E N₀| ≤
      2 * δ₀ + (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ s) ∧
    (s = 0 ∨ Lavg ω coupling E st.2.2 - Lavg ω coupling E (2 * st.2.2) ≤
      (1 / 100 : ℝ) * E0 * (1 / 2 : ℝ) ^ (s - 1)) ∧
    (s = 0 → st.2.2 = N₀)
  have hbase : Valid 0 (a₀, q₀, N₀) := by
    refine ⟨by simp, hcop₀, happ₀, hN₀_lo, hN₀_hi, ?_, Or.inl rfl, fun _ => rfl⟩
    simp only [sub_self, abs_zero, pow_zero, mul_zero, add_zero]
    linarith only [hδ₀_nn]
  have hstep : ∀ (s : ℕ) (st : ℤ × ℕ × ℕ), Valid s st → ∃ st' : ℤ × ℕ × ℕ, Valid (s + 1) st' := by
    intro s ⟨a, q, N⟩ ⟨hq_pow, hcop, happ, hN_lo, hN_hi, hdrift, hδ_or, h0_eq⟩
    dsimp only at hq_pow hcop happ hN_lo hN_hi hdrift hδ_or h0_eq
    have hq₀_le_q : q₀ ≤ q := (Nat.le_mul_of_pos_left q₀ (pow_pos (by norm_num) s)).trans hq_pow
    have ht : ScaleThresholds B coupling κ γ q := ht₀.mono hκ0 hκ1 hq₀_le_q
    have hEq_le : Real.exp (-(κ * (q : ℝ)) / 6400) ≤ E0 * (1 / 2 : ℝ) ^ s := hEq_decay s q hq_pow
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hLN_lb : (5 / 8 : ℝ) * γ ≤ Lavg ω coupling E N := by
      have habs := (abs_le.mp hdrift).1
      have h1 : (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ s) ≤ (1 / 2 : ℝ) * E0 := by
        nlinarith only [hE0_pos, hpow_nn]
      linarith only [hLN₀_lb, hδ₀_ub, hE0_γ, h1, habs, hγ0]
    have hδ_ub : Lavg ω coupling E N - Lavg ω coupling E (2 * N) ≤ γ / 32 := by
      rcases hδ_or with rfl | hδ_s
      · rw [h0_eq rfl]; exact hδ₀_ub
      · have hpow' : (1 / 2 : ℝ) ^ (s - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith only [hδ_s, hE0_pos, hE0_γ, hpow']
    have hnext := prop9_step hE hκ0 hκ1 hγ0 hκ_ub hcop happ ht hN_lo hN_hi hLN_lb hδ_ub
    rcases hnext with hterm | ⟨a', q', N', h2q, hcop', happ', hN'_lo, hN'_hi, hstep_drift, hstep_δ⟩
    · -- Terminal Case IIa contradicts `hfail`!
      exfalso
      have htri := abs_sub_le (lyapunovExponent ω coupling E) (Lavg ω coupling E N)
        (Lavg ω coupling E N₀)
      rcases hδ_or with rfl | hδ_s
      · rw [h0_eq rfl] at hterm
        simp only [pow_zero, mul_one] at hEq_le
        linarith only [hfail, hterm, hEq_le, hE0_pos]
      · have hhs : 1 ≤ s := by
          by_contra hs0; push Not at hs0
          have hs_eq : s = 0 := by omega
          subst hs_eq
          have h1 := h0_eq rfl
          rw [h1] at hterm
          simp only [pow_zero, mul_one] at hEq_le
          linarith only [hfail, hterm, hEq_le, hE0_pos]
        have hpow_rel : (1 / 2 : ℝ) ^ (s - 1) = 2 * (1 / 2 : ℝ) ^ s := by
          have : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (s - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hhs]
          linarith only [this]
        have hinc : 2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
            (1 / 5 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ≤
            (1 / 4 : ℝ) * E0 * (1 / 2 : ℝ) ^ s := by
          have h1 : 2 * ((1 / 100 : ℝ) * E0 * (1 / 2 : ℝ) ^ (s - 1)) =
              (1 / 25 : ℝ) * E0 * (1 / 2 : ℝ) ^ s := by rw [hpow_rel]; ring
          have hnn : 0 ≤ E0 * (1 / 2 : ℝ) ^ s := by positivity
          linarith only [hδ_s, h1, hEq_le, hnn]
        have htot : (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ s) +
            (1 / 4 : ℝ) * E0 * (1 / 2 : ℝ) ^ s ≤ E0 := by
          have hnn : 0 ≤ E0 * (1 / 2 : ℝ) ^ s := by positivity
          nlinarith only [hE0_pos, hnn]
        linarith only [hfail, htri, hterm, hdrift, hinc, htot]
    · -- Advance from scale `s` to scale `s + 1`.
      refine ⟨(a', q', N'), ?_, hcop', happ', hN'_lo, hN'_hi, ?_, Or.inr ?_, fun h => by omega⟩
      · rw [pow_succ', mul_assoc]; exact (Nat.mul_le_mul_left 2 hq_pow).trans h2q
      · have htri := abs_sub_le (Lavg ω coupling E N') (Lavg ω coupling E N) (Lavg ω coupling E N₀)
        rcases hδ_or with rfl | hδ_s
        · rw [h0_eq rfl] at hstep_drift
          simp only [pow_zero, mul_one] at hEq_le ⊢
          linarith only [hstep_drift, hEq_le, hE0_pos]
        · by_cases hs0 : s = 0
          · subst hs0
            rw [h0_eq rfl] at hstep_drift
            simp only [pow_zero, mul_one] at hEq_le ⊢
            linarith only [hstep_drift, hEq_le, hE0_pos]
          · have hhs : 1 ≤ s := by omega
            have hpow_rel : (1 / 2 : ℝ) ^ (s - 1) = 2 * (1 / 2 : ℝ) ^ s := by
              have : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (s - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hhs]
              linarith only [this]
            have hinc : 2 * (Lavg ω coupling E N - Lavg ω coupling E (2 * N)) +
                (1 / 5 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ≤
                (1 / 4 : ℝ) * E0 * (1 / 2 : ℝ) ^ s := by
              have h1 : 2 * ((1 / 100 : ℝ) * E0 * (1 / 2 : ℝ) ^ (s - 1)) =
                  (1 / 25 : ℝ) * E0 * (1 / 2 : ℝ) ^ s := by rw [hpow_rel]; ring
              have hnn : 0 ≤ E0 * (1 / 2 : ℝ) ^ s := by positivity
              linarith only [hδ_s, h1, hEq_le, hnn]
            have hstep_pow : (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ s) +
                (1 / 4 : ℝ) * E0 * (1 / 2 : ℝ) ^ s =
                (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ (s + 1)) := by
              rw [pow_succ]; ring
            linarith only [htri, hstep_drift, hdrift, hinc, hstep_pow]
      · simp only [Nat.add_sub_cancel]
        have h1 : (1 / 100 : ℝ) * Real.exp (-(κ * (q : ℝ)) / 6400) ≤
            (1 / 100 : ℝ) * (E0 * (1 / 2 : ℝ) ^ s) := by gcongr
        linarith only [hstep_δ, h1]
  -- Construct the infinite valid sequence by recursion on `s`.
  let seq : ∀ s : ℕ, {st : ℤ × ℕ × ℕ // Valid s st} :=
    Nat.rec ⟨(a₀, q₀, N₀), hbase⟩ fun s ih =>
      ⟨Classical.choose (hstep s ih.1 ih.2), Classical.choose_spec (hstep s ih.1 ih.2)⟩
  have hN_tend : Tendsto (fun s : ℕ => (seq s).1.2.2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun s hs => ?_⟩
    have hv := (seq s).2
    have h1 : 2 ^ s * q₀ ≤ (seq s).1.2.1 := hv.1
    have h2 : ((seq s).1.2.1 : ℝ) ≤ (seq s).1.2.2 := by
      have hlo := hv.2.2.2.1
      have hfac : (1 : ℝ) ≤ 200 * C₀ / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hκ0, hκ1]
      have hqnn : (0 : ℝ) ≤ ((seq s).1.2.1 : ℝ) := Nat.cast_nonneg _
      have hrew : 200 * C₀ * ((seq s).1.2.1 : ℝ) / κ ^ 2 =
          (200 * C₀ / κ ^ 2) * ((seq s).1.2.1 : ℝ) := by ring
      nlinarith only [hlo, hfac, hqnn, hrew]
    have h3 : (seq s).1.2.1 ≤ (seq s).1.2.2 := by exact_mod_cast h2
    have h4 : s < 2 ^ s := Nat.lt_two_pow_self
    have h5 : 2 ^ s ≤ 2 ^ s * q₀ := Nat.le_mul_of_pos_right _ hq₀1
    omega
  have htend : Tendsto (fun s : ℕ => |Lavg ω coupling E (seq s).1.2.2 - Lavg ω coupling E N₀|)
      atTop (𝓝 |lyapunovExponent ω coupling E - Lavg ω coupling E N₀|) :=
    (((tendsto_lyapunovSum_div ω coupling E).comp hN_tend).sub_const _).abs
  have hle_lim : |lyapunovExponent ω coupling E - Lavg ω coupling E N₀| ≤ 2 * δ₀ + E0 := by
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun s _ => ?_⟩)
    have hdrift := (seq s).2.2.2.2.2.2.1
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
    have h1 : (1 / 2 : ℝ) * E0 * (1 - (1 / 2 : ℝ) ^ s) ≤ E0 := by nlinarith only [hE0_pos, hpow_nn]
    linarith only [hdrift, h1]
  linarith only [hfail, hle_lim]

/-- For every irrational `ω₀` and every threshold `Q_min ≥ 1`, there exist coprime `(a, q)` with
`Q_min ≤ q` and `|ω₀ - a / q| < 1 / q²`. -/
public theorem exists_coprime_rat_approx_ge {ω₀ : ℝ} (hω₀ : Irrational ω₀) (Q_min : ℕ) :
    ∃ (a : ℤ) (q : ℕ), Q_min ≤ q ∧ 1 ≤ q ∧ Int.gcd a q = 1 ∧
      |ω₀ - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2) := by
  by_cases hQ1 : Q_min ≤ 1
  · obtain ⟨a, q, hq1, hqle, hcop, happ⟩ := exists_coprime_rat_approx ω₀ (Q := 1) le_rfl
    have hq_eq : q = 1 := by omega
    subst hq_eq
    refine ⟨a, 1, by omega, le_rfl, hcop, ?_⟩
    simpa using happ
  · push Not at hQ1
    have hne : (Finset.Ico 1 Q_min).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hQ1⟩⟩
    have hpos_each : ∀ q ∈ Finset.Ico 1 Q_min, 0 < distInt ((q : ℝ) * ω₀) := by
      intro q hq
      have hq_pos : 0 < q := (Finset.mem_Ico.mp hq).1
      refine lt_of_le_of_ne (distInt_nonneg _) ?_
      intro h0
      have heq : (q : ℝ) * ω₀ = (round ((q : ℝ) * ω₀) : ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : ((((round ((q : ℝ) * ω₀) : ℚ) / (q : ℚ) : ℚ)) : ℝ) = ω₀ := by
        push_cast; rw [div_eq_iff hqR, mul_comm ω₀ (q : ℝ)]; exact heq.symm
      exact hω₀ ⟨(round ((q : ℝ) * ω₀) : ℚ) / (q : ℚ), hrat⟩
    let S := (Finset.Ico 1 Q_min).image (fun q : ℕ => distInt ((q : ℝ) * ω₀))
    have hSne : S.Nonempty := hne.image (fun q : ℕ => distInt ((q : ℝ) * ω₀))
    set dmin : ℝ := S.min' hSne
    have hdmin_pos : 0 < dmin := by
      obtain ⟨q, hq, hqd⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      dsimp only [dmin]; rw [← hqd]; exact hpos_each q hq
    let Q : ℕ := max Q_min (Nat.ceil (2 / dmin))
    have hQ_ge1 : 1 ≤ Q := le_trans (by omega : 1 ≤ Q_min) (le_max_left _ _)
    obtain ⟨a, q, hq1, hqleQ, hcop, happ⟩ := exists_coprime_rat_approx ω₀ hQ_ge1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hq_ge : Q_min ≤ q := by
      by_contra hlt; push Not at hlt
      have hmem : distInt ((q : ℝ) * ω₀) ∈ S :=
        Finset.mem_image.mpr ⟨q, Finset.mem_Ico.mpr ⟨hq1, hlt⟩, rfl⟩
      have hd_le : dmin ≤ distInt ((q : ℝ) * ω₀) := Finset.min'_le S _ hmem
      have hdist_lt : distInt ((q : ℝ) * ω₀) < 1 / (Q : ℝ) := by
        have h1 : distInt ((q : ℝ) * ω₀) ≤ |(q : ℝ) * ω₀ - (a : ℝ)| :=
          distInt_le_abs_sub_int ((q : ℝ) * ω₀) a
        have h2 : |(q : ℝ) * ω₀ - (a : ℝ)| = (q : ℝ) * |ω₀ - (a : ℝ) / (q : ℝ)| := by
          rw [show (q : ℝ) * ω₀ - (a : ℝ) = (q : ℝ) * (ω₀ - (a : ℝ) / (q : ℝ)) by
            field_simp [hqpos.ne'], abs_mul, abs_of_pos hqpos]
        have h3 : (q : ℝ) * |ω₀ - (a : ℝ) / (q : ℝ)| < 1 / (Q : ℝ) := by
          have h := mul_lt_mul_of_pos_left happ hqpos
          have hrew : (q : ℝ) * (1 / ((q : ℝ) * (Q : ℝ))) = 1 / (Q : ℝ) := by
            field_simp [hqpos.ne', hQpos.ne']
          linarith only [h, hrew]
        linarith only [h1, h2, h3]
      have hQ_big : 2 / dmin ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right Q_min (Nat.ceil (2 / dmin)))
      have hinv_le : 1 / (Q : ℝ) ≤ dmin / 2 := by
        rw [div_le_div_iff₀ hQpos (by norm_num)]
        have h := (div_le_iff₀ hdmin_pos).mp hQ_big
        linarith only [h]
      linarith only [hd_le, hdist_lt, hinv_le, hdmin_pos]
    have happ_sq : |ω₀ - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ 2) := by
      calc |ω₀ - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := happ
        _ ≤ 1 / ((q : ℝ) * (q : ℝ)) := by gcongr
        _ = 1 / ((q : ℝ) ^ 2) := by ring
    exact ⟨a, q, hq_ge, hq1, hcop, happ_sq⟩

/-- Helper for Theorem 1: produce a denominator threshold `Q_min` above which all Proposition 9
exponential and linear-vs-exponential inequalities hold simultaneously. -/
private theorem exists_lyapunov_cont_thresholds {Cmax κ γ ε : ℝ}
    (_hCmax : 0 < Cmax) (hκ0 : 0 < κ) (hγ0 : 0 < γ) (hε : 0 < ε) (N_conv : ℕ) :
    ∃ Q_min : ℕ, ∀ q : ℕ, Q_min ≤ q →
      20 ≤ q ∧
      1000 ≤ κ ^ 2 * (q : ℝ) ∧
      (N_conv : ℝ) ≤ 50 * (q : ℝ) / κ ^ 2 ∧
      (10 : ℝ) ^ 9 * Cmax / κ ≤ Real.exp (κ * (q : ℝ) / 3200) ∧
      200 * Cmax * (q : ℝ) / κ ^ 2 ≤ Real.exp ((q : ℝ) / 20) ∧
      Real.exp (-(κ * (q : ℝ)) / 6400) ≤ min (min (1 / 2) (γ / 16)) (ε / 4) := by
  have ht1 : Tendsto (fun q : ℕ => Real.exp (κ * (q : ℝ) / 3200)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hκ0).atTop_div_const (by norm_num))
  have ht2 : Tendsto (fun q : ℕ => Real.exp (-(κ * (q : ℝ)) / 6400)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun q : ℕ => -(κ * (q : ℝ)) / 6400) atTop atBot := by
      have hpos : Tendsto (fun q : ℕ => κ * (q : ℝ) / 6400) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hκ0).atTop_div_const (by norm_num)
      exact (Filter.tendsto_neg_atTop_atBot.comp hpos).congr fun q => by
        simp [Function.comp, neg_div]
    exact Real.tendsto_exp_atBot.comp hneg
  obtain ⟨Qa, hQa⟩ :=
    Filter.eventually_atTop.mp (ht1.eventually_ge_atTop ((10 : ℝ) ^ 9 * Cmax / κ))
  have hmin_pos : 0 < min (min (1 / 2) (γ / 16)) (ε / 4) :=
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  obtain ⟨Qb, hQb⟩ := Filter.eventually_atTop.mp (ht2.eventually (gt_mem_nhds hmin_pos))
  let Q2 : ℕ := Nat.ceil (160000 * Cmax / κ ^ 2)
  let Q3 : ℕ := Nat.ceil (1000 / κ ^ 2)
  let Q4 : ℕ := Nat.ceil ((N_conv : ℝ) * κ ^ 2 / 50)
  refine ⟨max (max (max 20 Qa) (max Qb Q2)) (max Q3 Q4), fun q hq => ?_⟩
  have h20 : 20 ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hq
  have hqa : Qa ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hq
  have hqb : Qb ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hq
  have hq2 : Q2 ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hq
  have hq3 : Q3 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq4 : Q4 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  refine ⟨h20, ?_, ?_, hQa q hqa, ?_, (hQb q hqb).le⟩
  · have h1 : 1000 / κ ^ 2 ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq3)
    have h2 := (div_le_iff₀ (pow_pos hκ0 2)).mp h1
    linarith only [h2]
  · have h1 : (N_conv : ℝ) * κ ^ 2 / 50 ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq4)
    rw [le_div_iff₀ (pow_pos hκ0 2)]
    linarith only [h1]
  · have hq_ge : 160000 * Cmax / κ ^ 2 ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq2)
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    have hsq : ((q : ℝ) / 20) ^ 2 / 2 ≤ Real.exp ((q : ℝ) / 20) := by
      have h3 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) / 20) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      linarith only [h3, hqnn]
    have hrew : ((q : ℝ) / 20) ^ 2 / 2 = (q : ℝ) * (q : ℝ) / 800 := by ring
    have h1 : 200 * Cmax * (q : ℝ) / κ ^ 2 ≤ (q : ℝ) * (q : ℝ) / 800 := by
      have hmul := mul_le_mul_of_nonneg_right hq_ge hqnn
      have hrew2 : 160000 * Cmax / κ ^ 2 * (q : ℝ) =
          800 * (200 * Cmax * (q : ℝ) / κ ^ 2) := by ring
      linarith only [hmul, hrew2]
    linarith only [h1, hrew, hsq]

/-- Helper for Theorem 1: monotonicity of `C0bound B coupling` in `|coupling|`. -/
private theorem C0bound_mono_coupling {B coupling Λ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hc : |coupling| ≤ Λ) : C0bound B coupling ≤ C0bound B Λ := by
  unfold C0bound
  rw [abs_of_nonneg hΛ]
  exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by nlinarith only [hc, hB, abs_nonneg coupling]))

/-- Pointwise bound for Theorem 1: if `(ω, coupling, E)` lies inside the neighborhood around
`(ω₀, coupling₀, E₀)` where `L_{N₀}` and `L_{2 N₀}` stay within `η`, then
`|L(ω, coupling, E) - L(ω₀, coupling₀, E₀)| < ε`. -/
private theorem lyapunov_joint_point_bound {ω₀ coupling₀ E₀ ω coupling E ε κ η : ℝ}
    (hL₀_pos : 0 < lyapunovExponent ω₀ coupling₀ E₀) (hε : 0 < ε)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκ_ub : κ ≤ lyapunovExponent ω₀ coupling₀ E₀ / 40)
    (hη_ε : η ≤ ε / 16) (hη_γ : η ≤ lyapunovExponent ω₀ coupling₀ E₀ / 128)
    {a₀ : ℤ} {q₀ N₀ : ℕ} (hcop₀ : Int.gcd a₀ q₀ = 1)
    (happ_ω : |ω - (a₀ : ℝ) / q₀| < 1 / ((q₀ : ℝ) ^ 2))
    (hE_B : |E| ≤ |E₀| + 1) (hc_Λ : |coupling| ≤ |coupling₀| + 1)
    (hq₀_κ : 1000 ≤ κ ^ 2 * (q₀ : ℝ))
    (hq₀_exp : (10 : ℝ) ^ 9 * C0bound (|E₀| + 1) (|coupling₀| + 1) / κ ≤
      Real.exp (κ * (q₀ : ℝ) / 3200))
    (hq₀_lin : 200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 ≤
      Real.exp ((q₀ : ℝ) / 20))
    (hq₀_small : Real.exp (-(κ * (q₀ : ℝ)) / 6400) ≤
      min (min (1 / 2) (lyapunovExponent ω₀ coupling₀ E₀ / 16)) (ε / 4))
    (hN₀_ge : 200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ Real.exp ((q₀ : ℝ) / 10))
    (hLN₀_lo0 : lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω₀ coupling₀ E₀ N₀)
    (hLN₀_hi0 : Lavg ω₀ coupling₀ E₀ N₀ < lyapunovExponent ω₀ coupling₀ E₀ + η)
    (hL2N₀_lo0 : lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω₀ coupling₀ E₀ (2 * N₀))
    (hL1_close : |Lavg ω coupling E N₀ - Lavg ω₀ coupling₀ E₀ N₀| < η)
    (hL2_close : |Lavg ω coupling E (2 * N₀) - Lavg ω₀ coupling₀ E₀ (2 * N₀)| < η) :
    |lyapunovExponent ω coupling E - lyapunovExponent ω₀ coupling₀ E₀| < ε := by
  have hC₀_le : C0bound (|E₀| + 1) coupling ≤ C0bound (|E₀| + 1) (|coupling₀| + 1) :=
    C0bound_mono_coupling (by positivity) (by positivity) hc_Λ
  have ht_c : ScaleThresholds (|E₀| + 1) coupling κ (lyapunovExponent ω₀ coupling₀ E₀) q₀ := by
    refine ⟨hq₀_κ, ?_, ?_, hq₀_small.trans (min_le_left _ _)⟩
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by positivity))
        hκ0.le).trans hq₀_exp
    · exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by norm_num))
          (Nat.cast_nonneg q₀)) (pow_nonneg hκ0.le 2)).trans hq₀_lin
  have hN₀_lo_c : 200 * C0bound (|E₀| + 1) coupling * (q₀ : ℝ) / κ ^ 2 ≤ (N₀ : ℝ) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by norm_num))
        (Nat.cast_nonneg q₀)) (pow_nonneg hκ0.le 2)).trans hN₀_ge
  have hLN₀_lb_c : (3 / 4 : ℝ) * lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω coupling E N₀ := by
    have h1 := (abs_lt.mp hL1_close).1
    linarith only [hLN₀_lo0, h1, hη_γ, hL₀_pos]
  have hδ₀_small : Lavg ω coupling E N₀ - Lavg ω coupling E (2 * N₀) < 3 * η := by
    have h1 := (abs_lt.mp hL1_close).2
    have h2 := (abs_lt.mp hL2_close).1
    linarith only [h1, h2, hLN₀_hi0, hL2N₀_lo0]
  have hδ₀_ub_c : Lavg ω coupling E N₀ - Lavg ω coupling E (2 * N₀) ≤
      lyapunovExponent ω₀ coupling₀ E₀ / 32 := by
    linarith only [hδ₀_small, hη_γ, hL₀_pos]
  have hprop9 := lyapunov_approx_of_rat_approx hE_B hκ0 hκ1 hL₀_pos hκ_ub hcop₀ happ_ω ht_c
    hN₀_lo_c hN₀_hi hLN₀_lb_c hδ₀_ub_c
  have hE0_ε : Real.exp (-(κ * (q₀ : ℝ)) / 6400) ≤ ε / 4 := hq₀_small.trans (min_le_right _ _)
  have htri1 := abs_sub_le (lyapunovExponent ω coupling E) (Lavg ω coupling E N₀)
    (lyapunovExponent ω₀ coupling₀ E₀)
  have htri2 := abs_sub_le (Lavg ω coupling E N₀) (Lavg ω₀ coupling₀ E₀ N₀)
    (lyapunovExponent ω₀ coupling₀ E₀)
  have hbase_close : |Lavg ω₀ coupling₀ E₀ N₀ - lyapunovExponent ω₀ coupling₀ E₀| < η := by
    rw [abs_of_nonneg (by linarith only [hLN₀_lo0])]; linarith only [hLN₀_hi0]
  linarith only [htri1, htri2, hprop9, hδ₀_small, hE0_ε, hL1_close, hbase_close, hη_ε, hε]

/-- Helper for Theorem 1: pick a large coprime rational approximation `(a₀, q₀)` and initial scale
`N₀` satisfying all Proposition 9 thresholds and `η`-convergence of `Lavg` at
`(ω₀, coupling₀, E₀)`. -/
private theorem exists_lyapunov_cont_scale {ω₀ coupling₀ E₀ ε κ η : ℝ}
    (hω₀ : Irrational ω₀) (hL₀_pos : 0 < lyapunovExponent ω₀ coupling₀ E₀)
    (hε : 0 < ε) (hκ0 : 0 < κ) (hη_pos : 0 < η) :
    ∃ (a₀ : ℤ) (q₀ N₀ : ℕ),
      Int.gcd a₀ q₀ = 1 ∧
      |ω₀ - (a₀ : ℝ) / q₀| < 1 / ((q₀ : ℝ) ^ 2) ∧
      1000 ≤ κ ^ 2 * (q₀ : ℝ) ∧
      (10 : ℝ) ^ 9 * C0bound (|E₀| + 1) (|coupling₀| + 1) / κ ≤
        Real.exp (κ * (q₀ : ℝ) / 3200) ∧
      200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 ≤
        Real.exp ((q₀ : ℝ) / 20) ∧
      Real.exp (-(κ * (q₀ : ℝ)) / 6400) ≤
        min (min (1 / 2) (lyapunovExponent ω₀ coupling₀ E₀ / 16)) (ε / 4) ∧
      200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 ≤ (N₀ : ℝ) ∧
      (N₀ : ℝ) ≤ Real.exp ((q₀ : ℝ) / 10) ∧
      lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω₀ coupling₀ E₀ N₀ ∧
      Lavg ω₀ coupling₀ E₀ N₀ < lyapunovExponent ω₀ coupling₀ E₀ + η ∧
      lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω₀ coupling₀ E₀ (2 * N₀) := by
  have hCmax_ge : 1 / 4 ≤ C0bound (|E₀| + 1) (|coupling₀| + 1) := C0bound_ge_quarter _ _
  have hCmax_pos : 0 < C0bound (|E₀| + 1) (|coupling₀| + 1) := by linarith only [hCmax_ge]
  obtain ⟨N_conv0, hN_conv0⟩ :=
    Metric.tendsto_atTop.mp (tendsto_lyapunovSum_div ω₀ coupling₀ E₀) η hη_pos
  have hN_conv : ∀ N : ℕ, max 1 N_conv0 ≤ N →
      lyapunovExponent ω₀ coupling₀ E₀ ≤ Lavg ω₀ coupling₀ E₀ N ∧
        Lavg ω₀ coupling₀ E₀ N < lyapunovExponent ω₀ coupling₀ E₀ + η := by
    intro N hN
    have h1 : N ≠ 0 := by omega
    have hlo := lyapunovExponent_le_div ω₀ coupling₀ E₀ h1
    have hd := hN_conv0 N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq] at hd
    exact ⟨hlo, by linarith only [(abs_lt.mp hd).2]⟩
  obtain ⟨Q_min, hQ_min⟩ :=
    exists_lyapunov_cont_thresholds hCmax_pos hκ0 hL₀_pos hε (max 1 N_conv0)
  obtain ⟨a₀, q₀, hq₀_ge_min, _, hcop₀, happ₀⟩ := exists_coprime_rat_approx_ge hω₀ Q_min
  obtain ⟨hq₀_20, hq₀_κ, hq₀_Nconv, hq₀_exp, hq₀_lin, hq₀_small⟩ := hQ_min q₀ hq₀_ge_min
  let N₀ : ℕ := Nat.ceil (200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2)
  have hN₀_ge : 200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 ≤ (N₀ : ℝ) :=
    Nat.le_ceil _
  have hN₀_ge_conv : max 1 N_conv0 ≤ N₀ := by
    have h1 : 50 * (q₀ : ℝ) / κ ^ 2 ≤
        200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 := by
      gcongr; linarith only [hCmax_ge]
    exact_mod_cast (hq₀_Nconv.trans (h1.trans hN₀_ge))
  have hN₀_hi : (N₀ : ℝ) ≤ Real.exp ((q₀ : ℝ) / 10) := by
    have h1 : (N₀ : ℝ) ≤ 200 * C0bound (|E₀| + 1) (|coupling₀| + 1) * (q₀ : ℝ) / κ ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hq20R : (20 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_20
    have he1 : (2 : ℝ) ≤ Real.exp ((q₀ : ℝ) / 20) := by
      have := Real.add_one_le_exp ((q₀ : ℝ) / 20); linarith only [this, hq20R]
    have hsq : Real.exp ((q₀ : ℝ) / 10) =
        Real.exp ((q₀ : ℝ) / 20) * Real.exp ((q₀ : ℝ) / 20) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [h1, hq₀_lin, he1, hsq]
  obtain ⟨hLN₀_lo0, hLN₀_hi0⟩ := hN_conv N₀ hN₀_ge_conv
  obtain ⟨hL2N₀_lo0, _⟩ := hN_conv (2 * N₀) (by omega)
  exact ⟨a₀, q₀, N₀, hcop₀, happ₀, hq₀_κ, hq₀_exp, hq₀_lin, hq₀_small, hN₀_ge, hN₀_hi,
    hLN₀_lo0, hLN₀_hi0, hL2N₀_lo0⟩

/-- **Bourgain–Jitomirskaya (2002) Theorem 1 (Joint Continuity of the Lyapunov Exponent):**
for every irrational frequency `ω₀` and every coupling `coupling₀` and energy `E₀`, the map
`(ω, coupling, E) ↦ lyapunovExponent ω coupling E` is continuous at `(ω₀, coupling₀, E₀)`. -/
public theorem continuousAt_lyapunovExponent_joint_of_irrational
    {ω₀ : ℝ} (hω₀ : Irrational ω₀) (coupling₀ E₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => lyapunovExponent p.1 p.2.1 p.2.2) (ω₀, coupling₀, E₀) := by
  have hL₀_nn : 0 ≤ lyapunovExponent ω₀ coupling₀ E₀ :=
    (le_max_left 0 _).trans (lyapunovExponent_ge_max_log ω₀ coupling₀ E₀)
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hL₀_nn with hL₀_zero | hL₀_pos
  · have husc := upperSemicontinuous_lyapunovExponent_joint (ω₀, coupling₀, E₀) ε
      (by change lyapunovExponent ω₀ coupling₀ E₀ < ε; rw [← hL₀_zero]; exact hε)
    rw [Metric.eventually_nhds_iff] at husc
    obtain ⟨δ, hδ, hball⟩ := husc
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have hlt : lyapunovExponent p.1 p.2.1 p.2.2 < ε := hball hp
    have hnn : 0 ≤ lyapunovExponent p.1 p.2.1 p.2.2 :=
      (le_max_left 0 _).trans (lyapunovExponent_ge_max_log p.1 p.2.1 p.2.2)
    rw [Real.dist_eq]
    change |lyapunovExponent p.1 p.2.1 p.2.2 - lyapunovExponent ω₀ coupling₀ E₀| < ε
    rw [← hL₀_zero, sub_zero, abs_of_nonneg hnn]
    exact hlt
  obtain ⟨κ, hκ0, hκ1, hκ_ub⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ κ ≤ lyapunovExponent ω₀ coupling₀ E₀ / 40 :=
    ⟨min (1 / 2) (lyapunovExponent ω₀ coupling₀ E₀ / 40),
      lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
  obtain ⟨η, hη_pos, hη_ε, hη_γ⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ ε / 16 ∧ η ≤ lyapunovExponent ω₀ coupling₀ E₀ / 128 :=
    ⟨min (ε / 16) (lyapunovExponent ω₀ coupling₀ E₀ / 128),
      lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a₀, q₀, N₀, hcop₀, happ₀, hq₀_κ, hq₀_exp, hq₀_lin, hq₀_small, hN₀_ge, hN₀_hi,
      hLN₀_lo0, hLN₀_hi0, hL2N₀_lo0⟩ :=
    exists_lyapunov_cont_scale hω₀ hL₀_pos hε hκ0 hη_pos
  have hcont_N₀ : Continuous fun p : ℝ × ℝ × ℝ => Lavg p.1 p.2.1 p.2.2 N₀ :=
    (continuous_lyapunovSum_joint N₀).div_const _
  have hcont_2N₀ : Continuous fun p : ℝ × ℝ × ℝ => Lavg p.1 p.2.1 p.2.2 (2 * N₀) :=
    (continuous_lyapunovSum_joint (2 * N₀)).div_const _
  obtain ⟨δ1, hδ1, hball1⟩ :=
    Metric.continuousAt_iff.mp (hcont_N₀.continuousAt (x := (ω₀, coupling₀, E₀))) η hη_pos
  obtain ⟨δ2, hδ2, hball2⟩ :=
    Metric.continuousAt_iff.mp (hcont_2N₀.continuousAt (x := (ω₀, coupling₀, E₀))) η hη_pos
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_gap, hδ_1, hδ_2⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ 1 / ((q₀ : ℝ) ^ 2) - |ω₀ - (a₀ : ℝ) / (q₀ : ℝ)| ∧
        δ ≤ δ1 ∧ δ ≤ δ2 :=
    ⟨min (min 1 (1 / ((q₀ : ℝ) ^ 2) - |ω₀ - (a₀ : ℝ) / (q₀ : ℝ)|)) (min δ1 δ2),
      lt_min (lt_min one_pos (sub_pos.mpr happ₀)) (lt_min hδ1 hδ2),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ_pos, fun p hp => ?_⟩
  rcases p with ⟨ω, coupling, E⟩
  have hdist_ω : |ω - ω₀| < δ := by
    have h1 : dist ω ω₀ ≤ dist (ω, coupling, E) (ω₀, coupling₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h1; linarith only [h1, hp]
  have hdist_c : |coupling - coupling₀| < δ := by
    have h1 : dist (coupling, E) (coupling₀, E₀) ≤ dist (ω, coupling, E) (ω₀, coupling₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist coupling coupling₀ ≤ dist (coupling, E) (coupling₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h2; linarith only [h1, h2, hp]
  have hdist_E : |E - E₀| < δ := by
    have h1 : dist (coupling, E) (coupling₀, E₀) ≤ dist (ω, coupling, E) (ω₀, coupling₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist E E₀ ≤ dist (coupling, E) (coupling₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at h2; linarith only [h1, h2, hp]
  have hE_B : |E| ≤ |E₀| + 1 := by
    have htri : |E| ≤ |E - E₀| + |E₀| := by simpa using abs_add_le (E - E₀) E₀
    linarith only [htri, hdist_E, hδ_le1]
  have hc_Λ : |coupling| ≤ |coupling₀| + 1 := by
    have htri : |coupling| ≤ |coupling - coupling₀| + |coupling₀| := by
      simpa using abs_add_le (coupling - coupling₀) coupling₀
    linarith only [htri, hdist_c, hδ_le1]
  have happ_ω : |ω - (a₀ : ℝ) / (q₀ : ℝ)| < 1 / ((q₀ : ℝ) ^ 2) := by
    have htri := abs_sub_le ω ω₀ ((a₀ : ℝ) / (q₀ : ℝ))
    linarith only [htri, hdist_ω, hδ_gap]
  have hL1_close : |Lavg ω coupling E N₀ - Lavg ω₀ coupling₀ E₀ N₀| < η := by
    have h := hball1 (lt_of_lt_of_le hp hδ_1); rwa [Real.dist_eq] at h
  have hL2_close : |Lavg ω coupling E (2 * N₀) - Lavg ω₀ coupling₀ E₀ (2 * N₀)| < η := by
    have h := hball2 (lt_of_lt_of_le hp hδ_2); rwa [Real.dist_eq] at h
  rw [Real.dist_eq]
  exact lyapunov_joint_point_bound hL₀_pos hε hκ0 hκ1 hκ_ub hη_ε hη_γ
    hcop₀ happ_ω hE_B hc_Λ hq₀_κ hq₀_exp hq₀_lin hq₀_small hN₀_ge hN₀_hi
    hLN₀_lo0 hLN₀_hi0 hL2N₀_lo0 hL1_close hL2_close

/-- Continuity in energy `E` at every irrational frequency `α` and every real coupling `λ`. -/
public theorem continuous_lyapunovExponent_energy_of_irrational
    {α : ℝ} (hα : Irrational α) (coupling : ℝ) :
    Continuous (fun E : ℝ => lyapunovExponent α coupling E) := by
  refine continuous_iff_continuousAt.mpr fun E₀ => ?_
  have hjoint := continuousAt_lyapunovExponent_joint_of_irrational hα coupling E₀
  have hmap : Continuous (fun E : ℝ => (α, coupling, E)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => lyapunovExponent p.1 p.2.1 p.2.2)
    (f := fun E : ℝ => (α, coupling, E)) hjoint hmap.continuousAt

end Continuity

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
