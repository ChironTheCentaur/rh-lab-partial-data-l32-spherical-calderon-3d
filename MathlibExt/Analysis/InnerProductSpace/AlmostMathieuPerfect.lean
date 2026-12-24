/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Perfect
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuResolvent
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuWronskian

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Perfectness of the Almost Mathieu Spectrum for Irrational Frequency

For every irrational frequency `α`, every real coupling `λ`, and every phase `θ`, we prove that
the spectrum `σ(H_{α, λ, θ})` of the almost Mathieu operator on `ℓ²(ℤ, ℂ)` has no isolated points
and is therefore a **perfect set** (`Perfect (spectrum ℂ (almostMathieuCLM α coupling θ))`).

Combined with nonemptiness and compactness (`AlmostMathieu.lean`), this establishes three of the
four Cantor-set properties in the Avila–Jitomirskaya Ten Martini theorem (leaving only total
disconnectedness for `λ ≠ 0`).

## Proof outline

Suppose `z₀ ∈ σ(H_{α, λ, θ})` were isolated at distance `δ > 0` from the rest of the spectrum.
Since `H_{α, λ, θ}` is self-adjoint, `z₀ = (E₀ : ℂ)` with `E₀ ∈ spectrum ℝ H_{α, λ, θ}` isolated.
Let `g(t) = max(0, 1 - |t - E₀| / δ)` and consider the continuous-functional-calculus spectral
projection `P_ψ = cfc g (H_{α, λ, ψ})`:

1. `P_θ` is a nonzero self-adjoint idempotent (`P_θ * P_θ = P_θ`, `IsSelfAdjoint P_θ`, `P_θ ≠ 0`)
   whose range lies inside `ker(H_{α, λ, θ} - E₀)`.
2. By Wronskian simplicity (`eigen_eq_smul_of_eigen`), `ran(P_θ)` is 1-dimensional: picking a unit
   vector `e ∈ ran(P_θ)` gives `‖P_θ (δ_k)‖ = ‖e k‖` for every `k : ℤ`, whence
   `‖P_θ (δ_k)‖ → 0` along `cofinite` (`tendsto_zero_of_ellTwo`).
3. Shift conjugation `T ↦ B T S` is a continuous `⋆`-algebra homomorphism satisfying
   `B H_ψ S = H_{ψ + α}`, so `StarAlgHom.map_cfc` yields
   `‖P_{θ + k α} (δ_0)‖ = ‖P_θ (δ_k)‖` for every `k : ℤ`.
4. By `Continuous.cfc'`, `φ(ψ) := ‖P_ψ (δ_0)‖` is continuous and `1`-periodic, and positive at
   some `θ₀ = θ + k₀ α` since `P_θ ≠ 0`. Density of `ℤ α + ℤ` in `ℝ` produces arbitrarily large
   `|k|` with `φ(θ + k α) > φ(θ₀) / 2`, contradicting `‖P_θ (δ_k)‖ → 0`.

## Main results

* `shiftConjStarAlgHom`: shift conjugation `T ↦ B T S` as a continuous `⋆`-algebra endomorphism.
* `perfect_spectrum_almostMathieuCLM_of_irrational`: `Perfect (spectrum ℂ (almostMathieuCLM α λ θ))`
  for all irrational `α` and all `λ, θ : ℝ`.
* `ten_martini_nonempty_compact_perfect`: nonempty, compact, and perfect spectrum for all
  irrational `α`.
-/

@[expose] public section

open scoped InnerProductSpace
open Filter Topology

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

private noncomputable local instance :
    IsometricContinuousFunctionalCalculus ℝ (EllTwo →L[ℂ] EllTwo) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

section ShiftConjugation

/-- Conjugation by the bilateral shift `T ↦ B T S` as a `ℂ`-linear `⋆`-algebra endomorphism of
`EllTwo →L[ℂ] EllTwo`. -/
noncomputable def shiftConjStarAlgHom :
    (EllTwo →L[ℂ] EllTwo) →⋆ₐ[ℂ] (EllTwo →L[ℂ] EllTwo) where
  toFun T := bilateralBackwardCLM * T * bilateralShiftCLM
  map_one' := by
    simp only [mul_one]
    exact bilateralBackward_comp_bilateralShift
  map_mul' T₁ T₂ := by
    have hSB : (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) * bilateralBackwardCLM = 1 :=
      bilateralShift_comp_bilateralBackward
    calc bilateralBackwardCLM * (T₁ * T₂) * bilateralShiftCLM
        = bilateralBackwardCLM * T₁ * (1 * T₂) * bilateralShiftCLM := by
            simp only [one_mul, mul_assoc]
      _ = bilateralBackwardCLM * T₁ * ((bilateralShiftCLM * bilateralBackwardCLM) * T₂) *
            bilateralShiftCLM := by rw [hSB]
      _ = (bilateralBackwardCLM * T₁ * bilateralShiftCLM) *
            (bilateralBackwardCLM * T₂ * bilateralShiftCLM) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' T₁ T₂ := by simp [mul_add, add_mul]
  commutes' c := by
    have hBS : (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) * bilateralShiftCLM = 1 :=
      bilateralBackward_comp_bilateralShift
    change bilateralBackwardCLM * (c • (1 : EllTwo →L[ℂ] EllTwo)) * bilateralShiftCLM =
      c • (1 : EllTwo →L[ℂ] EllTwo)
    rw [mul_smul_comm, smul_mul_assoc, mul_one, hBS]
  map_star' T := by
    have hstarB : star (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) = bilateralShiftCLM := by
      rw [← adjoint_bilateralShiftCLM (𝕜 := ℂ), ← ContinuousLinearMap.star_eq_adjoint, star_star]
    have hstarS : star (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) = bilateralBackwardCLM := by
      rw [ContinuousLinearMap.star_eq_adjoint, adjoint_bilateralShiftCLM]
    rw [star_mul, star_mul, hstarS, hstarB, mul_assoc]

theorem shiftConjStarAlgHom_apply (T : EllTwo →L[ℂ] EllTwo) :
    shiftConjStarAlgHom T = bilateralBackwardCLM * T * bilateralShiftCLM :=
  rfl

theorem continuous_shiftConjStarAlgHom : Continuous shiftConjStarAlgHom := by
  change Continuous fun T : EllTwo →L[ℂ] EllTwo =>
    bilateralBackwardCLM * T * bilateralShiftCLM
  fun_prop

theorem shiftConjStarAlgHom_almostMathieuCLM (α coupling θ : ℝ) :
    shiftConjStarAlgHom (almostMathieuCLM α coupling θ) =
      almostMathieuCLM α coupling (θ + α) :=
  shift_conj_almostMathieuCLM α coupling θ

private theorem bilateralShiftCLM_single (n : ℤ) :
    (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) (lp.single 2 n (1 : ℂ)) =
      lp.single 2 (n + 1) (1 : ℂ) := by
  ext m
  simp only [bilateralShiftCLM_apply, bilateralShiftFun_apply, lp.single_apply]
  by_cases h : m - 1 = n
  · have hm : m = n + 1 := by omega
    simp [hm]
  · have hm : m ≠ n + 1 := by omega
    simp [h, hm]

private theorem norm_bilateralBackwardCLM_apply (u : EllTwo) :
    ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) u‖ = ‖u‖ := by
  have h1 : ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) u‖ ≤ ‖u‖ := by
    calc ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) u‖
        ≤ ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo)‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ = 1 * ‖u‖ := by rw [norm_bilateralBackwardCLM]
      _ = ‖u‖ := one_mul _
  have h2 : ‖u‖ ≤ ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) u‖ := by
    have hcomp : bilateralShiftCLM (bilateralBackwardCLM u) = u := by
      have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T u)
        (bilateralShift_comp_bilateralBackward (𝕜 := ℂ))
      simpa using this
    calc ‖u‖ = ‖bilateralShiftCLM (bilateralBackwardCLM u)‖ := by rw [hcomp]
      _ ≤ ‖(bilateralShiftCLM : EllTwo →L[ℂ] EllTwo)‖ * ‖bilateralBackwardCLM u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = 1 * ‖bilateralBackwardCLM u‖ := by rw [norm_bilateralShiftCLM]
      _ = ‖bilateralBackwardCLM u‖ := one_mul _
  exact le_antisymm h1 h2

private theorem norm_cfc_almostMathieuCLM_shift_step (g : ℝ → ℝ) (hg : Continuous g)
    (α coupling θ : ℝ) (n : ℤ) :
    ‖cfc g (almostMathieuCLM α coupling (θ + α)) (lp.single 2 n (1 : ℂ))‖ =
      ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 (n + 1) (1 : ℂ))‖ := by
  have hmap :
      shiftConjStarAlgHom (cfc g (almostMathieuCLM α coupling θ)) =
        cfc g (almostMathieuCLM α coupling (θ + α)) := by
    rw [← shiftConjStarAlgHom_almostMathieuCLM α coupling θ]
    exact shiftConjStarAlgHom.map_cfc g (almostMathieuCLM α coupling θ)
      hg.continuousOn continuous_shiftConjStarAlgHom
      (isSelfAdjoint_almostMathieuCLM α coupling θ)
      (by rw [shiftConjStarAlgHom_almostMathieuCLM]; exact isSelfAdjoint_almostMathieuCLM _ _ _)
  rw [← hmap, shiftConjStarAlgHom_apply]
  change ‖bilateralBackwardCLM (cfc g (almostMathieuCLM α coupling θ)
    (bilateralShiftCLM (lp.single 2 n (1 : ℂ))))‖ = _
  rw [norm_bilateralBackwardCLM_apply, bilateralShiftCLM_single]

private theorem norm_cfc_almostMathieuCLM_shift_int (g : ℝ → ℝ) (hg : Continuous g)
    (α coupling θ : ℝ) (k : ℤ) :
    ‖cfc g (almostMathieuCLM α coupling (θ + (k : ℝ) * α)) (lp.single 2 (0 : ℤ) (1 : ℂ))‖ =
      ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k (1 : ℂ))‖ := by
  have hgen : ∀ (k : ℤ) (ψ : ℝ) (n : ℤ),
      ‖cfc g (almostMathieuCLM α coupling (ψ + (k : ℝ) * α)) (lp.single 2 n (1 : ℂ))‖ =
        ‖cfc g (almostMathieuCLM α coupling ψ) (lp.single 2 (n + k) (1 : ℂ))‖ := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro ψ n
      simp
    · intro m ih ψ n
      have harg : ψ + (((m : ℤ) + 1 : ℤ) : ℝ) * α = (ψ + (m : ℝ) * α) + α := by
        push_cast; ring
      have hih : ‖cfc g (almostMathieuCLM α coupling (ψ + (m : ℝ) * α))
          (lp.single 2 (n + 1) (1 : ℂ))‖ =
          ‖cfc g (almostMathieuCLM α coupling ψ) (lp.single 2 (n + 1 + (m : ℤ)) (1 : ℂ))‖ := by
        simpa [Int.cast_natCast] using ih ψ (n + 1)
      rw [harg, norm_cfc_almostMathieuCLM_shift_step g hg α coupling (ψ + (m : ℝ) * α) n, hih,
        show n + 1 + (m : ℤ) = n + ((m : ℤ) + 1) by ring]
    · intro m ih ψ n
      have harg : ψ + ((-(m : ℤ) : ℤ) : ℝ) * α =
          (ψ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * α) + α := by push_cast; ring
      have hstep := norm_cfc_almostMathieuCLM_shift_step g hg α coupling
        (ψ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * α) (n - 1)
      have hn1 : n - 1 + 1 = n := by ring
      rw [hn1, ← harg] at hstep
      have hih := ih ψ (n - 1)
      have heq : n - 1 + -(m : ℤ) = n + (-(m : ℤ) - 1) := by ring
      rw [heq] at hih
      rw [← hstep, hih]
  simpa only [zero_add] using hgen k θ 0

end ShiftConjugation

section PerfectSpectrum

private theorem inner_single_eq (u : EllTwo) (k : ℤ) :
    ⟪u, lp.single 2 k (1 : ℂ)⟫_ℂ = star (u k) := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single k]
  · simp [lp.single_apply]
  · intro m hm
    simp [lp.single_apply, hm]

private theorem exists_single_ne_zero_of_isSelfAdjoint {P : EllTwo →L[ℂ] EllTwo}
    (hPsa : IsSelfAdjoint P) (hPne : P ≠ 0) :
    ∃ k : ℤ, P (lp.single 2 k (1 : ℂ)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hPne
  ext u k
  have hsym : ⟪P u, lp.single 2 k (1 : ℂ)⟫_ℂ = ⟪u, P (lp.single 2 k (1 : ℂ))⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPsa) u (lp.single 2 k (1 : ℂ))
  have h1 : ⟪P u, lp.single 2 k (1 : ℂ)⟫_ℂ = 0 := by
    rw [hsym, h k, inner_zero_right]
  rw [inner_single_eq] at h1
  simpa using congrArg star h1

private theorem exists_large_int_approx_of_irrational {α : ℝ} (hα : Irrational α)
    (t : ℝ) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ k m : ℤ, (N : ℤ) < |k| ∧ |(k : ℝ) * α + (m : ℝ) - t| < η := by
  set B : ℤ := ⌈|t| + η + (N : ℝ) * |α|⌉ + 1
  let S : Set ℝ :=
    ⋃ k ∈ Set.Icc (-(N : ℤ)) (N : ℤ),
      ⋃ m ∈ Set.Icc (-B) B, {(k : ℝ) * α + (m : ℝ)}
  have hSfin : S.Finite :=
    (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).biUnion fun _ _ =>
      (Set.finite_Icc (-B) B).biUnion fun _ _ => Set.finite_singleton _
  have hopen : IsOpen (Metric.ball t η \ S) := Metric.isOpen_ball.sdiff hSfin.isClosed
  have hne : (Metric.ball t η \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hinf : (Metric.ball t η).Infinite := by
      have hsub : Set.Ioo (t - η) (t + η) ⊆ Metric.ball t η := by
        intro x hx
        simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (Set.Ioo_infinite (by linarith)).mono hsub
    exact hinf (hSfin.subset hemp)
  have hdense : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  obtain ⟨x, ⟨hx_ball, hx_notS⟩, hx_mem⟩ := hdense.inter_open_nonempty _ hopen hne
  have hform : ∀ y ∈ AddSubgroup.closure ({α, 1} : Set ℝ),
      ∃ k m : ℤ, y = (k : ℝ) * α + (m : ℝ) := by
    intro y hy
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro a b _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
      exact ⟨k₁ + k₂, m₁ + m₂, by push_cast; ring⟩
    · rintro a _ ⟨k, m, rfl⟩
      exact ⟨-k, -m, by push_cast; ring⟩
  obtain ⟨k, m, rfl⟩ := hform x hx_mem
  have hdist : |(k : ℝ) * α + (m : ℝ) - t| < η := by
    simpa [Real.dist_eq] using hx_ball
  refine ⟨k, m, ?_, hdist⟩
  by_contra hk_le
  push Not at hk_le
  apply hx_notS
  have hk_real : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hk_le
  have hm_real : |(m : ℝ)| ≤ |t| + η + (N : ℝ) * |α| := by
    have h1 : |(m : ℝ)| = |((k : ℝ) * α + (m : ℝ) - t) + t - (k : ℝ) * α| := by ring_nf
    rw [h1]
    calc |((k : ℝ) * α + (m : ℝ) - t) + t - (k : ℝ) * α|
        ≤ |((k : ℝ) * α + (m : ℝ) - t) + t| + |(k : ℝ) * α| := abs_sub _ _
      _ ≤ (|(k : ℝ) * α + (m : ℝ) - t| + |t|) + |(k : ℝ)| * |α| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul]
      _ ≤ η + |t| + (N : ℝ) * |α| := by
          gcongr
      _ = |t| + η + (N : ℝ) * |α| := by ring
  have hm_ceil : |m| ≤ ⌈|t| + η + (N : ℝ) * |α|⌉ := by
    have hcast : ((|m| : ℤ) : ℝ) ≤ |t| + η + (N : ℝ) * |α| := by
      simpa [Int.cast_abs] using hm_real
    exact_mod_cast hcast.trans (Int.le_ceil _)
  have hm_B : |m| ≤ B := by omega
  exact Set.mem_iUnion₂.mpr ⟨k, abs_le.mp hk_le, Set.mem_iUnion₂.mpr ⟨m, abs_le.mp hm_B, rfl⟩⟩

private theorem norm_cfc_tendsto_zero_of_isolated {α coupling θ E₀ δ : ℝ} (hδ : 0 < δ)
    (hE₀ : E₀ ∈ spectrum ℝ (almostMathieuCLM α coupling θ))
    (hiso : ∀ t ∈ spectrum ℝ (almostMathieuCLM α coupling θ), |t - E₀| < δ → t = E₀) :
    let g : ℝ → ℝ := fun t => max 0 (1 - |t - E₀| / δ)
    let P : EllTwo →L[ℂ] EllTwo := cfc g (almostMathieuCLM α coupling θ)
    P ≠ 0 ∧ IsSelfAdjoint P ∧
      Tendsto (fun k : ℤ => ‖P (lp.single 2 k (1 : ℂ))‖) cofinite (𝓝 0) := by
  intro g P
  set H := almostMathieuCLM α coupling θ
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_almostMathieuCLM α coupling θ
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg_E₀ : g E₀ = 1 := by
    simp [g]
  have hg_other : ∀ t ∈ spectrum ℝ H, t ≠ E₀ → g t = 0 := by
    intro t ht hne
    have hge : δ ≤ |t - E₀| := by
      by_contra hlt
      push Not at hlt
      exact hne (hiso t ht hlt)
    have hdiv : 1 ≤ |t - E₀| / δ := (one_le_div hδ).mpr hge
    simp only [g, max_eq_left_iff]
    linarith
  have hPsa : IsSelfAdjoint P := cfc_predicate g H
  have hPsq : P * P = P := by
    change cfc g H * cfc g H = cfc g H
    rw [← cfc_mul g g H]
    refine cfc_congr fun t ht => ?_
    by_cases hte : t = E₀
    · subst hte; simp [hg_E₀]
    · simp [hg_other t ht hte]
  have hPeigen : ∀ u : EllTwo, H (P u) = (E₀ : ℂ) • P u := by
    have hzero : (H - algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E₀) * P = 0 := by
      have hsub : H - algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E₀ = cfc (fun t : ℝ => t - E₀) H := by
        rw [cfc_sub (fun t => t) (fun _ => E₀) H, cfc_id' ℝ H, cfc_const E₀ H]
      rw [hsub]
      change cfc (fun t : ℝ => t - E₀) H * cfc g H = 0
      rw [← cfc_mul (fun t : ℝ => t - E₀) g H, ← cfc_zero ℝ H]
      refine cfc_congr fun t ht => ?_
      by_cases hte : t = E₀
      · subst hte; simp
      · simp [hg_other t ht hte]
    intro u
    have h0 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T u) hzero
    change H (P u) - (algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E₀) (P u) = 0 at h0
    have halg : (algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E₀) (P u) = (E₀ : ℂ) • P u := by
      rw [Algebra.algebraMap_eq_smul_one]
      change E₀ • P u = (E₀ : ℂ) • P u
      exact (Complex.coe_smul E₀ (P u)).symm
    rw [halg, sub_eq_zero] at h0
    exact h0
  have hPne : P ≠ 0 := by
    intro hP0
    have h1mem : (1 : ℝ) ∈ spectrum ℝ P := by
      have hmap := cfc_map_spectrum (R := ℝ) (f := g) (a := H) hHsa hg_cont.continuousOn
      rw [← hg_E₀]
      have : g E₀ ∈ g '' spectrum ℝ H := ⟨E₀, hE₀, rfl⟩
      rwa [← hmap] at this
    rw [hP0] at h1mem
    have h0spec : spectrum ℝ (0 : EllTwo →L[ℂ] EllTwo) = {0} := by
      ext r
      simp only [spectrum.mem_iff, sub_zero, Set.mem_singleton_iff]
      constructor
      · intro hr
        by_contra hr0
        exact hr (IsUnit.map (algebraMap ℝ (EllTwo →L[ℂ] EllTwo)) (isUnit_iff_ne_zero.mpr hr0))
      · rintro rfl
        rw [map_zero]
        intro hu
        have h10 : (1 : EllTwo →L[ℂ] EllTwo) = 0 := by
          obtain ⟨u, hu⟩ := hu
          have := u.mul_inv
          rw [hu, zero_mul] at this
          exact this.symm
        have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h10
        simp at this
    rw [h0spec, Set.mem_singleton_iff] at h1mem
    norm_num at h1mem
  refine ⟨hPne, hPsa, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : EllTwo, P w ≠ 0 := by
    by_contra h
    push Not at h
    exact hPne (ContinuousLinearMap.ext h)
  set v : EllTwo := P w
  have hv_ne : v ≠ 0 := hw
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set e : EllTwo := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have he_norm : ‖e‖ = 1 := by
    rw [show e = ((‖v‖⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
  have hPe : P e = e := by
    simp only [e, map_smul, v]
    have hPw : P (P w) = P w := by
      have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T w) hPsq
      simpa using this
    rw [hPw]
  have hHe : H e = (E₀ : ℂ) • e := by
    rw [← hPe]
    exact hPeigen e
  have hnorm_eq : ∀ k : ℤ, ‖P (lp.single 2 k (1 : ℂ))‖ = ‖e k‖ := by
    intro k
    obtain ⟨c, hc⟩ := eigen_eq_smul_of_eigen (hPeigen (lp.single 2 k (1 : ℂ))) hHe he_ne
    have hinner : ⟪e, P (lp.single 2 k (1 : ℂ))⟫_ℂ = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]
      simp
    have hsym : ⟪P e, lp.single 2 k (1 : ℂ)⟫_ℂ = ⟪e, P (lp.single 2 k (1 : ℂ))⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPsa) e (lp.single 2 k (1 : ℂ))
    have hinner2 : ⟪e, P (lp.single 2 k (1 : ℂ))⟫_ℂ = star (e k) := by
      rw [← hsym, hPe, inner_single_eq]
    have hc_eq : c = star (e k) := hinner.symm.trans hinner2
    rw [hc, hc_eq, norm_smul, he_norm, mul_one, norm_star]
  simp_rw [hnorm_eq]
  have hsum : Summable fun k : ℤ => ‖e k‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp e).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hsq : Tendsto (fun k : ℤ => ‖e k‖ ^ 2) cofinite (𝓝 0) := by
    have := hsum.tendsto_cofinite_zero
    simpa using this
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt

/-- **Perfectness of the almost Mathieu spectrum for irrational frequency.**
For every irrational `α` and all `coupling, θ : ℝ`, the spectrum
`spectrum ℂ (almostMathieuCLM α coupling θ)` is a perfect set (closed with no isolated points). -/
public theorem perfect_spectrum_almostMathieuCLM_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    Perfect (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  refine ⟨spectrum.isClosed _, ?_⟩
  rw [preperfect_iff_nhds]
  intro z₀ hz₀ U hU
  by_contra hno
  push Not at hno
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hz₀_im : z₀.im = 0 := im_eq_zero_of_mem_spectrum_almostMathieuCLM hz₀
  set E₀ : ℝ := z₀.re
  have hz₀_eq : z₀ = (E₀ : ℂ) := by
    apply Complex.ext
    · simp [E₀]
    · simpa using hz₀_im
  have hE₀_mem : E₀ ∈ spectrum ℝ (almostMathieuCLM α coupling θ) := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa [← hz₀_eq] using hz₀
  have hiso : ∀ t ∈ spectrum ℝ (almostMathieuCLM α coupling θ), |t - E₀| < δ → t = E₀ := by
    intro t ht hlt
    have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
      have := (spectrum.algebraMap_mem_iff ℂ).mpr ht
      simpa using this
    have hdist : dist (t : ℂ) z₀ < δ := by
      rw [hz₀_eq, Complex.dist_eq]
      simpa [← Complex.ofReal_sub, Complex.norm_real] using hlt
    have hmemU : (t : ℂ) ∈ U := hball hdist
    have hteq : (t : ℂ) = z₀ := hno (t : ℂ) ⟨hmemU, htC⟩
    exact Complex.ofReal_injective (hteq.trans hz₀_eq)
  let g : ℝ → ℝ := fun t => max 0 (1 - |t - E₀| / δ)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  obtain ⟨hPne, hPsa, hPtend⟩ := norm_cfc_tendsto_zero_of_isolated hδpos hE₀_mem hiso
  obtain ⟨k₀, hk₀⟩ := exists_single_ne_zero_of_isSelfAdjoint hPsa hPne
  let φ : ℝ → ℝ := fun ψ => ‖cfc g (almostMathieuCLM α coupling ψ) (lp.single 2 (0 : ℤ) (1 : ℂ))‖
  have hφ_cont : Continuous φ := by
    have hcfc_cont : Continuous fun ψ : ℝ => cfc g (almostMathieuCLM α coupling ψ) := by
      let M : ℝ := 2 + 2 * |coupling|
      refine Continuous.cfc' (isCompact_Icc (a := -M) (b := M)) g
        (continuous_almostMathieuCLM_phase α coupling) (fun ψ t ht => ?_)
        hg_cont.continuousOn (fun ψ => isSelfAdjoint_almostMathieuCLM α coupling ψ)
      have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling ψ) := by
        have := (spectrum.algebraMap_mem_iff ℂ).mpr ht
        simpa using this
      have hle : |t| ≤ M := by
        simpa [Complex.norm_real] using norm_le_of_mem_spectrum_almostMathieuCLM htC
      exact abs_le.mp hle
    exact (hcfc_cont.clm_apply continuous_const).norm
  have hφ_per : ∀ ψ : ℝ, ∀ m : ℤ, φ (ψ + (m : ℝ)) = φ ψ := fun ψ m => by
    simp only [φ, almostMathieuCLM_add_int]
  have hφ_shift : ∀ k : ℤ, φ (θ + (k : ℝ) * α) =
      ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k (1 : ℂ))‖ :=
    fun k => norm_cfc_almostMathieuCLM_shift_int g hg_cont α coupling θ k
  set c : ℝ := φ (θ + (k₀ : ℝ) * α)
  have hc_pos : 0 < c := by
    rw [show c = ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k₀ (1 : ℂ))‖ from
      hφ_shift k₀]
    exact norm_pos_iff.mpr hk₀
  have hcont_at := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := θ + (k₀ : ℝ) * α))
    (c / 2) (half_pos hc_pos)
  obtain ⟨η, hηpos, hη⟩ := hcont_at
  have hev := (Metric.tendsto_nhds.mp hPtend) (c / 2) (half_pos hc_pos)
  rw [Filter.eventually_cofinite] at hev
  have hfin : {k : ℤ | ¬ dist ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k (1 : ℂ))‖ 0 <
      c / 2}.Finite := hev
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| →
      ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k (1 : ℂ))‖ < c / 2 := by
    by_cases hne : hfin.toFinset.Nonempty
    · let M : ℤ := (hfin.toFinset.image (fun k : ℤ => |k|)).max' (hne.image _)
      refine ⟨M.toNat, fun k hk => ?_⟩
      by_contra hge
      have hmem : k ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hge
      have hle : |k| ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)
      have hM_nn : 0 ≤ M := (abs_nonneg k).trans hle
      have hMN : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM_nn
      omega
    · refine ⟨0, fun k _ => ?_⟩
      by_contra hge
      have hmem : k ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hge
      exact hne ⟨k, hmem⟩
  obtain ⟨k, m, hk_big, hkm_close⟩ :=
    exists_large_int_approx_of_irrational hα ((k₀ : ℝ) * α) hηpos N
  have hdist_ψ : dist (θ + (k : ℝ) * α + (m : ℝ)) (θ + (k₀ : ℝ) * α) < η := by
    rw [Real.dist_eq]
    have heq : θ + (k : ℝ) * α + (m : ℝ) - (θ + (k₀ : ℝ) * α) =
        (k : ℝ) * α + (m : ℝ) - (k₀ : ℝ) * α := by ring
    rwa [heq]
  have hφ_close := hη hdist_ψ
  rw [hφ_per, hφ_shift, Real.dist_eq] at hφ_close
  have hlt := hN k hk_big
  have hge : c / 2 < ‖cfc g (almostMathieuCLM α coupling θ) (lp.single 2 k (1 : ℂ))‖ := by
    linarith [(abs_lt.mp hφ_close).1]
  linarith

/-- **Three of four Ten Martini clauses:** for every irrational `α` and all `coupling, θ : ℝ`, the
spectrum of `almostMathieuCLM α coupling θ` is nonempty, compact, and perfect. -/
public theorem ten_martini_nonempty_compact_perfect {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    (spectrum ℂ (almostMathieuCLM α coupling θ)).Nonempty ∧
      IsCompact (spectrum ℂ (almostMathieuCLM α coupling θ)) ∧
      Perfect (spectrum ℂ (almostMathieuCLM α coupling θ)) :=
  ⟨spectrum_almostMathieuCLM_nonempty α coupling θ,
   isCompact_spectrum_almostMathieuCLM α coupling θ,
   perfect_spectrum_almostMathieuCLM_of_irrational hα coupling θ⟩

end PerfectSpectrum

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
