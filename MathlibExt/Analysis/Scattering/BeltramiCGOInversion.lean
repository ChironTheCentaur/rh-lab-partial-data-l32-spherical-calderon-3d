/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import MathlibExt.Analysis.BeurlingAhlforsSharpBound
public import MathlibExt.Analysis.Complex.HormanderDbar
public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Closed-Form Beltrami, Astala–Päivärinta, and `∂̄`/CGO Inversion via Sharp Beurling–Ahlfors Bounds

Bridge 4, Rung 2 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. Connects Pillar #5 (`BeurlingAhlforsSharpBound`:
`‖B‖_p ≤ 1.547 (p* - 1)`), Pillar #6B (`HormanderDbar`: weighted `L²` `∂̄` existence), and
Bridge 4 Rung 1 (`InverseBornSeries`: Banach-space Lippmann–Schwinger closed-form inversion).

## Main results

1. **Banach-space Neumann series & two-step parity-split inversion (`neumannInverse`,
   `parityNeumannInverse`)**:
   - Exact two-sided inverse `(1 - T)⁻¹ = ∑' n, T ^ n` for `‖T‖ < 1` in any operator algebra
     `E →L[𝕜] E`, with norm bound `(1 - ‖T‖)⁻¹`, geometric truncation error
     `‖T‖ ^ N / (1 - ‖T‖)`, and Lipschitz resolvent stability
     `‖R(T₁) - R(T₂)‖ ≤ ‖T₁ - T₂‖ / ((1 - ‖T₁‖) (1 - ‖T₂‖))`.
   - Two-step parity-split closed-form inversion `parityNeumannInverse T = (1 + T) ∑' m, (T²)ᵐ`,
     which converges whenever `‖T ^ 2‖ < 1` (even when `‖T‖ ≥ 1`!), essential for conjugate-linear
     2D `∂̄`/CGO scattering equations.
2. **Bounded `L^p(ℂ)` lifting of the Beurling–Ahlfors operator (`beurlingCLM`)**:
   - Lifts `beurlingTransform` to a continuous `ℂ`-linear operator
     `beurlingCLM p hp : LpC (ENNReal.ofReal p) →L[ℂ] LpC (ENNReal.ofReal p)` for all
     `1 < p < ∞`, agreeing a.e. with `beurlingTransform f`.
   - Transfers Pillar #5 (`isBound_sharp`) directly to
     `‖beurlingCLM p hp‖ ≤ 1547 / 1000 * (pstar p - 1)` (`norm_beurlingCLM_le_sharp`),
     `‖beurlingCLM 2 one_lt_two‖ ≤ 1` (`norm_beurlingCLM_two_le_one`), and
     `‖beurlingCLM p hp‖ ≤ beurlingNorm p` (`norm_beurlingCLM_le_beurlingNorm`).
3. **Sharp closed-form `L^p` and global `L²` Beltrami inversion (`beltrami_closedForm_sharp`,
   `beltrami_closedForm_L2`, `sharpBeltramiWindow_strictly_beats_BJ`)**:
   - Solves `(I - M_μ B) h = g` in closed form `h = ∑' n, (M_μ B) ^ n g` whenever
     `‖μ‖_∞ * (1547 / 1000 * (pstar p - 1)) < 1`, strictly enlarging the prior Bañuelos–Janakiraman
     (`1.575`) ellipticity window, and globally for all `‖μ‖_∞ < 1` on `L²(ℂ)`, with exact a.e.
     Beltrami fixed-point verification, geometric truncation, and Lipschitz stability in `(μ, g)`.
4. **Astala–Päivärinta real/conjugate-linear Beltrami & `∂̄`-scattering inversion
   (`astalaPaivarintaOp`, `astalaPaivarinta_closedForm_sharp`,
   `astalaPaivarinta_closedForm_L2`, `astalaPaivarinta_closedForm_twoStep`)**:
   - Solves the conjugate-linear 2D Calderón / Astala–Päivärinta scattering equation
     `h - μ · conj (B h) = g` in closed form on `L^p(ℂ)` (`‖μ‖_∞ · 1.547 (p* - 1) < 1`), globally
     on `L²(ℂ)` (`‖μ‖_∞ < 1`), and under the two-step spectral condition `‖S_μ²‖ < 1`.
5. **Beltrami Lippmann–Schwinger Nonlinear Inverse Born Series (`beltramiBilin`,
   `beltrami_inverseBorn_recovers_sharp`) & Hörmander `∂̄` CGO Amplitude Bridge
   (`cgo_entire_amplitude_of_hormander`)**:
   - Instantiates Rung 1's `LippmannSchwingerSystem` directly with `G(μ) = M_μ B` and Pillar #5's
     sharp norm `1.547 (p* - 1)`, and connects Pillar #6B's weighted `L²` `∂̄` existence theorem
     to entire holomorphic CGO scattering amplitudes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BeltramiCGOInversion

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsInterpolation
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.Complex.HormanderBochner
open MathlibExt.Analysis.Complex.HormanderDbar
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem

/-- Complex-valued `L^q(ℂ)` Lebesgue space with respect to planar Lebesgue measure `volume`. -/
abbrev LpC (q : ℝ≥0∞) := Lp ℂ q (volume : Measure ℂ)

instance : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two⟩

/-! ### Section 1: Closed-form Neumann series & two-step parity-split inversion in Banach spaces -/

section NeumannInversion

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Closed-form Neumann inverse** `∑' n, T ^ n` of `1 - T` in `E →L[𝕜] E`. -/
def neumannInverse (T : E →L[𝕜] E) : E →L[𝕜] E :=
  ∑' n : ℕ, T ^ n

theorem summable_pow_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => T ^ n) :=
  summable_geometric_of_norm_lt_one hT

omit [CompleteSpace E] in
theorem summable_norm_pow_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => ‖T ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg T) hT)
  rcases n with _ | n
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T (Nat.succ_pos n)

theorem one_sub_mul_neumannInverse {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    (1 - T) * neumannInverse T = 1 :=
  mul_neg_geom_series T hT

theorem neumannInverse_mul_one_sub {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    neumannInverse T * (1 - T) = 1 :=
  geom_series_mul_neg T hT

omit [CompleteSpace E] in
theorem norm_neumannInverse_le {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    ‖neumannInverse T‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h1 := tsum_geometric_le_of_norm_lt_one T hT
  have hid : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  dsimp only [neumannInverse]
  linarith

theorem neumannInverse_apply_eq {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (g : E) :
    neumannInverse T g = ∑' n : ℕ, (T ^ n) g := by
  have hsum : HasSum (fun n : ℕ => T ^ n) (neumannInverse T) :=
    (summable_pow_norm_lt_one hT).hasSum
  have heval : Continuous (fun A : E →L[𝕜] E => A g) :=
    (ContinuousLinearMap.apply 𝕜 E g).continuous
  exact (HasSum.map hsum (ContinuousLinearMap.apply 𝕜 E g) heval).tsum_eq.symm

theorem neumannInverse_solves {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (g : E) :
    neumannInverse T g - T (neumannInverse T g) = g := by
  have h := congrArg (fun A : E →L[𝕜] E => A g) (one_sub_mul_neumannInverse hT)
  simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h

theorem eq_neumannInverse_of_fixedPoint {T : E →L[𝕜] E} (hT : ‖T‖ < 1) {h g : E}
    (hfp : h - T h = g) : h = neumannInverse T g := by
  have h1 : (1 - T) h = g := by
    simpa [sub_apply, one_apply_eq_self] using hfp
  have h2 := congrArg (neumannInverse T) h1
  have hmul : neumannInverse T ((1 - T) h) = (neumannInverse T * (1 - T)) h := rfl
  rw [hmul, neumannInverse_mul_one_sub hT, one_apply_eq_self] at h2
  exact h2

/-- **Geometric truncation error bound for the closed-form Neumann series:**
`‖(I - T)⁻¹ - ∑_{n < N} T^n‖ ≤ ‖T‖^N / (1 - ‖T‖)`. -/
theorem norm_neumannInverse_sub_partial_le {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (N : ℕ) :
    ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ ≤ ‖T‖ ^ N / (1 - ‖T‖) := by
  have hsum : Summable (fun n : ℕ => T ^ n) := summable_pow_norm_lt_one hT
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail : neumannInverse T - ∑ n ∈ Finset.range N, T ^ n = ∑' k : ℕ, T ^ (k + N) := by
    dsimp only [neumannInverse]
    exact (eq_sub_of_add_eq' hsplit).symm
  have hshift : (∑' k : ℕ, T ^ (k + N)) = T ^ N * neumannInverse T := by
    have heq : (fun k : ℕ => T ^ (k + N)) = fun k : ℕ => T ^ N * T ^ k := by
      ext k; rw [add_comm, pow_add]
    rw [heq, hsum.tsum_mul_left]
    rfl
  rw [htail, hshift]
  have hpow : ‖T ^ N‖ ≤ ‖T‖ ^ N := by
    rcases N with _ | N
    · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' T (Nat.succ_pos N)
  calc ‖T ^ N * neumannInverse T‖
      ≤ ‖T ^ N‖ * ‖neumannInverse T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ ^ N * (1 - ‖T‖)⁻¹ :=
        mul_le_mul hpow (norm_neumannInverse_le hT) (norm_nonneg _) (pow_nonneg (norm_nonneg T) N)
    _ = ‖T‖ ^ N / (1 - ‖T‖) := by ring

/-- **Resolvent identity & Lipschitz stability of the closed-form Neumann inverse:**
`‖(I - T₁)⁻¹ - (I - T₂)⁻¹‖ ≤ ‖T₁ - T₂‖ / ((1 - ‖T₁‖) (1 - ‖T₂‖))`. -/
theorem norm_neumannInverse_sub_le {T₁ T₂ : E →L[𝕜] E} (h₁ : ‖T₁‖ < 1) (h₂ : ‖T₂‖ < 1) :
    ‖neumannInverse T₁ - neumannInverse T₂‖ ≤
      ‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖)) := by
  have hid : neumannInverse T₁ - neumannInverse T₂ =
      neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂ := by
    have hdiff : (1 - T₂) - (1 - T₁) = T₁ - T₂ := by abel
    calc neumannInverse T₁ - neumannInverse T₂
        = neumannInverse T₁ * ((1 - T₂) * neumannInverse T₂) -
            (neumannInverse T₁ * (1 - T₁)) * neumannInverse T₂ := by
          rw [one_sub_mul_neumannInverse h₂, neumannInverse_mul_one_sub h₁, mul_one, one_mul]
      _ = neumannInverse T₁ * ((1 - T₂) - (1 - T₁)) * neumannInverse T₂ := by
          simp only [mul_assoc, mul_sub, sub_mul]
      _ = neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂ := by rw [hdiff]
  rw [hid]
  have h1m₁ : 0 < 1 - ‖T₁‖ := sub_pos.mpr h₁
  have h1m₂ : 0 < 1 - ‖T₂‖ := sub_pos.mpr h₂
  calc ‖neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂‖
      ≤ ‖neumannInverse T₁ * (T₁ - T₂)‖ * ‖neumannInverse T₂‖ := norm_mul_le _ _
    _ ≤ (‖neumannInverse T₁‖ * ‖T₁ - T₂‖) * ‖neumannInverse T₂‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((1 - ‖T₁‖)⁻¹ * ‖T₁ - T₂‖) * (1 - ‖T₂‖)⁻¹ := by
        gcongr
        · exact norm_neumannInverse_le h₁
        · exact norm_neumannInverse_le h₂
    _ = ‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖)) := by
        field_simp [h1m₁.ne', h1m₂.ne']

/-- **Two-step parity-split closed-form inverse** `(1 + T) ∑' m, (T ^ 2) ^ m`.
Converges whenever `‖T ^ 2‖ < 1` (even if `‖T‖ ≥ 1`!), decoupling even and odd iterates for
conjugate-linear 2D `∂̄`/CGO scattering operators. -/
def parityNeumannInverse (T : E →L[𝕜] E) : E →L[𝕜] E :=
  (1 + T) * neumannInverse (T ^ 2)

theorem one_sub_mul_parityNeumannInverse {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    (1 - T) * parityNeumannInverse T = 1 := by
  dsimp only [parityNeumannInverse]
  rw [← mul_assoc]
  have hsq : (1 - T) * (1 + T) = 1 - T ^ 2 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, pow_two]; abel
  rw [hsq, one_sub_mul_neumannInverse hT2]

theorem parityNeumannInverse_mul_one_sub {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    parityNeumannInverse T * (1 - T) = 1 := by
  have hcomm : neumannInverse (T ^ 2) * (1 - T) = (1 - T) * neumannInverse (T ^ 2) := by
    have hsum := summable_pow_norm_lt_one hT2
    dsimp only [neumannInverse]
    rw [← hsum.tsum_mul_right, ← hsum.tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hpow : (T ^ 2) ^ m * T = T * (T ^ 2) ^ m := by
      rw [← pow_mul, ← pow_succ, ← pow_succ']
    rw [mul_sub, sub_mul, mul_one, one_mul, hpow]
  dsimp only [parityNeumannInverse]
  rw [mul_assoc, hcomm, ← mul_assoc]
  have hsq : (1 + T) * (1 - T) = 1 - T ^ 2 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, pow_two]; abel
  rw [hsq, one_sub_mul_neumannInverse hT2]

theorem parityNeumannInverse_eq_neumannInverse {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    parityNeumannInverse T = neumannInverse T := by
  have hT2 : ‖T ^ 2‖ < 1 := by
    calc ‖T ^ 2‖ ≤ ‖T‖ ^ 2 := norm_pow_le' T two_pos
      _ < 1 := by nlinarith [norm_nonneg T]
  calc parityNeumannInverse T
      = 1 * parityNeumannInverse T := (one_mul _).symm
    _ = (neumannInverse T * (1 - T)) * parityNeumannInverse T := by
        rw [neumannInverse_mul_one_sub hT]
    _ = neumannInverse T * ((1 - T) * parityNeumannInverse T) := mul_assoc _ _ _
    _ = neumannInverse T := by rw [one_sub_mul_parityNeumannInverse hT2, mul_one]

omit [CompleteSpace E] in
theorem norm_parityNeumannInverse_le {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    ‖parityNeumannInverse T‖ ≤ (1 + ‖T‖) * (1 - ‖T ^ 2‖)⁻¹ := by
  dsimp only [parityNeumannInverse]
  have hid : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1T : ‖(1 : E →L[𝕜] E) + T‖ ≤ 1 + ‖T‖ := by
    have hadd := norm_add_le (1 : E →L[𝕜] E) T
    linarith
  have hmul : ‖((1 : E →L[𝕜] E) + T) * neumannInverse (T ^ 2)‖ ≤
      ‖(1 : E →L[𝕜] E) + T‖ * ‖neumannInverse (T ^ 2)‖ :=
    norm_mul_le ((1 : E →L[𝕜] E) + T) (neumannInverse (T ^ 2))
  exact hmul.trans (mul_le_mul h1T (norm_neumannInverse_le hT2) (norm_nonneg _)
    (by linarith [norm_nonneg T]))

theorem parityNeumannInverse_solves {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) (g : E) :
    parityNeumannInverse T g - T (parityNeumannInverse T g) = g := by
  have h := congrArg (fun A : E →L[𝕜] E => A g) (one_sub_mul_parityNeumannInverse hT2)
  simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h

theorem eq_parityNeumannInverse_of_fixedPoint {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) {h g : E}
    (hfp : h - T h = g) : h = parityNeumannInverse T g := by
  have h1 : (1 - T) h = g := by
    simpa [sub_apply, one_apply_eq_self] using hfp
  have h2 := congrArg (parityNeumannInverse T) h1
  have hmul : parityNeumannInverse T ((1 - T) h) = (parityNeumannInverse T * (1 - T)) h := rfl
  rw [hmul, parityNeumannInverse_mul_one_sub hT2, one_apply_eq_self] at h2
  exact h2

/-- **Conjugate-linearity predicate** for `ℝ`-linear operators on a complex Banach space. -/
def IsConjugateLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    (T : V →L[ℝ] V) : Prop :=
  ∀ (c : ℂ) (x : V), T (c • x) = starRingEnd ℂ c • T x

/-- The square of any conjugate-linear operator is `ℂ`-linear. -/
theorem IsConjugateLinear.sq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] {T : V →L[ℝ] V} (hT : IsConjugateLinear T) (c : ℂ) (x : V) :
    (T ^ 2) (c • x) = c • (T ^ 2) x := by
  rw [pow_two, mul_apply_eq_comp, mul_apply_eq_comp, hT c x, hT (starRingEnd ℂ c) (T x),
    starRingEnd_self_apply]

end NeumannInversion

/-! ### Section 2: Bounded `L^p(ℂ)` lifting of the Beurling–Ahlfors operator via Pillar #5 -/

section BeurlingCLM

/-- Sharp Pillar #5 Beurling–Ahlfors constant `1.547 (p* - 1)`. -/
def sharpBeurlingConst (p : ℝ) : ℝ :=
  (1547 / 1000 : ℝ) * (pstar p - 1)

theorem sharpBeurlingConst_pos {p : ℝ} (hp : 1 < p) : 0 < sharpBeurlingConst p := by
  have h1 := one_le_pstar_sub_one hp
  unfold sharpBeurlingConst
  linarith

theorem memLp_beurlingTransform_of_isBound {p C : ℝ} (hB : IsBound p C)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (beurlingTransform f) (ENNReal.ofReal p) volume := by
  have hle := hB f hf.aestronglyMeasurable
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

theorem memLp_beurlingTransform {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (beurlingTransform f) (ENNReal.ofReal p) volume :=
  memLp_beurlingTransform_of_isBound (isBound_sharp p hp) hf

theorem beurlingTransform_congr_ae {p : ℝ} (hp : 1 < p) {f g : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hfg : f =ᵐ[volume] g) :
    beurlingTransform f =ᵐ[volume] beurlingTransform g := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hsub0 : f - g =ᵐ[volume] 0 := by
    filter_upwards [hfg] with z hz
    simp [hz]
  have he0 : eLpNorm (f - g) (ENNReal.ofReal p) volume = 0 :=
    (eLpNorm_eq_zero_iff hp0).mpr hsub0
  have hBsub0 : eLpNorm (beurlingTransform (f - g)) (ENNReal.ofReal p) volume = 0 := by
    have hle := isBound_sharp p hp (f - g) (hf.sub hg).aestronglyMeasurable
    rw [he0, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hBsub_ae : beurlingTransform (f - g) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff hp0).mp hBsub0
  have hadd := beurlingTransform_add_ae hp (hf.sub hg) hg
  have hfg_eq : (f - g) + g = f := sub_add_cancel f g
  rw [hfg_eq] at hadd
  filter_upwards [hadd, hBsub_ae] with z hz1 hz2
  rw [hz1, Pi.add_apply, hz2, Pi.zero_apply, zero_add]

theorem toReal_eLpNorm_beurlingTransform_le {p C : ℝ} (hC : 0 ≤ C) (hB : IsBound p C)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume).toReal ≤
      C * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hle := hB f hf.aestronglyMeasurable
  have hfin : ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  calc (eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = (ENNReal.ofReal C).toReal * (eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mul
    _ = C * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_ofReal hC]

/-- **Bounded `L^p(ℂ)` Beurling–Ahlfors operator** (`1 < p < ∞`), lifted from the pointwise
principal-value singular integral `beurlingTransform` using Pillar #5 (`isBound_sharp`). -/
def beurlingCLM (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    LpC (ENNReal.ofReal p) →L[ℂ] LpC (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_beurlingTransform hp (Lp.memLp f)).toLp (beurlingTransform f)
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := (memLp_beurlingTransform hp (Lp.memLp (f + g))).coeFn_toLp
        have h2 := Lp.coeFn_add
          ((memLp_beurlingTransform hp (Lp.memLp f)).toLp (beurlingTransform f))
          ((memLp_beurlingTransform hp (Lp.memLp g)).toLp (beurlingTransform g))
        have h3 := (memLp_beurlingTransform hp (Lp.memLp f)).coeFn_toLp
        have h4 := (memLp_beurlingTransform hp (Lp.memLp g)).coeFn_toLp
        have hcongr := beurlingTransform_congr_ae hp (Lp.memLp (f + g))
          ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)
        have hadd := beurlingTransform_add_ae hp (Lp.memLp f) (Lp.memLp g)
        filter_upwards [h1, h2, h3, h4, hcongr, hadd] with z hz1 hz2 hz3 hz4 hzc hza
        rw [hz1, hz2, Pi.add_apply, hz3, hz4, hzc, hza, Pi.add_apply]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have h1 := (memLp_beurlingTransform hp (Lp.memLp (c • f))).coeFn_toLp
        have h2 := Lp.coeFn_smul c
          ((memLp_beurlingTransform hp (Lp.memLp f)).toLp (beurlingTransform f))
        have h3 := (memLp_beurlingTransform hp (Lp.memLp f)).coeFn_toLp
        have hcongr := beurlingTransform_congr_ae hp (Lp.memLp (c • f))
          ((Lp.memLp f).const_smul c) (Lp.coeFn_smul c f)
        have hsmul := beurlingTransform_smul_ae hp (Lp.memLp f) c
        filter_upwards [h1, h2, h3, hcongr, hsmul] with z hz1 hz2 hz3 hzc hzs
        rw [hz1, hz2, Pi.smul_apply, hz3, hzc, hzs, Pi.smul_apply] }
    (sharpBeurlingConst p)
    fun f => by
      change ‖(memLp_beurlingTransform hp (Lp.memLp f)).toLp (beurlingTransform f)‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      exact toReal_eLpNorm_beurlingTransform_le (sharpBeurlingConst_pos hp).le
        (isBound_sharp p hp) (Lp.memLp f)

theorem beurlingCLM_coeFn {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : LpC (ENNReal.ofReal p)) :
    (beurlingCLM p hp f : ℂ → ℂ) =ᵐ[volume] beurlingTransform f := by
  simp only [beurlingCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_beurlingTransform hp (Lp.memLp f)).coeFn_toLp

theorem norm_beurlingCLM_le_of_isBound {p C : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hC : 0 ≤ C) (hB : IsBound p C) :
    ‖beurlingCLM p hp‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  have heq : ‖beurlingCLM p hp f‖ =
      (eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (beurlingCLM_coeFn hp f)]
  rw [heq, Lp.norm_def]
  exact toReal_eLpNorm_beurlingTransform_le hC hB (Lp.memLp f)

/-- **Sharp Pillar #5 operator norm bound on `L^p(ℂ)`:**
`‖beurlingCLM p hp‖ ≤ 1.547 (p* - 1)` for all `1 < p < ∞`. -/
theorem norm_beurlingCLM_le_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖beurlingCLM p hp‖ ≤ sharpBeurlingConst p :=
  norm_beurlingCLM_le_of_isBound hp (sharpBeurlingConst_pos hp).le (isBound_sharp p hp)

/-- **Exact `L²(ℂ)` contraction bound:** `‖beurlingCLM 2 one_lt_two‖ ≤ 1`. -/
theorem norm_beurlingCLM_two_le_one :
    ‖beurlingCLM 2 one_lt_two‖ ≤ 1 :=
  norm_beurlingCLM_le_of_isBound one_lt_two zero_le_one isBound_two_one

/-- **`beurlingCLM` norm is bounded by `beurlingNorm p` for every `1 < p < ∞`.** -/
theorem norm_beurlingCLM_le_beurlingNorm {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖beurlingCLM p hp‖ ≤ beurlingNorm p := by
  unfold beurlingNorm
  refine le_csInf ⟨sharpBeurlingConst p, (sharpBeurlingConst_pos hp).le, isBound_sharp p hp⟩ ?_
  rintro C ⟨hC, hB⟩
  exact norm_beurlingCLM_le_of_isBound hp hC hB

end BeurlingCLM

/-! ### Section 3: `L^∞` multiplication operator & Beltrami operator `M_μ B` -/

section BeltramiOperator

theorem memLp_mul_of_top {q : ℝ≥0∞} (μ : LpC ∞) (f : LpC q) :
    MemLp (fun z : ℂ => μ z * f z) q volume := by
  have hle := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := (f : ℂ → ℂ)) q
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable μ)
    (Eventually.of_forall fun z => by simp)
  rw [ENNReal.coe_one, one_mul] at hle
  have hfin : eLpNorm μ ∞ volume * eLpNorm f q volume < ⊤ :=
    ENNReal.mul_lt_top (Lp.memLp μ).eLpNorm_lt_top (Lp.memLp f).eLpNorm_lt_top
  exact lt_of_le_of_lt hle hfin

theorem toReal_eLpNorm_mul_le {q : ℝ≥0∞} (μ : LpC ∞) (f : LpC q) :
    (eLpNorm (fun z : ℂ => μ z * f z) q volume).toReal ≤ ‖μ‖ * ‖f‖ := by
  have hle := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := (f : ℂ → ℂ)) q
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable μ)
    (Eventually.of_forall fun z => by simp)
  rw [ENNReal.coe_one, one_mul] at hle
  have hfin : eLpNorm μ ∞ volume * eLpNorm f q volume ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp μ).eLpNorm_ne_top (Lp.memLp f).eLpNorm_ne_top
  calc (eLpNorm (fun z : ℂ => μ z * f z) q volume).toReal
      ≤ (eLpNorm μ ∞ volume * eLpNorm f q volume).toReal := ENNReal.toReal_mono hfin hle
    _ = (eLpNorm μ ∞ volume).toReal * (eLpNorm f q volume).toReal := ENNReal.toReal_mul
    _ = ‖μ‖ * ‖f‖ := by rw [Lp.norm_def, Lp.norm_def]

/-- **Pointwise `L^∞(ℂ)` multiplication operator** `M_μ : L^q(ℂ) →L[ℂ] L^q(ℂ)`. -/
def mulCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (μ : LpC ∞) : LpC q →L[ℂ] LpC q :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_top μ f).toLp (fun z => μ z * f z)
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := (memLp_mul_of_top μ (f + g)).coeFn_toLp
        have h2 := Lp.coeFn_add
          ((memLp_mul_of_top μ f).toLp (fun z => μ z * f z))
          ((memLp_mul_of_top μ g).toLp (fun z => μ z * g z))
        have h3 := (memLp_mul_of_top μ f).coeFn_toLp
        have h4 := (memLp_mul_of_top μ g).coeFn_toLp
        filter_upwards [h1, h2, h3, h4, Lp.coeFn_add f g] with z hz1 hz2 hz3 hz4 hfg
        rw [hz1, hz2, Pi.add_apply, hz3, hz4, hfg, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have h1 := (memLp_mul_of_top μ (c • f)).coeFn_toLp
        have h2 := Lp.coeFn_smul c ((memLp_mul_of_top μ f).toLp (fun z => μ z * f z))
        have h3 := (memLp_mul_of_top μ f).coeFn_toLp
        filter_upwards [h1, h2, h3, Lp.coeFn_smul c f] with z hz1 hz2 hz3 hcf
        rw [hz1, hz2, Pi.smul_apply, hz3, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    ‖μ‖
    fun f => by
      change ‖(memLp_mul_of_top μ f).toLp (fun z => μ z * f z)‖ ≤ _
      rw [Lp.norm_toLp]
      exact toReal_eLpNorm_mul_le μ f

theorem mulCLM_coeFn {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ : LpC ∞) (f : LpC q) :
    (mulCLM q μ f : ℂ → ℂ) =ᵐ[volume] fun z => μ z * f z := by
  simp only [mulCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_mul_of_top μ f).coeFn_toLp

theorem norm_mulCLM_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ : LpC ∞) :
    ‖mulCLM q μ‖ ≤ ‖μ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f => by
    have heq : ‖mulCLM q μ f‖ = (eLpNorm (fun z => μ z * f z) q volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (mulCLM_coeFn μ f)]
    rw [heq]
    exact toReal_eLpNorm_mul_le μ f

theorem mulCLM_add {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ₁ μ₂ : LpC ∞) :
    mulCLM q (μ₁ + μ₂) = mulCLM q μ₁ + mulCLM q μ₂ := by
  ext1 f
  apply Lp.ext
  simp only [add_apply]
  filter_upwards [mulCLM_coeFn (μ₁ + μ₂) f, Lp.coeFn_add (mulCLM q μ₁ f) (mulCLM q μ₂ f),
    mulCLM_coeFn μ₁ f, mulCLM_coeFn μ₂ f, Lp.coeFn_add μ₁ μ₂] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_mul]

theorem mulCLM_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ) (μ : LpC ∞) :
    mulCLM q (c • μ) = c • mulCLM q μ := by
  ext1 f
  apply Lp.ext
  simp only [smul_apply]
  filter_upwards [mulCLM_coeFn (c • μ) f, Lp.coeFn_smul c (mulCLM q μ f),
    mulCLM_coeFn μ f, Lp.coeFn_smul c μ] with z h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem mulCLM_sub {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ₁ μ₂ : LpC ∞) :
    mulCLM q (μ₁ - μ₂) = mulCLM q μ₁ - mulCLM q μ₂ := by
  have h1 : μ₁ - μ₂ = μ₁ + (-1 : ℂ) • μ₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, mulCLM_add, mulCLM_smul, neg_one_smul ℂ (mulCLM q μ₂), sub_eq_add_neg]

/-- **Beltrami operator `M_μ ∘ B`** on `L^p(ℂ)` (`1 < p < ∞`). -/
def beltramiOp (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (μ : LpC ∞) :
    LpC (ENNReal.ofReal p) →L[ℂ] LpC (ENNReal.ofReal p) :=
  (mulCLM (ENNReal.ofReal p) μ).comp (beurlingCLM p hp)

theorem beltramiOp_coeFn {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : LpC ∞) (f : LpC (ENNReal.ofReal p)) :
    (beltramiOp p hp μ f : ℂ → ℂ) =ᵐ[volume] fun z => μ z * beurlingTransform f z := by
  simp only [beltramiOp, ContinuousLinearMap.comp_apply]
  filter_upwards [mulCLM_coeFn μ (beurlingCLM p hp f), beurlingCLM_coeFn hp f] with z h1 h2
  rw [h1, h2]

theorem norm_beltramiOp_le_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : LpC ∞) :
    ‖beltramiOp p hp μ‖ ≤ ‖μ‖ * sharpBeurlingConst p := by
  calc ‖beltramiOp p hp μ‖
      ≤ ‖mulCLM (ENNReal.ofReal p) μ‖ * ‖beurlingCLM p hp‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖μ‖ * sharpBeurlingConst p :=
        mul_le_mul (norm_mulCLM_le μ) (norm_beurlingCLM_le_sharp hp) (norm_nonneg _) (norm_nonneg _)

theorem norm_beltramiOp_two_le (μ : LpC ∞) :
    ‖beltramiOp 2 one_lt_two μ‖ ≤ ‖μ‖ := by
  calc ‖beltramiOp 2 one_lt_two μ‖
      ≤ ‖mulCLM (ENNReal.ofReal 2) μ‖ * ‖beurlingCLM 2 one_lt_two‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖μ‖ * 1 :=
        mul_le_mul (norm_mulCLM_le μ) norm_beurlingCLM_two_le_one (norm_nonneg _) (norm_nonneg _)
    _ = ‖μ‖ := mul_one _

theorem norm_beltramiOp_sub_le_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ₁ μ₂ : LpC ∞) :
    ‖beltramiOp p hp μ₁ - beltramiOp p hp μ₂‖ ≤ ‖μ₁ - μ₂‖ * sharpBeurlingConst p := by
  have hsub : beltramiOp p hp μ₁ - beltramiOp p hp μ₂ = beltramiOp p hp (μ₁ - μ₂) := by
    ext1 f
    simp only [beltramiOp, sub_apply, ContinuousLinearMap.comp_apply, mulCLM_sub]
  rw [hsub]
  exact norm_beltramiOp_le_sharp hp (μ₁ - μ₂)

/-- **Bilinear Beltrami operator `μ ↦ M_μ ∘ B`** as a bounded bilinear map
`L^∞(ℂ) →L[ℂ] L^p(ℂ) →L[ℂ] L^p(ℂ)`, directly instantiating Rung 1's `LippmannSchwingerSystem.G`. -/
def beltramiBilin (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    LpC ∞ →L[ℂ] LpC (ENNReal.ofReal p) →L[ℂ] LpC (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := beltramiOp p hp
      map_add' := fun μ₁ μ₂ => by
        ext1 f
        simp only [beltramiOp, add_apply, ContinuousLinearMap.comp_apply, mulCLM_add]
      map_smul' := fun c μ => by
        ext1 f
        simp only [beltramiOp, RingHom.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
          mulCLM_smul] }
    (sharpBeurlingConst p)
    fun μ => by
      change ‖beltramiOp p hp μ‖ ≤ sharpBeurlingConst p * ‖μ‖
      rw [mul_comm]
      exact norm_beltramiOp_le_sharp hp μ

theorem norm_beltramiBilin_le_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖beltramiBilin p hp‖ ≤ sharpBeurlingConst p :=
  ContinuousLinearMap.opNorm_le_bound _ (sharpBeurlingConst_pos hp).le fun μ => by
    change ‖beltramiOp p hp μ‖ ≤ sharpBeurlingConst p * ‖μ‖
    rw [mul_comm]
    exact norm_beltramiOp_le_sharp hp μ

theorem norm_beltramiBilin_two_le_one :
    ‖beltramiBilin 2 one_lt_two‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ => by
    change ‖beltramiOp 2 one_lt_two μ‖ ≤ 1 * ‖μ‖
    rw [one_mul]
    exact norm_beltramiOp_two_le μ

end BeltramiOperator

/-! ### Section 4: Sharp closed-form `L^p` & global `L²` Beltrami inversion (Pillar #5 bridge) -/

section BeltramiInversion

/-- **Sharp Closed-Form `L^p(ℂ)` Beltrami Inversion (Pillar #5 Enlarged Ellipticity Window):**
Whenever `‖μ‖_∞ * (1.547 * (p* - 1)) < 1` (`1 < p < ∞`), the Beltrami equation
`(I - M_μ B) h = g` has a **unique closed-form Neumann solution** `h = ∑' n, (M_μ B) ^ n g` in
`L^p(ℂ)` satisfying:
1. the exact a.e. Beltrami fixed-point equation `h(z) = μ(z) (B h)(z) + g(z)`,
2. sharp `L^p` stability `‖h‖_p ≤ (1 - 1.547 (p* - 1) ‖μ‖_∞)⁻¹ ‖g‖_p`,
3. geometric truncation rate `(1.547 (p* - 1) ‖μ‖_∞) ^ N / (1 - 1.547 (p* - 1) ‖μ‖_∞)`. -/
theorem beltrami_closedForm_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : LpC ∞} (hμ : ‖μ‖ * sharpBeurlingConst p < 1)
    (g : LpC (ENNReal.ofReal p)) :
    let T := beltramiOp p hp μ
    let h := neumannInverse T g
    (h = ∑' n : ℕ, (T ^ n) g) ∧
    ((h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * beurlingTransform h z + g z) ∧
    (∀ h' : LpC (ENNReal.ofReal p), h' - T h' = g → h' = h) ∧
    (‖h‖ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ * ‖g‖) ∧
    (∀ N : ℕ, ‖h - ∑ n ∈ Finset.range N, (T ^ n) g‖ ≤
      (‖μ‖ * sharpBeurlingConst p) ^ N / (1 - ‖μ‖ * sharpBeurlingConst p) * ‖g‖) := by
  set T := beltramiOp p hp μ
  set h := neumannInverse T g
  have hT_le : ‖T‖ ≤ ‖μ‖ * sharpBeurlingConst p := norm_beltramiOp_le_sharp hp μ
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hμ
  have h1m_pos : 0 < 1 - ‖μ‖ * sharpBeurlingConst p := sub_pos.mpr hμ
  have h1T_pos : 0 < 1 - ‖T‖ := sub_pos.mpr hT_lt
  refine ⟨neumannInverse_apply_eq hT_lt g, ?_,
    fun h' hfp => eq_neumannInverse_of_fixedPoint hT_lt hfp, ?_, fun N => ?_⟩
  · have hsol : h = T h + g := eq_add_of_sub_eq' (neumannInverse_solves hT_lt g)
    have h1 : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * beurlingTransform h z + g z := by
      conv_lhs => rw [hsol]
      filter_upwards [Lp.coeFn_add (T h) g, beltramiOp_coeFn hp μ h] with z hz1 hz2
      rw [hz1, Pi.add_apply, hz2]
    exact h1
  · have hinv : (1 - ‖T‖)⁻¹ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ :=
      inv_anti₀ h1m_pos (by linarith)
    calc ‖h‖ ≤ ‖neumannInverse T‖ * ‖g‖ := (neumannInverse T).le_opNorm g
      _ ≤ (1 - ‖T‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT_lt) (norm_nonneg g)
      _ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg g)
  · have hsum_apply : (∑ n ∈ Finset.range N, T ^ n) g = ∑ n ∈ Finset.range N, (T ^ n) g := by
      rw [FunLike.coe_sum, Finset.sum_apply]
    have hsub_eq : h - ∑ n ∈ Finset.range N, (T ^ n) g =
        (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := by
      rw [sub_apply, hsum_apply]
    rw [hsub_eq]
    have hpow_le : ‖T‖ ^ N ≤ (‖μ‖ * sharpBeurlingConst p) ^ N :=
      pow_le_pow_left₀ (norm_nonneg T) hT_le N
    have hdiv_le : ‖T‖ ^ N / (1 - ‖T‖) ≤
        (‖μ‖ * sharpBeurlingConst p) ^ N / (1 - ‖μ‖ * sharpBeurlingConst p) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hpow_le (inv_anti₀ h1m_pos (by linarith)) (inv_nonneg.mpr h1T_pos.le)
        (pow_nonneg (mul_nonneg (norm_nonneg μ) (sharpBeurlingConst_pos hp).le) N)
    calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
        ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_sub_partial_le hT_lt N) (norm_nonneg g)
      _ ≤ (‖μ‖ * sharpBeurlingConst p) ^ N / (1 - ‖μ‖ * sharpBeurlingConst p) * ‖g‖ :=
          mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg g)

/-- **Strict improvement over Bañuelos–Janakiraman (`1.575`) ellipticity window:**
For every `p > 1`, there exists a nonempty open band of Beltrami ellipticities
`1 / (1.575 (p* - 1)) ≤ κ < 1 / (1.547 (p* - 1))` where Pillar #5 certifies unconditional
closed-form `L^p` Beltrami convergence while the 2008 constant `1.575` fails. -/
theorem sharpBeltramiWindow_strictly_beats_BJ {p : ℝ} (hp : 1 < p) :
    ((1575 / 1000 : ℝ) * (pstar p - 1))⁻¹ < (sharpBeurlingConst p)⁻¹ := by
  have hp1 : 0 < pstar p - 1 := by linarith [one_le_pstar_sub_one hp]
  refine inv_strictAnti₀ (sharpBeurlingConst_pos hp) ?_
  unfold sharpBeurlingConst
  nlinarith

/-- **Lipschitz stability of closed-form `L^p` Beltrami solutions in `(μ, g)`:**
For any two Beltrami coefficients `μ₁, μ₂` in the sharp Pillar #5 window, the solutions
`hᵢ = (I - M_{μᵢ} B)⁻¹ gᵢ` satisfy an explicit joint Lipschitz bound in `‖μ₁ - μ₂‖_∞` and
`‖g₁ - g₂‖_p`. -/
theorem beltrami_closedForm_lipschitz_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ₁ μ₂ : LpC ∞}
    (hμ₁ : ‖μ₁‖ * sharpBeurlingConst p < 1) (hμ₂ : ‖μ₂‖ * sharpBeurlingConst p < 1)
    (g₁ g₂ : LpC (ENNReal.ofReal p)) :
    ‖neumannInverse (beltramiOp p hp μ₁) g₁ - neumannInverse (beltramiOp p hp μ₂) g₂‖ ≤
      sharpBeurlingConst p /
          ((1 - ‖μ₁‖ * sharpBeurlingConst p) * (1 - ‖μ₂‖ * sharpBeurlingConst p)) *
          ‖μ₁ - μ₂‖ * ‖g₁‖ +
        (1 - ‖μ₂‖ * sharpBeurlingConst p)⁻¹ * ‖g₁ - g₂‖ := by
  set T₁ := beltramiOp p hp μ₁
  set T₂ := beltramiOp p hp μ₂
  have hT₁_le : ‖T₁‖ ≤ ‖μ₁‖ * sharpBeurlingConst p := norm_beltramiOp_le_sharp hp μ₁
  have hT₂_le : ‖T₂‖ ≤ ‖μ₂‖ * sharpBeurlingConst p := norm_beltramiOp_le_sharp hp μ₂
  have hT₁_lt : ‖T₁‖ < 1 := hT₁_le.trans_lt hμ₁
  have hT₂_lt : ‖T₂‖ < 1 := hT₂_le.trans_lt hμ₂
  have h1m₁ : 0 < 1 - ‖μ₁‖ * sharpBeurlingConst p := sub_pos.mpr hμ₁
  have h1m₂ : 0 < 1 - ‖μ₂‖ * sharpBeurlingConst p := sub_pos.mpr hμ₂
  have h1T₁ : 0 < 1 - ‖T₁‖ := sub_pos.mpr hT₁_lt
  have h1T₂ : 0 < 1 - ‖T₂‖ := sub_pos.mpr hT₂_lt
  have hsplit : neumannInverse T₁ g₁ - neumannInverse T₂ g₂ =
      (neumannInverse T₁ - neumannInverse T₂) g₁ + neumannInverse T₂ (g₁ - g₂) := by
    simp only [sub_apply, map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hres := norm_neumannInverse_sub_le hT₁_lt hT₂_lt
    have hdiff := norm_beltramiOp_sub_le_sharp hp μ₁ μ₂
    have hden_le : (1 - ‖μ₁‖ * sharpBeurlingConst p) * (1 - ‖μ₂‖ * sharpBeurlingConst p) ≤
        (1 - ‖T₁‖) * (1 - ‖T₂‖) :=
      mul_le_mul (by linarith) (by linarith) h1m₂.le h1T₁.le
    have hinv_le : ((1 - ‖T₁‖) * (1 - ‖T₂‖))⁻¹ ≤
        ((1 - ‖μ₁‖ * sharpBeurlingConst p) * (1 - ‖μ₂‖ * sharpBeurlingConst p))⁻¹ :=
      inv_anti₀ (mul_pos h1m₁ h1m₂) hden_le
    calc ‖(neumannInverse T₁ - neumannInverse T₂) g₁‖
        ≤ ‖neumannInverse T₁ - neumannInverse T₂‖ * ‖g₁‖ := ContinuousLinearMap.le_opNorm _ g₁
      _ ≤ (‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖))) * ‖g₁‖ :=
          mul_le_mul_of_nonneg_right hres (norm_nonneg g₁)
      _ ≤ (‖μ₁ - μ₂‖ * sharpBeurlingConst p /
            ((1 - ‖μ₁‖ * sharpBeurlingConst p) * (1 - ‖μ₂‖ * sharpBeurlingConst p))) * ‖g₁‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g₁)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul hdiff hinv_le (inv_nonneg.mpr (mul_pos h1T₁ h1T₂).le)
            (mul_nonneg (norm_nonneg _) (sharpBeurlingConst_pos hp).le)
      _ = sharpBeurlingConst p /
            ((1 - ‖μ₁‖ * sharpBeurlingConst p) * (1 - ‖μ₂‖ * sharpBeurlingConst p)) *
            ‖μ₁ - μ₂‖ * ‖g₁‖ := by ring
  · have hinv : (1 - ‖T₂‖)⁻¹ ≤ (1 - ‖μ₂‖ * sharpBeurlingConst p)⁻¹ :=
      inv_anti₀ h1m₂ (by linarith)
    calc ‖neumannInverse T₂ (g₁ - g₂)‖
        ≤ ‖neumannInverse T₂‖ * ‖g₁ - g₂‖ := (neumannInverse T₂).le_opNorm _
      _ ≤ (1 - ‖T₂‖)⁻¹ * ‖g₁ - g₂‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT₂_lt) (norm_nonneg _)
      _ ≤ (1 - ‖μ₂‖ * sharpBeurlingConst p)⁻¹ * ‖g₁ - g₂‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- **Global `L²(ℂ)` Closed-Form Beltrami Inversion (full subcritical ellipticity `‖μ‖_∞ < 1`):**
For EVERY `μ ∈ L^∞(ℂ)` with `‖μ‖_∞ < 1`, `(I - M_μ B) h = g` has a unique closed-form Neumann
solution `h = ∑' n, (M_μ B) ^ n g ∈ L²(ℂ)` with `‖h‖₂ ≤ (1 - ‖μ‖_∞)⁻¹ ‖g‖₂`. -/
theorem beltrami_closedForm_L2
    {μ : LpC ∞} (hμ : ‖μ‖ < 1) (g : LpC (ENNReal.ofReal 2)) :
    let T := beltramiOp 2 one_lt_two μ
    let h := neumannInverse T g
    (h = ∑' n : ℕ, (T ^ n) g) ∧
    ((h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * beurlingTransform h z + g z) ∧
    (∀ h' : LpC (ENNReal.ofReal 2), h' - T h' = g → h' = h) ∧
    (‖h‖ ≤ (1 - ‖μ‖)⁻¹ * ‖g‖) := by
  set T := beltramiOp 2 one_lt_two μ
  set h := neumannInverse T g
  have hT_le : ‖T‖ ≤ ‖μ‖ := norm_beltramiOp_two_le μ
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hμ
  have h1m_pos : 0 < 1 - ‖μ‖ := sub_pos.mpr hμ
  refine ⟨neumannInverse_apply_eq hT_lt g, ?_,
    fun h' hfp => eq_neumannInverse_of_fixedPoint hT_lt hfp, ?_⟩
  · have hsol : h = T h + g := eq_add_of_sub_eq' (neumannInverse_solves hT_lt g)
    have h1 : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * beurlingTransform h z + g z := by
      conv_lhs => rw [hsol]
      filter_upwards [Lp.coeFn_add (T h) g, beltramiOp_coeFn one_lt_two μ h] with z hz1 hz2
      rw [hz1, Pi.add_apply, hz2]
    exact h1
  · have hinv : (1 - ‖T‖)⁻¹ ≤ (1 - ‖μ‖)⁻¹ := inv_anti₀ h1m_pos (by linarith)
    calc ‖h‖ ≤ ‖neumannInverse T‖ * ‖g‖ := (neumannInverse T).le_opNorm g
      _ ≤ (1 - ‖T‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT_lt) (norm_nonneg g)
      _ ≤ (1 - ‖μ‖)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg g)

end BeltramiInversion

/-! ### Section 5: Conjugate-linear Astala–Päivärinta / 2D `∂̄`-scattering closed-form inversion -/

section AstalaPaivarintaCGO

theorem eLpNorm_conj_eq {q : ℝ≥0∞} (f : LpC q) :
    eLpNorm (fun z : ℂ => conj (f z)) q volume = eLpNorm (f : ℂ → ℂ) q volume := by
  refine eLpNorm_congr_eNorm_ae
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f) (Eventually.of_forall fun z => ?_)
  simp

theorem memLp_conj {q : ℝ≥0∞} (f : LpC q) :
    MemLp (fun z : ℂ => conj (f z)) q volume := by
  change eLpNorm (fun z : ℂ => conj (f z)) q volume < ⊤
  rw [eLpNorm_conj_eq f]
  exact (Lp.memLp f).eLpNorm_lt_top

/-- **Pointwise complex conjugation isometry** `conjCLM : L^q(ℂ) →L[ℝ] L^q(ℂ)`. -/
def conjCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] : LpC q →L[ℝ] LpC q :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_conj f).toLp (fun z => conj (f z))
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_conj (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_conj f).toLp (fun z => conj (f z)))
            ((memLp_conj g).toLp (fun z => conj (g z))),
          (memLp_conj f).coeFn_toLp, (memLp_conj g).coeFn_toLp, Lp.coeFn_add f g]
          with z h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4, hfg, Pi.add_apply, map_add]
      map_smul' := fun r f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_conj (r • f)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_conj f).toLp (fun z => conj (f z))),
          (memLp_conj f).coeFn_toLp, Lp.coeFn_smul r f] with z h1 h2 h3 hrf
        rw [h1, h2, Pi.smul_apply, h3, hrf, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
          map_mul, Complex.conj_ofReal] }
    1
    fun f => by
      change ‖(memLp_conj f).toLp (fun z => conj (f z))‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def, eLpNorm_conj_eq f]

theorem conjCLM_coeFn {q : ℝ≥0∞} [Fact (1 ≤ q)] (f : LpC q) :
    (conjCLM q f : ℂ → ℂ) =ᵐ[volume] fun z => conj (f z) := by
  simp only [conjCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_conj f).coeFn_toLp

theorem norm_conjCLM_le_one {q : ℝ≥0∞} [Fact (1 ≤ q)] : ‖conjCLM q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (conjCLM_coeFn f), eLpNorm_conj_eq f]

theorem isConjugateLinear_conjCLM {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    IsConjugateLinear (conjCLM q) := by
  intro c f
  apply Lp.ext
  filter_upwards [conjCLM_coeFn (c • f), Lp.coeFn_smul (starRingEnd ℂ c) (conjCLM q f),
    conjCLM_coeFn f, Lp.coeFn_smul c f] with z h1 h2 h3 hcf
  rw [h1, h2, Pi.smul_apply, h3, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

/-- **Conjugate-linear Astala–Päivärinta 2D Beltrami scattering operator**
`S_μ(f) = μ · conj (B f)` on `L^p(ℂ)` (`1 < p < ∞`), governing the real-linear Beltrami
equation `∂̄ f = μ · conj (∂ f)` of 2D Calderón / CGO inverse scattering. -/
def astalaPaivarintaOp (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (μ : LpC ∞) :
    LpC (ENNReal.ofReal p) →L[ℝ] LpC (ENNReal.ofReal p) :=
  ((mulCLM (ENNReal.ofReal p) μ).restrictScalars ℝ).comp
    ((conjCLM (ENNReal.ofReal p)).comp ((beurlingCLM p hp).restrictScalars ℝ))

theorem astalaPaivarintaOp_coeFn {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : LpC ∞) (f : LpC (ENNReal.ofReal p)) :
    (astalaPaivarintaOp p hp μ f : ℂ → ℂ) =ᵐ[volume]
      fun z => μ z * conj (beurlingTransform f z) := by
  have h1 := mulCLM_coeFn μ (conjCLM (ENNReal.ofReal p) (beurlingCLM p hp f))
  have h2 := conjCLM_coeFn (beurlingCLM p hp f)
  have h3 := beurlingCLM_coeFn hp f
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  change (mulCLM (ENNReal.ofReal p) μ (conjCLM (ENNReal.ofReal p) (beurlingCLM p hp f)) :
      ℂ → ℂ) z = _
  rw [hz1, hz2, hz3]

theorem isConjugateLinear_astalaPaivarintaOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : LpC ∞) :
    IsConjugateLinear (astalaPaivarintaOp p hp μ) := by
  intro c f
  change mulCLM (ENNReal.ofReal p) μ (conjCLM (ENNReal.ofReal p) (beurlingCLM p hp (c • f))) =
    starRingEnd ℂ c •
      mulCLM (ENNReal.ofReal p) μ (conjCLM (ENNReal.ofReal p) (beurlingCLM p hp f))
  rw [map_smul, isConjugateLinear_conjCLM, map_smul]

theorem norm_astalaPaivarintaOp_le_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : LpC ∞) :
    ‖astalaPaivarintaOp p hp μ‖ ≤ ‖μ‖ * sharpBeurlingConst p := by
  dsimp only [astalaPaivarintaOp]
  calc ‖((mulCLM (ENNReal.ofReal p) μ).restrictScalars ℝ).comp
          ((conjCLM (ENNReal.ofReal p)).comp ((beurlingCLM p hp).restrictScalars ℝ))‖
      ≤ ‖(mulCLM (ENNReal.ofReal p) μ).restrictScalars ℝ‖ *
          ‖(conjCLM (ENNReal.ofReal p)).comp ((beurlingCLM p hp).restrictScalars ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖mulCLM (ENNReal.ofReal p) μ‖ *
          (‖conjCLM (ENNReal.ofReal p)‖ * ‖(beurlingCLM p hp).restrictScalars ℝ‖) := by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖μ‖ * (1 * sharpBeurlingConst p) := by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact mul_le_mul (norm_mulCLM_le μ)
          (mul_le_mul norm_conjCLM_le_one (norm_beurlingCLM_le_sharp hp) (norm_nonneg _)
            zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg μ)
    _ = ‖μ‖ * sharpBeurlingConst p := by ring

theorem norm_astalaPaivarintaOp_two_le (μ : LpC ∞) :
    ‖astalaPaivarintaOp 2 one_lt_two μ‖ ≤ ‖μ‖ := by
  dsimp only [astalaPaivarintaOp]
  calc ‖((mulCLM (ENNReal.ofReal 2) μ).restrictScalars ℝ).comp
          ((conjCLM (ENNReal.ofReal 2)).comp ((beurlingCLM 2 one_lt_two).restrictScalars ℝ))‖
      ≤ ‖(mulCLM (ENNReal.ofReal 2) μ).restrictScalars ℝ‖ *
          ‖(conjCLM (ENNReal.ofReal 2)).comp ((beurlingCLM 2 one_lt_two).restrictScalars ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖mulCLM (ENNReal.ofReal 2) μ‖ *
          (‖conjCLM (ENNReal.ofReal 2)‖ * ‖(beurlingCLM 2 one_lt_two).restrictScalars ℝ‖) := by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖μ‖ * (1 * 1) := by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact mul_le_mul (norm_mulCLM_le μ)
          (mul_le_mul norm_conjCLM_le_one norm_beurlingCLM_two_le_one (norm_nonneg _) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg μ)
    _ = ‖μ‖ := by ring

/-- **Sharp Closed-Form `L^p(ℂ)` Astala–Päivärinta Inversion (Pillar #5 Enlarged Window):**
For `1 < p < ∞` and `‖μ‖_∞ * 1.547 (p* - 1) < 1`, the conjugate-linear Beltrami scattering
equation `h(z) - μ(z) conj (B h(z)) = g(z)` has a unique closed-form solution in `L^p(ℂ)` given by
BOTH the Neumann series `∑' n, S_μ ^ n g` AND the parity-split `ℂ`-linearized series
`(I + S_μ) ∑' m, (S_μ ^ 2) ^ m g`. -/
theorem astalaPaivarinta_closedForm_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : LpC ∞} (hμ : ‖μ‖ * sharpBeurlingConst p < 1)
    (g : LpC (ENNReal.ofReal p)) :
    let S := astalaPaivarintaOp p hp μ
    let h := neumannInverse S g
    (h = ∑' n : ℕ, (S ^ n) g) ∧
    (h = parityNeumannInverse S g) ∧
    ((h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z) ∧
    (∀ h' : LpC (ENNReal.ofReal p), h' - S h' = g → h' = h) ∧
    (‖h‖ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ * ‖g‖) := by
  set S := astalaPaivarintaOp p hp μ
  set h := neumannInverse S g
  have hS_le : ‖S‖ ≤ ‖μ‖ * sharpBeurlingConst p := norm_astalaPaivarintaOp_le_sharp hp μ
  have hS_lt : ‖S‖ < 1 := hS_le.trans_lt hμ
  have h1m_pos : 0 < 1 - ‖μ‖ * sharpBeurlingConst p := sub_pos.mpr hμ
  refine ⟨neumannInverse_apply_eq hS_lt g,
    (congrArg (fun A => A g) (parityNeumannInverse_eq_neumannInverse hS_lt)).symm, ?_,
    fun h' hfp => eq_neumannInverse_of_fixedPoint hS_lt hfp, ?_⟩
  · have hsol : h = S h + g := eq_add_of_sub_eq' (neumannInverse_solves hS_lt g)
    have h1 : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z := by
      conv_lhs => rw [hsol]
      filter_upwards [Lp.coeFn_add (S h) g, astalaPaivarintaOp_coeFn hp μ h] with z hz1 hz2
      rw [hz1, Pi.add_apply, hz2]
    exact h1
  · have hinv : (1 - ‖S‖)⁻¹ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ :=
      inv_anti₀ h1m_pos (by linarith)
    calc ‖h‖ ≤ ‖neumannInverse S‖ * ‖g‖ := (neumannInverse S).le_opNorm g
      _ ≤ (1 - ‖S‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hS_lt) (norm_nonneg g)
      _ ≤ (1 - ‖μ‖ * sharpBeurlingConst p)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg g)

/-- **Global `L²(ℂ)` Astala–Päivärinta Closed-Form Inversion (`‖μ‖_∞ < 1`):**
Solves `h - μ · conj (B h) = g` uniquely in closed form across the entire subcritical
ellipticity regime `0 ≤ ‖μ‖_∞ < 1` on `L²(ℂ)`. -/
theorem astalaPaivarinta_closedForm_L2
    {μ : LpC ∞} (hμ : ‖μ‖ < 1) (g : LpC (ENNReal.ofReal 2)) :
    let S := astalaPaivarintaOp 2 one_lt_two μ
    let h := neumannInverse S g
    (h = ∑' n : ℕ, (S ^ n) g) ∧
    ((h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z) ∧
    (∀ h' : LpC (ENNReal.ofReal 2), h' - S h' = g → h' = h) ∧
    (‖h‖ ≤ (1 - ‖μ‖)⁻¹ * ‖g‖) := by
  set S := astalaPaivarintaOp 2 one_lt_two μ
  set h := neumannInverse S g
  have hS_le : ‖S‖ ≤ ‖μ‖ := norm_astalaPaivarintaOp_two_le μ
  have hS_lt : ‖S‖ < 1 := hS_le.trans_lt hμ
  have h1m_pos : 0 < 1 - ‖μ‖ := sub_pos.mpr hμ
  refine ⟨neumannInverse_apply_eq hS_lt g, ?_,
    fun h' hfp => eq_neumannInverse_of_fixedPoint hS_lt hfp, ?_⟩
  · have hsol : h = S h + g := eq_add_of_sub_eq' (neumannInverse_solves hS_lt g)
    have h1 : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z := by
      conv_lhs => rw [hsol]
      filter_upwards [Lp.coeFn_add (S h) g, astalaPaivarintaOp_coeFn one_lt_two μ h]
        with z hz1 hz2
      rw [hz1, Pi.add_apply, hz2]
    exact h1
  · have hinv : (1 - ‖S‖)⁻¹ ≤ (1 - ‖μ‖)⁻¹ := inv_anti₀ h1m_pos (by linarith)
    calc ‖h‖ ≤ ‖neumannInverse S‖ * ‖g‖ := (neumannInverse S).le_opNorm g
      _ ≤ (1 - ‖S‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hS_lt) (norm_nonneg g)
      _ ≤ (1 - ‖μ‖)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg g)

/-- **Two-step `∂̄`/CGO parity-split inversion beyond the single-step norm barrier:**
Whenever the `ℂ`-linear square `S_μ ^ 2` satisfies `‖S_μ ^ 2‖ < 1` (even when `‖S_μ‖ ≥ 1`!),
`h = (I + S_μ) ∑' m, (S_μ ^ 2) ^ m g` uniquely solves the conjugate-linear Beltrami equation
`h - μ · conj (B h) = g` in `L^p(ℂ)`. -/
theorem astalaPaivarinta_closedForm_twoStep {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : LpC ∞} (hS2 : ‖astalaPaivarintaOp p hp μ ^ 2‖ < 1)
    (g : LpC (ENNReal.ofReal p)) :
    let S := astalaPaivarintaOp p hp μ
    let h := parityNeumannInverse S g
    ((h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z) ∧
    (∀ h' : LpC (ENNReal.ofReal p), h' - S h' = g → h' = h) ∧
    (‖h‖ ≤ (1 + ‖S‖) * (1 - ‖S ^ 2‖)⁻¹ * ‖g‖) := by
  set S := astalaPaivarintaOp p hp μ
  set h := parityNeumannInverse S g
  refine ⟨?_, fun h' hfp => eq_parityNeumannInverse_of_fixedPoint hS2 hfp, ?_⟩
  · have hsol : h = S h + g := eq_add_of_sub_eq' (parityNeumannInverse_solves hS2 g)
    have h1 : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * conj (beurlingTransform h z) + g z := by
      conv_lhs => rw [hsol]
      filter_upwards [Lp.coeFn_add (S h) g, astalaPaivarintaOp_coeFn hp μ h] with z hz1 hz2
      rw [hz1, Pi.add_apply, hz2]
    exact h1
  · calc ‖h‖ ≤ ‖parityNeumannInverse S‖ * ‖g‖ := (parityNeumannInverse S).le_opNorm g
      _ ≤ (1 + ‖S‖) * (1 - ‖S ^ 2‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_parityNeumannInverse_le hS2) (norm_nonneg g)

end AstalaPaivarintaCGO

/-! ### Section 6: Pillar #5 × Rung 1 Nonlinear Beltrami Inverse Born & Pillar #6B `∂̄` Bridge -/

section PillarConvergence

/-- **Beltrami Lippmann–Schwinger System:**
Instantiates Bridge 4 Rung 1's `LippmannSchwingerSystem` with Beltrami contrast space
`E = L^∞(ℂ)`, internal field space `U = L^p(ℂ)`, and multiple-scattering propagator
`G(μ) = M_μ ∘ B` (`beltramiBilin p hp`), whose operator norm is governed directly by Pillar #5's
sharp bound `‖G‖ ≤ 1.547 (p* - 1)`. -/
def beltramiLippmannSchwinger (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : LpC ∞ →L[ℂ] LpC (ENNReal.ofReal p) →L[ℂ] F)
    (u₀ : LpC (ENNReal.ofReal p)) :
    LippmannSchwingerSystem ℂ (LpC ∞) (LpC (ENNReal.ofReal p)) F where
  G := beltramiBilin p hp
  M := M
  u₀ := u₀

/-- **Closed-Form Nonlinear Beltrami Inverse Born Recovery (Pillar #5 × Rung 1):**
Given any bounded left inverse `K₁⁺` of the linearized Beltrami measurement operator
`μ ↦ M(μ)(u₀)`, every Beltrami contrast `μ ∈ L^∞(ℂ)` satisfying Pillar #5's sharp contrast radius
`1.547 (p* - 1) * ‖μ‖_∞ < sharpDataRadius (‖K₁⁺‖ · ‖M‖ · ‖u₀‖) / 2`
is recovered **exactly in closed form** by the `O(n²)` Inverse Born Series from its full nonlinear
multiple-scattering Beltrami data `Φ(μ) = M(μ)((I - M_μ B)⁻¹ u₀)`. -/
theorem beltrami_inverseBorn_recovers_sharp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : LpC ∞ →L[ℂ] LpC (ENNReal.ofReal p) →L[ℂ] F)
    (u₀ : LpC (ENNReal.ofReal p))
    (K₁_inv : F →L[ℂ] LpC ∞)
    (hleft : ∀ μ : LpC ∞, K₁_inv (M μ u₀) = μ)
    {μ : LpC ∞}
    (hμ : sharpBeurlingConst p * ‖μ‖ <
      sharpDataRadius (‖K₁_inv‖ * ‖M‖ * ‖u₀‖) / 2) :
    let S := beltramiLippmannSchwinger p hp M u₀
    HasSum (S.invBornTerm K₁_inv (S.forwardMap μ)) μ := by
  set S := beltramiLippmannSchwinger p hp M u₀
  have hG_le : ‖S.G‖ ≤ sharpBeurlingConst p := norm_beltramiBilin_le_sharp hp
  have hbound : ‖S.G‖ * ‖μ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
    (mul_le_mul_of_nonneg_right hG_le (norm_nonneg μ)).trans_lt hμ
  exact S.inverseBornSeries_recovers_of_contrast_bound K₁_inv hleft hbound

/-- **Closed-Form `L²` Nonlinear Beltrami Inverse Born Recovery (`‖B‖₂ ≤ 1`):**
At `p = 2`, the sharp contrast radius simplifies to
`‖μ‖_∞ < sharpDataRadius (‖K₁⁺‖ · ‖M‖ · ‖u₀‖) / 2` with unit constant in front of `‖μ‖_∞`. -/
theorem beltrami_inverseBorn_recovers_L2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : LpC ∞ →L[ℂ] LpC (ENNReal.ofReal 2) →L[ℂ] F)
    (u₀ : LpC (ENNReal.ofReal 2))
    (K₁_inv : F →L[ℂ] LpC ∞)
    (hleft : ∀ μ : LpC ∞, K₁_inv (M μ u₀) = μ)
    {μ : LpC ∞}
    (hμ : ‖μ‖ < sharpDataRadius (‖K₁_inv‖ * ‖M‖ * ‖u₀‖) / 2) :
    let S := beltramiLippmannSchwinger 2 one_lt_two M u₀
    HasSum (S.invBornTerm K₁_inv (S.forwardMap μ)) μ := by
  set S := beltramiLippmannSchwinger 2 one_lt_two M u₀
  have hG_le : ‖S.G‖ ≤ 1 := norm_beltramiBilin_two_le_one
  have hbound : ‖S.G‖ * ‖μ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    calc ‖S.G‖ * ‖μ‖ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right hG_le (norm_nonneg μ)
      _ = ‖μ‖ := one_mul _
      _ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := hμ
  exact S.inverseBornSeries_recovers_of_contrast_bound K₁_inv hleft hbound

/-- **Pillar #6B Hörmander `L²` `∂̄` Bridge for CGO Scattering Amplitudes:**
Given any `C²` strictly plurisubharmonic scattering phase weight `φ : ℂᵈ → ℝ` with continuous
positive Levi lower bound `c : ℂᵈ → ℝ`, and any compactly supported `C²` approximate CGO
scattering amplitude `χ : ℂᵈ → ℂ`, Pillar #6B (`HormanderDbar.exists_holomorphic_sub_l2_bound`)
yields an entire holomorphic amplitude `F : ℂᵈ → ℂ` solving `∂̄ (F - χ) = -∂̄ χ` with quantitative
weighted `L²(e^{-φ})` approximation error controlled by `c⁻¹ ‖∂̄ χ‖²`. -/
theorem cgo_entire_amplitude_of_hormander {d : ℕ}
    {φ c : EuclideanSpace ℂ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc_pos : ∀ z, 0 < c z)
    (hlevi : ∀ (z : EuclideanSpace ℂ (Fin d)) (w : Fin d → ℂ),
      c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
        (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian φ z k j * w k).re)
    {χ : EuclideanSpace ℂ (Fin d) → ℂ} (hχ : ContDiff ℝ 2 χ) (hχ_cs : HasCompactSupport χ) :
    ∃ F : EuclideanSpace ℂ (Fin d) → ℂ,
      Differentiable ℂ F ∧
      Integrable (fun z ↦ ‖F z - χ z‖ ^ 2 * Real.exp (-φ z)) volume ∧
      (∫ z, ‖F z - χ z‖ ^ 2 * Real.exp (-φ z)) ≤
        ∫ z, (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z) :=
  exists_holomorphic_sub_l2_bound hφ hc hc_pos hlevi hχ hχ_cs

end PillarConvergence

end MathlibExt.Analysis.Scattering.BeltramiCGOInversion
