/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Unique continuation from infinity for `Δ + q` with `q ∈ L^∞ + L²` in 3D

Diffraction-tomography closure link 1 (forward field at real `k`), extension of rung R4 from
`L^∞` to `L²` contrasts. Main's contrast class is `SupportedL2 X hX`, so the forward-field glue
needs unique continuation for `Δ + k²(1 + η)` with `η ∈ L²`. In 3D this holds for every
essentially bounded solution that vanishes outside a ball, and the homogeneous field of main's
Lippmann–Schwinger operator (which acts on `L^∞(X)`) is such a solution.

## Route (Hähner's periodic estimate, `ℓ¹` variant; no Carleman, no Jerison–Kenig)

As in `BoundedContrastUniqueContinuationND`, map a box around the ball onto `𝕋³`, put
`w(y) = e^{-z y₀} u(a + L y)` with `z = t + iπ`, and get `σ_n ŵ_n = -L² (q w)^_n`. Split
`q = q_b + q_s` with `‖q_b‖ ≤ M` and `‖q_s‖_{L²}` small (`L²` tails are small). Then

* `‖w‖_{L²} ≤ ‖q w‖_{L²} / (2πt)` (Parseval, `‖σ_n‖ ≥ 2πt`), and
* `‖w‖_∞ ≤ Σ ‖ŵ_n‖ ≤ (Σ ‖σ_n‖⁻²)^{1/2} ‖q w‖_{L²}` (an `ℓ¹` Fourier series bounds its function,
  Cauchy–Schwarz),

with `‖q w‖_{L²} ≤ M ‖w‖_{L²} + ‖q_s‖_{L²} ‖w‖_∞`. The 3D lattice sum `Σ_{n ∈ ℤ³} ‖σ_n‖⁻²` is
bounded uniformly in `t ≥ 1` (far from the characteristic sphere `‖σ_n‖ ≳ |n|²`, near it
`‖σ_n‖ ≥ 2πt|2n₀+1|` on `O(t²)` points per `n₀`). Choosing first `‖q_s‖` small, then `t` large
forces `w = 0`.

## Main results

* `ae_norm_le_tsum_norm_mFourierCoeff`: `‖G‖ ≤ Σ ‖Ĝ_n‖` a.e. when the coefficients are `ℓ¹`.
* `ae_eq_zero_of_mFourierCoeff_relation_split`: the torus estimate for `q_b + q_s`.
* `summable_and_tsum_inv_normSq_hahnerSymbol_le`: `Σ_{n∈ℤ³} ‖σ_n(t)‖⁻² ≤ C` for all `t ≥ 1`.
* `exists_integral_sq_norm_tail_le`: `L²` tails are small.
* `ae_eq_zero_of_isVeryWeakSchrodingerSol_split`: unique continuation for `Δ + q₀ + q₁`,
  `q₀ ∈ L^∞`, `q₁ ∈ L²(ℝ³)`, bounded `u` vanishing outside a ball.
* **`helmholtz_unique_continuation_L2_3D`**: the Helmholtz form, `η ∈ L²(ℝ³)`.

## Scope

Three dimensions (the lattice sum diverges over `ℤ^d`, `d ≥ 4`). The solution must be
essentially bounded; this is automatic for the forward problem, where fields live in `L^∞(X)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex UnitAddTorus InnerProductSpace Laplacian Filter Topology
open scoped InnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

namespace MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: the torus estimate for a bounded-plus-`L²` potential -/

section Torus

variable {ι : Type*} [Fintype ι]

/-- **An `ℓ¹` Fourier series bounds its function:** if `G ∈ L²(𝕋^ι)` has absolutely summable
Fourier coefficients, then `‖G‖ ≤ Σ_n ‖Ĝ_n‖` almost everywhere. -/
theorem ae_norm_le_tsum_norm_mFourierCoeff {G : UnitAddTorus ι → ℂ} (hG : MemLp G 2)
    (hs : Summable fun n => ‖mFourierCoeff G n‖) :
    ∀ᵐ y, ‖G y‖ ≤ ∑' n, ‖mFourierCoeff G n‖ := by
  set c : (ι → ℤ) → ℂ := fun n => mFourierCoeff G n
  have hsum : Summable fun n => c n • (mFourier n : C(UnitAddTorus ι, ℂ)) :=
    Summable.of_norm (by simpa [norm_smul, mFourier_norm] using hs)
  set g : C(UnitAddTorus ι, ℂ) := ∑' n, c n • mFourier n
  have h1 : HasSum (fun n => c n • mFourierLp 2 n) (ContinuousMap.toLp 2 volume ℂ g) := by
    have := (ContinuousMap.toLp (E := ℂ) 2 volume ℂ).hasSum hsum.hasSum
    simpa only [map_smul] using this
  have hcg : ∀ n, mFourierCoeff (hG.toLp G) n = c n := fun n =>
    integral_congr_ae (hG.coeFn_toLp.mono fun y hy => by simp only [hy])
  have h2 := hasSum_mFourier_series_L2 (hG.toLp G)
  simp_rw [hcg] at h2
  have heq : ContinuousMap.toLp 2 volume ℂ g = hG.toLp G := h1.unique h2
  have hae : (g : UnitAddTorus ι → ℂ) =ᵐ[volume] G := by
    have e1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) g
    rw [heq] at e1
    exact e1.symm.trans hG.coeFn_toLp
  filter_upwards [hae] with y hy
  rw [← hy]
  have hgy : g y = ∑' n, c n * mFourier n y := by
    have h := hsum.hasSum.map (ContinuousMap.evalCLM ℂ y) (ContinuousMap.evalCLM ℂ y).continuous
    exact h.tsum_eq.symm
  rw [hgy]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le)
  · refine Summable.tsum_le_tsum (fun n => ?_) ?_ hs
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le)

/-- Cauchy–Schwarz for `ℓ²` sums, squared form. -/
theorem sq_tsum_mul_le {κ : Type*} {a b : κ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (has : Summable fun n => a n ^ 2) (hbs : Summable fun n => b n ^ 2) :
    Summable (fun n => a n * b n) ∧
      (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * ∑' n, b n ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have has' : Summable fun n => a n ^ (2 : ℝ) := by simpa [Real.rpow_two] using has
  have hbs' : Summable fun n => b n ^ (2 : ℝ) := by simpa [Real.rpow_two] using hbs
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq ha hb has' hbs'
  refine ⟨hsum, ?_⟩
  simp only [Real.rpow_two] at hle
  have h0 : 0 ≤ ∑' n, a n * b n := tsum_nonneg fun n => mul_nonneg (ha n) (hb n)
  have hA : 0 ≤ ∑' n, a n ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hB : 0 ≤ ∑' n, b n ^ 2 := tsum_nonneg fun n => sq_nonneg _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hle
  calc (∑' n, a n * b n) ^ 2 ≤ (Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 (by simpa using hle) 2
    _ = (∑' n, a n ^ 2) * ∑' n, b n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- **Periodic Faddeev estimate for a bounded-plus-`L²` potential.** If
`σ_n Ĝ_n = ((Q_b + Q_s) G)^_n` with `‖σ_n‖ ≥ c`, `Σ ‖σ_n‖⁻² ≤ S`, `‖Q_b‖ ≤ M`,
`‖Q_s‖_{L²}² ≤ δ²`, `G` bounded, `2 M < c` and `4 δ² S ≤ 1`, then `G = 0` a.e. The `L²` part
is controlled through `‖G‖_∞ ≤ ‖Ĝ‖_{ℓ¹}` and Cauchy–Schwarz against `Σ ‖σ_n‖⁻²`. -/
theorem ae_eq_zero_of_mFourierCoeff_relation_split {G Qb Qs : UnitAddTorus ι → ℂ}
    {σ : (ι → ℤ) → ℂ} {c M δ S K : ℝ} (hG : MemLp G 2) (hGK : ∀ᵐ y, ‖G y‖ ≤ K)
    (hQbm : AEStronglyMeasurable Qb) (hQb : ∀ᵐ y, ‖Qb y‖ ≤ M) (hM : 0 ≤ M)
    (hQs : MemLp Qs 2) (hQsδ : ∫ y, ‖Qs y‖ ^ 2 ≤ δ ^ 2)
    (hσ : ∀ n, c ≤ ‖σ n‖) (hMc : 2 * M < c)
    (hS : Summable fun n => (‖σ n‖ ^ 2)⁻¹) (hSle : ∑' n, (‖σ n‖ ^ 2)⁻¹ ≤ S)
    (hsmall : 4 * δ ^ 2 * S ≤ 1)
    (hrel : ∀ n, σ n * mFourierCoeff G n = mFourierCoeff (fun y => (Qb y + Qs y) * G y) n) :
    G =ᵐ[volume] 0 := by
  set H : UnitAddTorus ι → ℂ := fun y => (Qb y + Qs y) * G y
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hMc
  have hσ0 : ∀ n, σ n ≠ 0 := fun n h => by
    have := hσ n; rw [h, norm_zero] at this; linarith
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hGK' : ∀ᵐ y, ‖G y‖ ≤ max K 0 := hGK.mono fun y hy => hy.trans (le_max_left _ _)
  have hHm : AEStronglyMeasurable H :=
    (hQbm.add hQs.aestronglyMeasurable).mul hG.aestronglyMeasurable
  have hH : MemLp H 2 := by
    refine ((hG.norm.const_mul M).add (hQs.norm.const_mul (max K 0))).of_le hHm ?_
    filter_upwards [hQb, hGK'] with y h1 h2
    simp only [H, norm_mul, Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    calc ‖Qb y + Qs y‖ * ‖G y‖ ≤ (‖Qb y‖ + ‖Qs y‖) * ‖G y‖ := by gcongr; exact norm_add_le _ _
      _ = ‖Qb y‖ * ‖G y‖ + ‖Qs y‖ * ‖G y‖ := by ring
      _ ≤ M * ‖G y‖ + ‖Qs y‖ * max K 0 := by gcongr
      _ = M * ‖G y‖ + max K 0 * ‖Qs y‖ := by ring
  -- Parseval for `G` and `H`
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
  set X := ∫ t, ‖G t‖ ^ 2
  set Y := ∫ t, ‖H t‖ ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  -- `‖Ĝ n‖ = ‖σ n‖⁻¹ ‖Ĥ n‖`
  have hcoef : ∀ n, ‖mFourierCoeff G n‖ = ‖σ n‖⁻¹ * ‖mFourierCoeff H n‖ := fun n => by
    rw [← hrel n, norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hσ0 n)), one_mul]
  have hinv2 : ∀ n, (‖σ n‖⁻¹) ^ 2 = (‖σ n‖ ^ 2)⁻¹ := fun n => by rw [inv_pow]
  obtain ⟨hAs, hA2⟩ := sq_tsum_mul_le (a := fun n => ‖σ n‖⁻¹) (b := fun n => ‖mFourierCoeff H n‖)
    (fun _ => by positivity) (fun _ => norm_nonneg _) (by simpa only [hinv2] using hS)
    hsh.summable
  simp only [hinv2] at hA2
  rw [hsh.tsum_eq] at hA2
  have hAsum : Summable fun n => ‖mFourierCoeff G n‖ := by simpa only [hcoef] using hAs
  set A := ∑' n, ‖mFourierCoeff G n‖
  have hAeq : A = ∑' n, ‖σ n‖⁻¹ * ‖mFourierCoeff H n‖ := tsum_congr hcoef
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have hA2' : A ^ 2 ≤ S * Y := by
    rw [hAeq]; exact hA2.trans (mul_le_mul_of_nonneg_right hSle hY0)
  -- `|G| ≤ A`
  have hGA := ae_norm_le_tsum_norm_mFourierCoeff hG hAsum
  -- `Y ≤ 2 M² X + 2 A² δ²`
  have hQs2 : Integrable fun y => ‖Qs y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hQs.aestronglyMeasurable).1 hQs
  have hG2 : Integrable fun y => ‖G y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hYle : Y ≤ 2 * M ^ 2 * X + 2 * A ^ 2 * δ ^ 2 := by
    have hδ' : 2 * A ^ 2 * ∫ y, ‖Qs y‖ ^ 2 ≤ 2 * A ^ 2 * δ ^ 2 := by gcongr
    refine le_trans ?_ (add_le_add_right hδ' _)
    rw [show X = ∫ t, ‖G t‖ ^ 2 from rfl, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hG2.const_mul _) (hQs2.const_mul _)]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hHm).1 hH)
      ((hG2.const_mul _).add (hQs2.const_mul _)) ?_
    filter_upwards [hQb, hGA] with y h1 h2
    simp only [H]
    rw [norm_mul]
    have hab : ‖Qb y + Qs y‖ ≤ ‖Qb y‖ + ‖Qs y‖ := norm_add_le _ _
    have hGn := norm_nonneg (G y)
    have hQbn := norm_nonneg (Qb y)
    have hQsn := norm_nonneg (Qs y)
    have e1 : ‖Qb y‖ * ‖G y‖ ≤ M * ‖G y‖ := mul_le_mul_of_nonneg_right h1 hGn
    have e2 : ‖Qs y‖ * ‖G y‖ ≤ ‖Qs y‖ * A := mul_le_mul_of_nonneg_left h2 hQsn
    have e3 : ‖Qb y + Qs y‖ * ‖G y‖ ≤ M * ‖G y‖ + ‖Qs y‖ * A := by nlinarith
    have e4 : 0 ≤ ‖Qb y + Qs y‖ * ‖G y‖ := by positivity
    nlinarith [sq_nonneg (M * ‖G y‖ - ‖Qs y‖ * A)]
  -- `c² X ≤ Y`
  have hcX : c ^ 2 * X ≤ Y := by
    refine hasSum_le (fun n => ?_) (hsg.mul_left (c ^ 2)) hsh
    rw [← hrel n, norm_mul, mul_pow]
    gcongr
    exact hσ n
  -- combine
  have hS0 : 0 ≤ S := le_trans (tsum_nonneg fun _ => by positivity) hSle
  have hA0 : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have hAX : A ^ 2 ≤ 4 * S * M ^ 2 * X := by
    have h1 : A ^ 2 ≤ S * (2 * M ^ 2 * X + 2 * A ^ 2 * δ ^ 2) :=
      hA2'.trans (mul_le_mul_of_nonneg_left hYle hS0)
    nlinarith [sq_nonneg A, mul_nonneg hS0 (sq_nonneg M)]
  have hYX : Y ≤ 4 * M ^ 2 * X := by
    have : 2 * A ^ 2 * δ ^ 2 ≤ 2 * M ^ 2 * X := by
      have h := mul_le_mul_of_nonneg_left hAX (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)
      nlinarith [mul_nonneg (sq_nonneg M) hX0]
    linarith
  have hX : X = 0 := by
    have h4 : (2 * M) ^ 2 < c ^ 2 := pow_lt_pow_left₀ hMc (by positivity) two_ne_zero
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hG2).1 hX
  filter_upwards [hae] with y hy
  simpa using hy

end Torus

/-! ### Section 2: the 3D lattice sum `Σ_n ‖σ_n‖⁻²` is bounded uniformly in `t ≥ 1` -/

section LatticeSum

/-- Real part of the 3D Hähner symbol. -/
theorem hahnerSymbol_re_three (t : ℝ) (n : Fin 3 → ℤ) :
    (hahnerSymbol t n).re = t ^ 2 - Real.pi ^ 2 * (2 * (n 0 : ℝ) + 1) ^ 2 -
      4 * Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by
  simp only [hahnerSymbol, Fin.sum_univ_three, hahnerCoeff, hahnerWeight, Complex.add_re,
    pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
  simp
  ring

/-- Imaginary part of the 3D Hähner symbol. -/
theorem hahnerSymbol_im_three (t : ℝ) (n : Fin 3 → ℤ) :
    (hahnerSymbol t n).im = 2 * Real.pi * t * (2 * (n 0 : ℝ) + 1) := by
  simp only [hahnerSymbol, Fin.sum_univ_three, hahnerCoeff, hahnerWeight, Complex.add_im,
    pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
  simp
  ring

/-- Weight `1 + k²` on `ℤ`. -/
def latticeWeight (k : ℤ) : ℝ := 1 + (k : ℝ) ^ 2

theorem latticeWeight_pos (k : ℤ) : 0 < latticeWeight k := by unfold latticeWeight; positivity

/-- The two-sided indicator `1_{|k| ≤ t}`. -/
def boxIndicator (t : ℝ) (k : ℤ) : ℝ := if |(k : ℝ)| ≤ t then 1 else 0

/-- Odd squares: `1 ≤ (2k + 1)²` and `1 + k² ≤ 2 (2k + 1)²`. -/
theorem odd_sq_bounds (k : ℤ) :
    1 ≤ (2 * (k : ℝ) + 1) ^ 2 ∧ latticeWeight k ≤ 2 * (2 * (k : ℝ) + 1) ^ 2 := by
  unfold latticeWeight
  rcases (show k ≤ -1 ∨ 0 ≤ k by omega) with h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast h
    constructor <;> nlinarith
  · have h' : (0 : ℝ) ≤ k := by exact_mod_cast h
    constructor <;> nlinarith

/-- AM-GM in the form used for the far region:
`(a₀ a₁ a₂)^{-2/3}`-weights are dominated by `9 / (a₀ + a₁ + a₂)²`. -/
theorem inv_sq_sum_le_rpow {a0 a1 a2 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) :
    9 * ((a0 + a1 + a2) ^ 2)⁻¹ ≤
      a0 ^ (-(2 / 3) : ℝ) * a1 ^ (-(2 / 3) : ℝ) * a2 ^ (-(2 / 3) : ℝ) := by
  set g := a0 ^ (1 / 3 : ℝ) * a1 ^ (1 / 3 : ℝ) * a2 ^ (1 / 3 : ℝ)
  have hamgm : g ≤ (a0 + a1 + a2) / 3 := by
    have := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) ha0.le ha1.le ha2.le (by norm_num)
    linarith
  have hg0 : 0 < g := by positivity
  have e : ∀ a : ℝ, 0 < a → (a ^ (1 / 3 : ℝ)) ^ 2 = (a ^ (-(2 / 3) : ℝ))⁻¹ := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.rpow_neg ha.le, inv_inv]
    norm_num
  have hg2 : (g ^ 2)⁻¹ = a0 ^ (-(2 / 3) : ℝ) * a1 ^ (-(2 / 3) : ℝ) * a2 ^ (-(2 / 3) : ℝ) := by
    simp only [g, mul_pow, e a0 ha0, e a1 ha1, e a2 ha2, mul_inv, inv_inv]
  rw [← hg2]
  have hs : 0 < a0 + a1 + a2 := by positivity
  have hle : g ^ 2 ≤ ((a0 + a1 + a2) / 3) ^ 2 := pow_le_pow_left₀ hg0.le hamgm 2
  calc 9 * ((a0 + a1 + a2) ^ 2)⁻¹ = (((a0 + a1 + a2) / 3) ^ 2)⁻¹ := by field_simp; norm_num
    _ ≤ (g ^ 2)⁻¹ := inv_anti₀ (by positivity) hle

/-- Far region: if `P ≥ 2 t²` and `P ≥ π² s / 6`, then `((t² - P)² + b²)⁻¹ ≤ 144 / (π⁴ s²)`. -/
theorem inv_far_le {t P s b : ℝ} (hs : 0 < s) (hP : 2 * t ^ 2 ≤ P)
    (hPs : Real.pi ^ 2 * s / 6 ≤ P) :
    ((t ^ 2 - P) ^ 2 + b ^ 2)⁻¹ ≤ 16 / Real.pi ^ 4 * (9 * (s ^ 2)⁻¹) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : 0 < Real.pi ^ 2 * s / 6 := by positivity
  have hre : P ^ 2 / 4 ≤ (t ^ 2 - P) ^ 2 := by nlinarith [sq_nonneg t]
  have hPs2 : (Real.pi ^ 2 * s / 6) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ h0.le hPs 2
  have hN : (Real.pi ^ 2 * s / 6) ^ 2 / 4 ≤ (t ^ 2 - P) ^ 2 + b ^ 2 := by
    have := sq_nonneg b; linarith
  calc ((t ^ 2 - P) ^ 2 + b ^ 2)⁻¹ ≤ ((Real.pi ^ 2 * s / 6) ^ 2 / 4)⁻¹ :=
        inv_anti₀ (by positivity) hN
    _ = 16 / Real.pi ^ 4 * (9 * (s ^ 2)⁻¹) := by field_simp; norm_num

/-- Near region: `((t² - P)² + (2 π t m)²)⁻¹ ≤ (2 π² t² a)⁻¹` when `a ≤ 2 m²`. -/
theorem inv_near_le {t P m a : ℝ} (ht : 0 < t) (ha : 0 < a) (hm : a ≤ 2 * m ^ 2) :
    ((t ^ 2 - P) ^ 2 + (2 * Real.pi * t * m) ^ 2)⁻¹ ≤ 1 / (2 * Real.pi ^ 2 * t ^ 2) * a⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have hIm : (2 * Real.pi * t * m) ^ 2 = 4 * (Real.pi ^ 2 * t ^ 2) * m ^ 2 := by ring
  have h7 : 4 * (Real.pi ^ 2 * t ^ 2) * (a / 2) ≤ 4 * (Real.pi ^ 2 * t ^ 2) * m ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 := sq_nonneg (t ^ 2 - P)
  linarith only [hIm, h7, h8]

/-- **Pointwise bound on the inverse squared 3D Hähner symbol.** -/
theorem inv_normSq_hahnerSymbol_le {t : ℝ} (ht : 1 ≤ t) (n : Fin 3 → ℤ) :
    (‖hahnerSymbol t n‖ ^ 2)⁻¹ ≤
      16 / Real.pi ^ 4 * (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) *
        latticeWeight (n 1) ^ (-(2 / 3) : ℝ) * latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) +
      1 / (2 * Real.pi ^ 2 * t ^ 2) *
        ((latticeWeight (n 0))⁻¹ * boxIndicator t (n 1) * boxIndicator t (n 2)) := by
  have ha0 := latticeWeight_pos (n 0)
  have ha1 := latticeWeight_pos (n 1)
  have ha2 := latticeWeight_pos (n 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  obtain ⟨hm1, hm2⟩ := odd_sq_bounds (n 0)
  have hnorm : ‖hahnerSymbol t n‖ ^ 2 = (t ^ 2 - (Real.pi ^ 2 * (2 * (n 0 : ℝ) + 1) ^ 2 +
      4 * Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2))) ^ 2 +
      (2 * Real.pi * t * (2 * (n 0 : ℝ) + 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hahnerSymbol_re_three,
      hahnerSymbol_im_three]
    ring
  rw [hnorm]
  have hT1 : 0 ≤ 16 / Real.pi ^ 4 * (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) *
      latticeWeight (n 1) ^ (-(2 / 3) : ℝ) * latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) := by
    positivity
  have hT2 : 0 ≤ 1 / (2 * Real.pi ^ 2 * t ^ 2) *
      ((latticeWeight (n 0))⁻¹ * boxIndicator t (n 1) * boxIndicator t (n 2)) := by
    unfold boxIndicator; split_ifs <;> positivity
  rcases le_or_gt (2 * t ^ 2) (Real.pi ^ 2 * (2 * (n 0 : ℝ) + 1) ^ 2 +
      4 * Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2)) with hP | hP
  · refine le_trans ?_ (le_add_of_nonneg_right hT2)
    refine le_trans (inv_far_le (s := latticeWeight (n 0) + latticeWeight (n 1) +
      latticeWeight (n 2)) (by positivity) hP ?_) ?_
    · have h6 : latticeWeight (n 0) + latticeWeight (n 1) + latticeWeight (n 2) ≤
          6 * ((2 * (n 0 : ℝ) + 1) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by
        unfold latticeWeight at hm2 ⊢; nlinarith [sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
      have h4 : Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) ≤
          4 * Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by
        have : 0 ≤ Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by positivity
        linarith
      have h5 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)
      nlinarith
    · exact mul_le_mul_of_nonneg_left (inv_sq_sum_le_rpow ha0 ha1 ha2) (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left hT1)
    have hpi4 : 4 ≤ Real.pi ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) Real.two_le_pi 2; norm_num at this; linarith
    have hbox : ∀ i : Fin 3, i ≠ 0 → |((n i : ℤ) : ℝ)| ≤ t := by
      intro i hi
      have hx : 4 * Real.pi ^ 2 * (n i : ℝ) ^ 2 ≤ Real.pi ^ 2 * (2 * (n 0 : ℝ) + 1) ^ 2 +
          4 * Real.pi ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by
        fin_cases i
        · exact absurd rfl hi
        · simp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (n 2 : ℝ),
            sq_nonneg (2 * (n 0 : ℝ) + 1), sq_nonneg Real.pi]
        · simp only [Fin.reduceFinMk, Fin.isValue]; nlinarith [sq_nonneg (n 1 : ℝ),
            sq_nonneg (2 * (n 0 : ℝ) + 1), sq_nonneg Real.pi]
      rw [← sq_le_sq₀ (abs_nonneg _) ht0.le, sq_abs]
      have h4 : 4 * (n i : ℝ) ^ 2 ≤ Real.pi ^ 2 * (n i : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi4 (sq_nonneg _)
      nlinarith [sq_nonneg (n i : ℝ), sq_nonneg t]
    have hb1 : boxIndicator t (n 1) = 1 := by
      have h' := hbox 1 (by decide)
      simp only [boxIndicator, h', ↓reduceIte]
    have hb2 : boxIndicator t (n 2) = 1 := by
      have h' := hbox 2 (by decide)
      simp only [boxIndicator, h', ↓reduceIte]
    rw [hb1, hb2, mul_one, mul_one]
    exact inv_near_le ht0 ha0 hm2

/-- `(1 + k²)^{-s} ≤ |k|^{-2s} + 1_{k = 0}` for `s ≥ 0`. -/
theorem latticeWeight_rpow_neg_le {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    latticeWeight k ^ (-s) ≤ |(k : ℝ)| ^ (-(2 * s)) + if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [latticeWeight, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.one_rpow, ite_true]
    have : (0 : ℝ) ≤ |((0 : ℤ) : ℝ)| ^ (-(2 * s)) := by positivity
    simpa using this
  · simp only [hk, ↓reduceIte, add_zero]
    have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
    have h1 : |(k : ℝ)| ^ (-(2 * s)) = (|(k : ℝ)| ^ 2) ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk'.le]; congr 1; push_cast; ring
    rw [h1, sq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold latticeWeight; linarith)
      (by linarith)

theorem summable_latticeWeight_rpow_neg {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : ℤ => latticeWeight k ^ (-s) := by
  refine Summable.of_nonneg_of_le (fun k => by have := latticeWeight_pos k; positivity)
    (latticeWeight_rpow_neg_le (by linarith)) ?_
  exact (Real.summable_abs_int_rpow (by linarith)).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable

theorem summable_latticeWeight_inv : Summable fun k : ℤ => (latticeWeight k)⁻¹ := by
  have h := summable_latticeWeight_rpow_neg (s := 1) (by norm_num)
  simpa [Real.rpow_neg_one] using h

theorem boxIndicator_nonneg (t : ℝ) (k : ℤ) : 0 ≤ boxIndicator t k := by
  unfold boxIndicator; split_ifs <;> norm_num

theorem summable_boxIndicator_and_tsum_le {t : ℝ} (ht : 0 ≤ t) :
    Summable (boxIndicator t) ∧ ∑' k, boxIndicator t k ≤ 2 * t + 1 := by
  set s : Finset ℤ := Finset.Icc (-⌊t⌋) ⌊t⌋
  have hsupp : ∀ k ∉ s, boxIndicator t k = 0 := fun k hk => by
    unfold boxIndicator
    split_ifs with hkt
    swap; · rfl
    exfalso
    apply hk
    rw [Finset.mem_Icc]
    have h := abs_le.1 hkt
    constructor
    · have : -k ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith [h.1])
      omega
    · exact Int.le_floor.2 h.2
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ k ∈ s, boxIndicator t k ≤ ∑ _k ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by unfold boxIndicator; split_ifs <;> norm_num
    _ = (s.card : ℝ) := by simp
    _ ≤ 2 * t + 1 := by
        simp only [s, Int.card_Icc]
        have hf : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.2 ht
        have : (⌊t⌋ + 1 - -⌊t⌋).toNat = (2 * ⌊t⌋ + 1).toNat := by congr 1; ring
        rw [this]
        have hc : ((2 * ⌊t⌋ + 1).toNat : ℝ) = ((2 * ⌊t⌋ + 1 : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hc]
        push_cast
        have := Int.floor_le t
        linarith

/-- `ℤ³ ≃ ℤ × ℤ × ℤ`. -/
def fin3Equiv : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun n := (n 0, n 1, n 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem summable_prod3_and_tsum {f g h : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hh0 : ∀ k, 0 ≤ h k) (hf : Summable f) (hg : Summable g) (hh : Summable h) :
    Summable (fun n : Fin 3 → ℤ => f (n 0) * g (n 1) * h (n 2)) ∧
      ∑' n : Fin 3 → ℤ, f (n 0) * g (n 1) * h (n 2) = (∑' k, f k) * (∑' k, g k) * ∑' k, h k := by
  have hgh : Summable fun p : ℤ × ℤ => g p.1 * h p.2 := hg.mul_of_nonneg hh hg0 hh0
  have hgh' : Summable fun p : ℤ × ℤ => ‖g p.1 * h p.2‖ := by
    refine hgh.congr fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (hh0 _))]
  have hall : Summable fun p : ℤ × ℤ × ℤ => f p.1 * (g p.2.1 * h p.2.2) :=
    hf.mul_of_nonneg hgh hf0 (fun p => mul_nonneg (hg0 _) (hh0 _))
  have heq : (fun n : Fin 3 → ℤ => f (n 0) * g (n 1) * h (n 2)) =
      (fun p : ℤ × ℤ × ℤ => f p.1 * (g p.2.1 * h p.2.2)) ∘ fin3Equiv := by
    funext n; exact mul_assoc _ _ _
  rw [heq]
  refine ⟨(fin3Equiv.summable_iff).2 hall, ?_⟩
  rw [show tsum ((fun p : ℤ × ℤ × ℤ => f p.1 * (g p.2.1 * h p.2.2)) ∘ fin3Equiv) =
      ∑' p : ℤ × ℤ × ℤ, f p.1 * (g p.2.1 * h p.2.2) from
    fin3Equiv.tsum_eq (fun p : ℤ × ℤ × ℤ => f p.1 * (g p.2.1 * h p.2.2))]
  have hfn : Summable fun k => ‖f k‖ :=
    hf.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
  have hgn : Summable fun k => ‖g k‖ :=
    hg.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
  have hhn : Summable fun k => ‖h k‖ :=
    hh.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _)]
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm hgn hhn,
    tsum_mul_tsum_of_summable_norm hfn hgh']

/-- **Uniform bound on the 3D Hähner sum** `Σ_n ‖σ_n‖⁻²` for `t ≥ 1`. -/
theorem summable_and_tsum_inv_normSq_hahnerSymbol_le :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → Summable (fun n : Fin 3 → ℤ => (‖hahnerSymbol t n‖ ^ 2)⁻¹) ∧
      ∑' n : Fin 3 → ℤ, (‖hahnerSymbol t n‖ ^ 2)⁻¹ ≤ C := by
  set w : ℤ → ℝ := fun k => latticeWeight k ^ (-(2 / 3) : ℝ)
  set v : ℤ → ℝ := fun k => (latticeWeight k)⁻¹
  have hw0 : ∀ k, 0 ≤ w k := fun k => by have := latticeWeight_pos k; positivity
  have hv0 : ∀ k, 0 ≤ v k := fun k => by have := latticeWeight_pos k; positivity
  have hw : Summable w := summable_latticeWeight_rpow_neg (by norm_num)
  have hv : Summable v := summable_latticeWeight_inv
  obtain ⟨hW, hWeq⟩ := summable_prod3_and_tsum hw0 hw0 hw0 hw hw hw
  refine ⟨16 / Real.pi ^ 4 * ((∑' k, w k) * (∑' k, w k) * ∑' k, w k) +
    1 / (2 * Real.pi ^ 2) * ((∑' k, v k) * 9), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hB, hBle⟩ := summable_boxIndicator_and_tsum_le ht0
  obtain ⟨hV, hVeq⟩ := summable_prod3_and_tsum hv0 (boxIndicator_nonneg t)
    (boxIndicator_nonneg t) hv hB hB
  have hbound := inv_normSq_hahnerSymbol_le ht
  have hRHS : Summable fun n : Fin 3 → ℤ => 16 / Real.pi ^ 4 * (w (n 0) * w (n 1) * w (n 2)) +
      1 / (2 * Real.pi ^ 2 * t ^ 2) * (v (n 0) * boxIndicator t (n 1) * boxIndicator t (n 2)) :=
    (hW.mul_left _).add (hV.mul_left _)
  have hsum : Summable fun n : Fin 3 → ℤ => (‖hahnerSymbol t n‖ ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound hRHS
  refine ⟨hsum, ?_⟩
  refine (Summable.tsum_le_tsum hbound hsum hRHS).trans ?_
  rw [Summable.tsum_add (hW.mul_left _) (hV.mul_left _), tsum_mul_left, tsum_mul_left, hWeq, hVeq]
  have hBs : 0 ≤ ∑' k, boxIndicator t k := tsum_nonneg (boxIndicator_nonneg t)
  have hVs : 0 ≤ ∑' k, v k := tsum_nonneg hv0
  have hb2 : (∑' k, boxIndicator t k) * ∑' k, boxIndicator t k ≤ 9 * t ^ 2 := by
    have := mul_le_mul hBle hBle hBs (by linarith)
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : 1 / (2 * Real.pi ^ 2 * t ^ 2) * ((∑' k, v k) * (∑' k, boxIndicator t k) *
      ∑' k, boxIndicator t k) ≤ 1 / (2 * Real.pi ^ 2) * ((∑' k, v k) * 9) := by
    rw [mul_assoc (∑' k, v k)]
    have ht2 : 0 < t ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hb2 hVs
    nlinarith [mul_pos hpi hpi]
  linarith

end LatticeSum

/-! ### Section 3: unique continuation for `q ∈ L^∞ + L²` in 3D -/

section UniqueContinuation

/-- **`L²` tails are small:** for `q ∈ L²` (strongly measurable), the part of `q` above level `N`
has `L²` mass at most `ε` for some `N ≥ 0`. -/
theorem exists_integral_sq_norm_tail_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {q : E → ℂ} (hq : MemLp q 2 μ) (hqm : StronglyMeasurable q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 ≤ N ∧ ∫ x, ‖{x | N < ‖q x‖}.indicator q x‖ ^ 2 ∂μ ≤ ε := by
  set F : ℕ → E → ℝ := fun n x => ‖{x | (n : ℝ) < ‖q x‖}.indicator q x‖ ^ 2
  have hset : ∀ n : ℕ, MeasurableSet {x | (n : ℝ) < ‖q x‖} := fun n =>
    measurableSet_lt measurable_const hqm.measurable.norm
  have hq2 : Integrable (fun x => ‖q x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖q x‖ ^ 2) (fun n => ?_) hq2
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hqm.indicator (hset n)).aestronglyMeasurable.norm.pow 2)
    · simp only [F, Real.norm_eq_abs, abs_pow, abs_norm]
      by_cases hx : x ∈ {x | (n : ℝ) < ‖q x‖}
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]; positivity
    · obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖q x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hx : x ∉ {x | (n : ℝ) < ‖q x‖} :=
        not_lt.2 (hn₀.trans (by exact_mod_cast hn))
      simp only [F, Set.indicator_of_notMem hx, norm_zero]
      norm_num
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨n, n.cast_nonneg, hn.le⟩

/-- **Unique continuation from infinity for `Δ + q₀ + q₁`, `q₀ ∈ L^∞`, `q₁ ∈ L²(ℝ³)`,
pointwise-support form.** A bounded very weak solution vanishing outside a ball vanishes. -/
theorem ae_eq_zero_of_isVeryWeakSchrodingerSol_split_of_forall
    {u q₀ q₁ : EuclideanSpace ℝ (Fin 3) → ℂ} {c : EuclideanSpace ℝ (Fin 3)} {R M K : ℝ}
    (hum : AEStronglyMeasurable u) (huK : ∀ᵐ x, ‖u x‖ ≤ K)
    (hsupp : ∀ x, x ∉ Metric.closedBall c R → u x = 0) (hq₀m : AEStronglyMeasurable q₀)
    (hq₀ : ∀ᵐ x, ‖q₀ x‖ ≤ M) (hq₁ : MemLp q₁ 2) (hq₁m : StronglyMeasurable q₁)
    (hweak : IsVeryWeakSchrodingerSol u (fun x => q₀ x + q₁ x)) : u =ᵐ[volume] 0 := by
  set a := boxCorner c R
  set L := boxSide R
  have hL : L ≠ 0 := (boxSide_pos R).ne'
  have hL0 : 0 < L := boxSide_pos R
  set A := affineChart a L
  have hA := measurePreserving_affineChart a hL
  have hAe := measurableEmbedding_affineChart a hL
  set J := (chartScale 3 L).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  -- the uniform lattice-sum constant and the splitting level
  obtain ⟨C, hC⟩ := summable_and_tsum_inv_normSq_hahnerSymbol_le
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := 1 / (4 * L ^ 4 * C' * (J + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN0, hNε⟩ := exists_integral_sq_norm_tail_le hq₁ hq₁m hε
  set q₁s : EuclideanSpace ℝ (Fin 3) → ℂ := {x | N < ‖q₁ x‖}.indicator q₁
  set q₁b : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => q₁ x - q₁s x
  have hset : MeasurableSet {x | N < ‖q₁ x‖} :=
    measurableSet_lt measurable_const hq₁m.measurable.norm
  have hq₁b : ∀ x, ‖q₁b x‖ ≤ N := fun x => by
    by_cases hx : x ∈ {x | N < ‖q₁ x‖}
    · simp only [q₁b, q₁s, Set.indicator_of_mem hx, sub_self, norm_zero]; exact hN0
    · simp only [q₁b, q₁s, Set.indicator_of_notMem hx, sub_zero]
      simpa using hx
  have hq₁s : MemLp q₁s 2 := hq₁.indicator hset.nullMeasurableSet
  set M' := max M 0 + N
  have hM' : 0 ≤ M' := by positivity
  set t : ℝ := M' * L ^ 2 / Real.pi + 1
  have ht1 : 1 ≤ t := by simp only [t]; have : 0 ≤ M' * L ^ 2 / Real.pi := by positivity
                         linarith
  have ht : 0 ≤ t := by linarith
  obtain ⟨hCs, hCle⟩ := hC t ht1
  -- functions on the cube
  set g : (Fin 3 → ℝ) → ℂ := fun y => Complex.exp (-(hahnerWeight t * (y 0 : ℂ))) * u (A y)
  set Qb : (Fin 3 → ℝ) → ℂ := fun y => q₀ (A y) + q₁b (A y)
  set Qs : (Fin 3 → ℝ) → ℂ := fun y => q₁s (A y)
  have hsuppA : ∀ y, y ∉ unitCube (Fin 3) → u (A y) = 0 := fun y hy =>
    hsupp _ fun h => hy (mem_unitCube_of_affineChart_mem h)
  have hpull : ∀ {P : EuclideanSpace ℝ (Fin 3) → Prop}, (∀ᵐ x, P x) → ∀ᵐ y, P (A y) :=
    fun h => hA.quasiMeasurePreserving.ae (Measure.ae_smul_measure h _)
  have huAm : AEStronglyMeasurable (fun y => u (A y)) :=
    (hum.smul_measure (chartScale 3 L)).comp_measurePreserving hA
  have hq₀A : AEStronglyMeasurable (fun y => q₀ (A y)) :=
    (hq₀m.smul_measure (chartScale 3 L)).comp_measurePreserving hA
  have hq₁sA : MemLp Qs 2 := (hq₁s.smul_measure (chartScale_ne_top L)).comp_measurePreserving hA
  have hq₁bA : AEStronglyMeasurable (fun y => q₁b (A y)) :=
    (((hq₁m.sub (hq₁m.indicator hset)).aestronglyMeasurable).smul_measure
      (chartScale 3 L)).comp_measurePreserving hA
  have hQbm : AEStronglyMeasurable Qb := hq₀A.add hq₁bA
  have hQbb : ∀ᵐ y, ‖Qb y‖ ≤ M' := by
    filter_upwards [hpull hq₀] with y hy
    exact (norm_add_le _ _).trans (add_le_add (hy.trans (le_max_left _ _)) (hq₁b _))
  set K' := max K 0
  have huAK : ∀ᵐ y, ‖u (A y)‖ ≤ K' := (hpull huK).mono fun y hy => hy.trans (le_max_left _ _)
  have hexp_le : ∀ y ∈ unitCube (Fin 3),
      ‖Complex.exp (-(hahnerWeight t * (y 0 : ℂ)))‖ ≤ 1 := by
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
      huAm
  have hgK : ∀ᵐ y ∂(volume.restrict (unitCube (Fin 3))), ‖g y‖ ≤ K' := by
    rw [ae_restrict_iff' measurableSet_unitCube]
    filter_upwards [huAK] with y hy hyc
    simp only [g, norm_mul]
    calc ‖Complex.exp (-(hahnerWeight t * (y 0 : ℂ)))‖ * ‖u (A y)‖ ≤ 1 * K' := by
          gcongr
          · exact hexp_le y hyc
      _ = K' := one_mul _
  have hfin : IsFiniteMeasure (volume.restrict (unitCube (Fin 3))) := by
    rw [← measurePreserving_cubeRep.map_eq]; infer_instance
  have hg : MemLp g 2 (volume.restrict (unitCube (Fin 3))) :=
    MemLp.of_bound hgm.restrict K' hgK
  set G : UnitAddTorus (Fin 3) → ℂ := fun y => g (cubeRep y)
  have hG : MemLp G 2 := memLp_comp_cubeRep hg
  have hGK : ∀ᵐ y : UnitAddTorus (Fin 3), ‖G y‖ ≤ K' :=
    measurePreserving_cubeRep.quasiMeasurePreserving.ae hgK
  set QbT : UnitAddTorus (Fin 3) → ℂ := fun y => Qb (cubeRep y)
  set QsT : UnitAddTorus (Fin 3) → ℂ := fun y => Qs (cubeRep y)
  have hQbT : AEStronglyMeasurable QbT :=
    hQbm.restrict.comp_measurePreserving measurePreserving_cubeRep
  have hQbTb : ∀ᵐ y : UnitAddTorus (Fin 3), ‖QbT y‖ ≤ M' :=
    measurePreserving_cubeRep.quasiMeasurePreserving.ae (ae_restrict_of_ae hQbb)
  have hQsT : MemLp QsT 2 := memLp_comp_cubeRep (hq₁sA.restrict _)
  -- `L²` mass of the small part on the torus
  have hQs2 : Integrable (fun y => ‖Qs y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hq₁sA.aestronglyMeasurable).1 hq₁sA
  have hQsT2 : ∫ y, ‖QsT y‖ ^ 2 ≤ Real.sqrt (J * ε) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), show (∫ y, ‖QsT y‖ ^ 2) = ∫ y in unitCube (Fin 3), ‖Qs y‖ ^ 2
      from measurePreserving_cubeRep.integral_comp measurableEmbedding_cubeRep
        (fun y => ‖Qs y‖ ^ 2)]
    refine (setIntegral_le_integral hQs2 (Eventually.of_forall fun _ => by positivity)).trans ?_
    rw [show (∫ y, ‖Qs y‖ ^ 2) = ∫ x, ‖q₁s x‖ ^ 2 ∂(chartScale 3 L • volume) from
      hA.integral_comp hAe (fun x => ‖q₁s x‖ ^ 2), integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hNε hJ0
  -- the coefficient relation `σ_n / L² ⋅ Ĝ_n + ((Q_b + Q_s) G)^_n = 0`
  set Q : (Fin 3 → ℝ) → ℂ := fun y => q₀ (A y) + q₁ (A y)
  have hQeq : ∀ y, Qb y + Qs y = Q y := fun y => by simp only [Qb, Qs, Q, q₁b]; ring
  have hgi : Integrable g (volume.restrict (unitCube (Fin 3))) := hg.integrable one_le_two
  have hQsi : Integrable Qs (volume.restrict (unitCube (Fin 3))) :=
    (hq₁sA.restrict _).integrable one_le_two
  have hQgi : Integrable (fun y => Q y * g y) (volume.restrict (unitCube (Fin 3))) := by
    have h1 : Integrable (fun y => Qb y * g y) (volume.restrict (unitCube (Fin 3))) :=
      hgi.bdd_mul hQbm.restrict (ae_restrict_of_ae hQbb)
    have h2 : Integrable (fun y => g y * Qs y) (volume.restrict (unitCube (Fin 3))) :=
      hQsi.bdd_mul hgm.restrict hgK
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, ← hQeq y]
    ring
  have hmF : ∀ n : Fin 3 → ℤ,
      Continuous fun y : Fin 3 → ℝ => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) :=
    fun n => (mFourier (-n)).continuous.comp
      (continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i))
  have hmFb : ∀ (n : Fin 3 → ℤ) (y : Fin 3 → ℝ),
      ‖mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle))‖ ≤ 1 := fun n y =>
    (ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le
  have hI1 : ∀ n : Fin 3 → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * g y)
      (volume.restrict (unitCube (Fin 3))) := fun n =>
    hgi.bdd_mul (hmF n).aestronglyMeasurable (Eventually.of_forall (hmFb n))
  have hI2 : ∀ n : Fin 3 → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * (Q * g) y)
      (volume.restrict (unitCube (Fin 3))) := fun n =>
    hQgi.bdd_mul (hmF n).aestronglyMeasurable (Eventually.of_forall (hmFb n))
  set H : UnitAddTorus (Fin 3) → ℂ := fun y => (QbT y + QsT y) * G y
  have hH : H = fun y => (Q * g) (cubeRep y) := by
    funext y; simp only [H, QbT, QsT, G, Pi.mul_apply, hQeq]
  have hrel : ∀ n, hahnerSymbol t n / (L : ℂ) ^ 2 * mFourierCoeff G n + mFourierCoeff H n = 0 := by
    intro n
    rw [show G = fun y => g (cubeRep y) from rfl, hH,
      mFourierCoeff_comp_cubeRep g n, mFourierCoeff_comp_cubeRep (Q * g) n,
      ← integral_const_mul, ← integral_add ((hI1 n).const_mul _) (hI2 n),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [g, hsuppA y hy])]
    have hchg := integral_comp_affineChart a hL (fun x => u x *
      (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x +
        (q₀ x + q₁ x) * testExp t n a L x))
    rw [integral_testExp_eq_zero hweak hsupp t n a hL, smul_zero] at hchg
    rw [← hchg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [g, Q, Pi.mul_apply, testExp_affineChart t n a hL, hahnerExp_eq]
    ring
  -- apply the split torus estimate with `σ' = -σ / L²`
  have hnσ : ∀ n : Fin 3 → ℤ, ‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ = ‖hahnerSymbol t n‖ / L ^ 2 :=
    fun n => by rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hσ' : ∀ n : Fin 3 → ℤ, 2 * Real.pi * t / L ^ 2 ≤ ‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ :=
    fun n => by
      rw [hnσ]
      exact div_le_div_of_nonneg_right (two_pi_mul_le_norm_hahnerSymbol ht n) (sq_nonneg L)
  have hinv : ∀ n : Fin 3 → ℤ, (‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ ^ 2)⁻¹ =
      L ^ 4 * (‖hahnerSymbol t n‖ ^ 2)⁻¹ := fun n => by
    rw [hnσ, div_pow, inv_div, div_eq_mul_inv, ← pow_mul]
  have hS : Summable fun n : Fin 3 → ℤ => (‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ ^ 2)⁻¹ := by
    simp only [hinv]; exact hCs.mul_left _
  have hSle : ∑' n : Fin 3 → ℤ, (‖-(hahnerSymbol t n / (L : ℂ) ^ 2)‖ ^ 2)⁻¹ ≤ L ^ 4 * C' := by
    simp only [hinv]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hCle.trans (le_max_left _ _)) (by positivity)
  have hsmall : 4 * Real.sqrt (J * ε) ^ 2 * (L ^ 4 * C') ≤ 1 := by
    rw [Real.sq_sqrt (by positivity)]
    have hden : 0 < 4 * L ^ 4 * C' * (J + 1) := by positivity
    have e : 4 * (J * ε) * (L ^ 4 * C') = J / (J + 1) := by
      simp only [ε]; field_simp
    rw [e, div_le_one (by positivity)]
    linarith
  have hMc : 2 * M' < 2 * Real.pi * t / L ^ 2 := by
    have hcalc : 2 * Real.pi * t / L ^ 2 = 2 * M' + 2 * Real.pi / L ^ 2 := by
      simp only [t]; field_simp
    rw [hcalc]
    have : 0 < 2 * Real.pi / L ^ 2 := by positivity
    linarith
  have hG0 := ae_eq_zero_of_mFourierCoeff_relation_split hG hGK hQbT hQbTb hM' hQsT hQsT2 hσ'
    hMc hS hSle hsmall (fun n => by linear_combination (-1 : ℂ) * hrel n)
  -- back to `u`
  have hgc : ∀ᵐ y ∂(volume.restrict (unitCube (Fin 3))), g y = 0 := by
    rw [← measurePreserving_cubeRep.map_eq, measurableEmbedding_cubeRep.ae_map_iff]
    exact hG0
  have huA0 : ∀ᵐ y, u (A y) = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_unitCube).1 hgc] with y hy
    by_cases hyc : y ∈ unitCube (Fin 3)
    · simpa [g, Complex.exp_ne_zero] using hy hyc
    · exact hsuppA y hyc
  have hu0 : ∀ᵐ x ∂(chartScale 3 L • volume), u x = 0 := by
    rw [← hA.map_eq, hAe.ae_map_iff]; exact huA0
  exact (Measure.ae_ennreal_smul_measure_iff (chartScale_ne_zero hL)).1 hu0

/-- **Unique continuation from infinity for `Δ + q₀ + q₁` in 3D, `q₀ ∈ L^∞`, `q₁ ∈ L²(ℝ³)`.**
An essentially bounded very weak solution of `Δ u + (q₀ + q₁) u = 0` that vanishes a.e. outside a
ball vanishes a.e. No sign, reality or smallness condition on `q₀` or `q₁`. -/
theorem ae_eq_zero_of_isVeryWeakSchrodingerSol_split
    {u q₀ q₁ : EuclideanSpace ℝ (Fin 3) → ℂ} {c : EuclideanSpace ℝ (Fin 3)} {R M K : ℝ}
    (hum : AEStronglyMeasurable u) (huK : ∀ᵐ x, ‖u x‖ ≤ K)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0) (hq₀m : AEStronglyMeasurable q₀)
    (hq₀ : ∀ᵐ x, ‖q₀ x‖ ≤ M) (hq₁ : MemLp q₁ 2)
    (hweak : IsVeryWeakSchrodingerSol u (fun x => q₀ x + q₁ x)) : u =ᵐ[volume] 0 := by
  set u' := (Metric.closedBall c R).indicator u
  have hu' : u' =ᵐ[volume] u := by
    filter_upwards [hsupp] with x hx
    by_cases hxc : x ∈ Metric.closedBall c R
    · simp [u', hxc]
    · simp [u', hxc, hx hxc]
  set q₁' := hq₁.aestronglyMeasurable.mk q₁
  have hq₁' : q₁ =ᵐ[volume] q₁' := hq₁.aestronglyMeasurable.ae_eq_mk
  have hweak' : IsVeryWeakSchrodingerSol u' (fun x => q₀ x + q₁' x) := fun φ hφ hφc => by
    rw [← hweak φ hφ hφc]
    refine integral_congr_ae ?_
    filter_upwards [hu', hq₁'] with x hx hq
    rw [hx, hq]
  have h0 := ae_eq_zero_of_isVeryWeakSchrodingerSol_split_of_forall
    (hum.congr hu'.symm) (by filter_upwards [hu', huK] with x hx hk; rwa [hx])
    (fun x hx => Set.indicator_of_notMem hx u) hq₀m hq₀ (hq₁.ae_eq hq₁')
    hq₁.aestronglyMeasurable.stronglyMeasurable_mk hweak'
  exact hu'.symm.trans h0

/-- **3D Helmholtz unique continuation for `L²` contrasts.** If `u` is essentially bounded,
vanishes a.e. outside a ball, and solves `Δ u + k² (1 + η) u = 0` very weakly with
`η ∈ L²(ℝ³)` (complex, any sign of `Im η`), then `u = 0` a.e. -/
theorem helmholtz_unique_continuation_L2_3D {u η : EuclideanSpace ℝ (Fin 3) → ℂ}
    {c : EuclideanSpace ℝ (Fin 3)} {R K k : ℝ} (hum : AEStronglyMeasurable u)
    (huK : ∀ᵐ x, ‖u x‖ ≤ K) (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0)
    (hη : MemLp η 2)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * (Δ φ x + (k : ℂ) ^ 2 * (1 + η x) * φ x) = 0) : u =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_isVeryWeakSchrodingerSol_split (q₀ := fun _ => (k : ℂ) ^ 2)
    (q₁ := fun x => (k : ℂ) ^ 2 * η x) (M := ‖(k : ℂ) ^ 2‖) hum huK hsupp
    aestronglyMeasurable_const (Eventually.of_forall fun _ => le_rfl) (hη.const_mul _)
    fun φ hφ hφc => ?_
  rw [← hweak φ hφ hφc]
  congr 1
  funext x
  ring

end UniqueContinuation

end MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
