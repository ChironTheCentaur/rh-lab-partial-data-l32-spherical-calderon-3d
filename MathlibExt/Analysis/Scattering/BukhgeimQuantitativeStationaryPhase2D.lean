/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2
public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

/-!
# Quantitative Bukhgeim stationary phase in `L²` (AB4 rung R4)

Rung 1 (`BukhgeimStationaryPhase2D`) shows that the scaled Bukhgeim moments
`a M_a q (z₀) = a ∫ q(z) e^{2π i a (x - x₀)(y - y₀)} dz` converge to `q (z₀)`, with no rate, and
`BukhgeimUniqueness2D.exists_pairing_sub_moment_le` shows that the CGO pairing differs from the
moment by `O(τ^{-12/11})` uniformly in the centre. Stability needs a **rate** for the first step.
This file proves one in `L²(dz₀)` for Lipschitz `q`, and combines it with the remainder rate.

* `IsLipBox R L q`: `q` is `L`-Lipschitz in each variable and vanishes off `[-R, R]²`.
* `centreAvg_eq_integral_pft`: `a E_a q (x, y) = ∫ e^{2π i s y} P(x - s/a, s) ds`, where
  `P(x, s) = ∫ q(x, y) e^{-2π i y s} dy` is the partial Fourier transform in `y` (`pft`).
* `integral_norm_sq_inv_sub`: Plancherel for a difference on `ℝ`, from Plancherel on
  `L¹ ∩ L²` (`FourierPlancherelL1L2`) and Fubini only.
* `norm_pft_sub_le`, `norm_pft_le`: `|P(x', s) - P(x, s)| ≤ 2RL|x' - x|` and, shifting `y` by half
  a period, `|P(x, s)| ≤ RL/|s|`; hence `|P(x - s/a, s) - P(x, s)|² ≤ (2RL)² · 2/(a + s²)`
  (`norm_shiftDiff_sq_le`), supported in `x` on a set of length `4R`.
* **`integral_norm_sq_centreAvg_sub_le`**: `∫_{ℝ²} |a E_a q - q|² ≤ 32 π R³ L² / √a`, i.e.
  `‖a M_a q - q‖_{L²} = O(a^{-1/4})` (`integral_norm_sq_bukhgeimMoment_sub_le`, since
  `M_a q = E_a q`).
* `integral_norm_sq_le_of_moment_le` and its complex form
  `integral_norm_sq_le_of_phase_moment_le`: moments at most `ε` on the square `[-ρ, ρ]²` give
  `‖q‖²_{L²} ≤ 8 ρ² ε² + 64 π ρ³ C² / √(2τ/π)` (`a = 2τ/π`).
* **`exists_integral_norm_sq_le_of_pairing`**: with the CGO remainder rate,
  `‖V₁ - V₂‖²_{L²} ≤ 8 ρ² ((2τ/π)(η + D τ^{-12/11}))² + K/√τ` whenever the CGO pairings are at
  most `η` at every centre of `[-ρ, ρ]²`, for all `τ ≥ T`.

Scope. The rate is in `L²(dz₀)`, not pointwise: the planned pointwise
`|q(z₀) - a M_a q(z₀)| ≤ C a^{-1/2} ‖q‖_{C¹}` needs `q̂ ∈ L¹`, which `C¹` does not give in two
dimensions, and the `L²` form is what an `L²` stability estimate uses. The constants `D, T` of
the CGO step are those of `exists_pairing_sub_moment_le`, existential in `V₁, V₂`; making them
uniform over an a priori class `‖V‖_∞ ≤ M`, `Lip V ≤ L` is not done here.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* E. Blåsten, O. Yu. Imanuvilov, M. Yamamoto, *Stability and uniqueness for a two-dimensional
  inverse boundary value problem for less regular potentials*, Inverse Probl. Imaging 9 (2015),
  709-723.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimQuantitativeStationaryPhase2D

open MeasureTheory Real Filter Topology Complex Set
open scoped FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open scoped NNReal

/-! ### A support-and-sup bound for integrals on `ℝ` -/

/-- If `g` vanishes off a finite-measure set `S` and `‖g‖ ≤ C`, then `‖∫ g‖ ≤ C |S|`. -/
theorem norm_integral_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {S : Set ℝ} (hS : volume S < ⊤) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    (h0 : ∀ y ∉ S, g y = 0) : ‖∫ y, g y‖ ≤ C * volume.real S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const hS fun y _ => hC y

theorem volume_real_Icc_sym {R c : ℝ} (hR : 0 ≤ R) : volume.real (Icc (c - R) (c + R)) = 2 * R := by
  rw [Real.volume_real_Icc]; rw [max_eq_left (by linarith)]; ring

theorem volume_real_union_Icc_le {R c d : ℝ} (hR : 0 ≤ R) :
    volume.real (Icc (c - R) (c + R) ∪ Icc (d - R) (d + R)) ≤ 4 * R := by
  refine (measureReal_union_le _ _).trans ?_
  rw [volume_real_Icc_sym hR, volume_real_Icc_sym hR]; linarith

theorem volume_union_Icc_lt_top (c d R : ℝ) :
    volume (Icc (c - R) (c + R) ∪ Icc (d - R) (d + R)) < ⊤ :=
  measure_union_lt_top (by simp) (by simp)

/-! ### The Lipschitz box class -/

/-- `q` is Lipschitz with constant `L` in each variable and vanishes off the box `[-R, R]²`. -/
structure IsLipBox (R L : ℝ) (q : ℝ × ℝ → ℂ) : Prop where
  lip_fst : ∀ x x' y, ‖q (x', y) - q (x, y)‖ ≤ L * |x' - x|
  lip_snd : ∀ x y y', ‖q (x, y') - q (x, y)‖ ≤ L * |y' - y|
  supp : ∀ x y, q (x, y) ≠ 0 → |x| ≤ R ∧ |y| ≤ R

variable {R L : ℝ} {q : ℝ × ℝ → ℂ}

theorem IsLipBox.eq_zero_of_fst (h : IsLipBox R L q) {x : ℝ} (hx : R < |x|) (y : ℝ) :
    q (x, y) = 0 := by
  by_contra hne; exact absurd (h.supp x y hne).1 (not_le.2 hx)

theorem IsLipBox.eq_zero_of_snd (h : IsLipBox R L q) (x : ℝ) {y : ℝ} (hy : R < |y|) :
    q (x, y) = 0 := by
  by_contra hne; exact absurd (h.supp x y hne).2 (not_le.2 hy)

theorem IsLipBox.continuous (h : IsLipBox R L q) : Continuous q := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ z : ℝ × ℝ, ‖q z - q (x, y)‖ ≤ L * |z.1 - x| + L * |z.2 - y| := by
    rintro ⟨x', y'⟩
    calc ‖q (x', y') - q (x, y)‖ = ‖(q (x', y') - q (x, y')) + (q (x, y') - q (x, y))‖ := by
          congr 1; ring
      _ ≤ ‖q (x', y') - q (x, y')‖ + ‖q (x, y') - q (x, y)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (h.lip_fst _ _ _) (h.lip_snd _ _ _)
  refine squeeze_zero (fun z => norm_nonneg _) hb ?_
  have h1 : Tendsto (fun z : ℝ × ℝ => L * |z.1 - x| + L * |z.2 - y|) (𝓝 (x, y))
      (𝓝 (L * |x - x| + L * |y - y|)) := by
    refine Tendsto.add ?_ ?_ <;> refine Tendsto.const_mul _ ?_ <;>
      exact ((continuous_abs.comp (by fun_prop)).tendsto _)
  simpa using h1

theorem IsLipBox.hasCompactSupport (h : IsLipBox R L q) : HasCompactSupport q := by
  refine HasCompactSupport.intro
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) ?_
  rintro ⟨x, y⟩ hz
  by_contra hne
  obtain ⟨h1, h2⟩ := h.supp x y hne
  exact hz ⟨abs_le.1 h1, abs_le.1 h2⟩

theorem IsLipBox.integrable (h : IsLipBox R L q) : Integrable q :=
  h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

theorem IsLipBox.memLp (h : IsLipBox R L q) : MemLp q 2 :=
  h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport

theorem IsLipBox.continuous_slice (h : IsLipBox R L q) (x : ℝ) : Continuous fun y => q (x, y) :=
  h.continuous.comp (by fun_prop)

theorem IsLipBox.hasCompactSupport_slice (h : IsLipBox R L q) (x : ℝ) :
    HasCompactSupport fun y => q (x, y) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun y hy => ?_
  exact h.eq_zero_of_snd x (by rw [mem_Icc, ← abs_le] at hy; exact not_le.1 hy)

theorem IsLipBox.integrable_slice (h : IsLipBox R L q) (x : ℝ) : Integrable fun y => q (x, y) :=
  (h.continuous_slice x).integrable_of_hasCompactSupport (h.hasCompactSupport_slice x)

theorem IsLipBox.memLp_slice (h : IsLipBox R L q) (x : ℝ) : MemLp (fun y => q (x, y)) 2 :=
  (h.continuous_slice x).memLp_of_hasCompactSupport (h.hasCompactSupport_slice x)

theorem IsLipBox.exists_bound (h : IsLipBox R L q) : ∃ C, ∀ z, ‖q z‖ ≤ C :=
  h.continuous.bounded_above_of_compact_support h.hasCompactSupport


/-! ### The partial Fourier transform in the second variable -/

/-- Partial Fourier transform `P q (x, s) = ∫ q(x, y) e^{-2π i y s} dy`. -/
def pft (q : ℝ × ℝ → ℂ) (x s : ℝ) : ℂ := 𝓕 (fun y => q (x, y)) s

theorem pft_eq (q : ℝ × ℝ → ℂ) (x s : ℝ) :
    pft q x s = ∫ y, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * q (x, y) := by
  rw [pft, Real.fourier_eq']
  congr 1; ext y
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [show -2 * π * (s * y) = -2 * π * y * s by ring]

theorem norm_phase (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem pft_eq_zero (h : IsLipBox R L q) {x : ℝ} (hx : R < |x|) (s : ℝ) : pft q x s = 0 := by
  rw [pft_eq]
  simp [h.eq_zero_of_fst hx]

theorem continuous_pft (h : IsLipBox R L q) : Continuous fun p : ℝ × ℝ => pft q p.1 p.2 := by
  obtain ⟨C, hC⟩ := h.exists_bound
  simp_rw [pft_eq]
  refine continuous_of_dominated (bound := (Icc (-R) R).indicator fun _ => C) ?_ ?_ ?_ ?_
  · intro p
    exact ((by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((-2 * π * y * p.2 : ℝ) : ℂ) * I)).mul
        (h.continuous_slice p.1)).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, norm_phase, one_mul]
    by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy]; exact hC _
    · rw [indicator_of_notMem hy, h.eq_zero_of_snd p.1 (by
        rw [mem_Icc, ← abs_le] at hy; exact not_le.1 hy), norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · refine Eventually.of_forall fun y => ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp (((-2 * π * y * p.2 : ℝ) : ℂ) * I)).mul
        (h.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, y)))

/-- **Lipschitz in `x`**: `‖P(x', s) - P(x, s)‖ ≤ 2 R L |x' - x|`. -/
theorem norm_pft_sub_le (h : IsLipBox R L q) (hR : 0 ≤ R) (x x' s : ℝ) :
    ‖pft q x' s - pft q x s‖ ≤ 2 * R * L * |x' - x| := by
  rw [pft_eq, pft_eq, ← integral_sub]
  · have hb := norm_integral_le_of_bound (S := Icc (0 - R) (0 + R)) (by simp)
      (C := L * |x' - x|)
      (g := fun y => Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * q (x', y) -
        Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * q (x, y))
      (fun y => by rw [← mul_sub, norm_mul, norm_phase, one_mul]; exact h.lip_fst _ _ _)
      (fun y hy => by
        have hy' : R < |y| := by
          rw [zero_sub, zero_add, mem_Icc, ← abs_le] at hy; exact not_le.1 hy
        simp [h.eq_zero_of_snd _ hy'])
    rw [volume_real_Icc_sym hR] at hb
    linarith
  · exact ((by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I)).mul
        (h.continuous_slice x')).integrable_of_hasCompactSupport
        (h.hasCompactSupport_slice x').mul_left
  · exact ((by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I)).mul
        (h.continuous_slice x)).integrable_of_hasCompactSupport
        (h.hasCompactSupport_slice x).mul_left

theorem integrable_phase_mul_slice (h : IsLipBox R L q) (x s c : ℝ) :
    Integrable fun y => Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * q (x, y + c) := by
  have hc : Continuous fun y => q (x, y + c) := h.continuous.comp (by fun_prop)
  refine ((by fun_prop : Continuous fun y : ℝ =>
    Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I)).mul hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.mul_left ?_
  exact (h.hasCompactSupport_slice x).comp_homeomorph (Homeomorph.addRight c)

/-- **Decay in `s`** from Lipschitz continuity in `y` (shift by half a period):
`‖P(x, s)‖ ≤ R L / |s|`. -/
theorem norm_pft_le (h : IsLipBox R L q) (hR : 0 ≤ R) (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ‖pft q x s‖ ≤ R * L / |s| := by
  set e : ℝ → ℂ := fun y => Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) with he
  set c : ℝ := 1 / (2 * s) with hc
  have hshift : ∀ y, e (y + c) = -e y := by
    intro y
    simp only [he]
    rw [show (-2 * π * (y + c) * s : ℝ) = -2 * π * y * s + (-π) by
      rw [hc]; field_simp; ring]
    push_cast
    rw [add_mul, Complex.exp_add, show (-(π : ℂ)) * I = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    ring
  have hP : pft q x s = ∫ y, e y * q (x, y) := pft_eq q x s
  have hP' : pft q x s = -∫ y, e y * q (x, y + c) := by
    rw [hP, ← integral_add_right_eq_self (fun y => e y * q (x, y)) c, ← integral_neg]
    congr 1; ext y; rw [hshift]; ring
  have h2 : 2 * pft q x s = ∫ y, (e y * q (x, y) - e y * q (x, y + c)) := by
    have hi0 : Integrable fun y => e y * q (x, y) := by
      simpa only [add_zero] using integrable_phase_mul_slice h x s 0
    have hI : ∫ y, e y * q (x, y + c) = -pft q x s := by rw [hP']; ring
    rw [integral_sub hi0 (integrable_phase_mul_slice h x s c), ← hP, hI]; ring
  have hb := norm_integral_le_of_bound (S := Icc (0 - R) (0 + R) ∪ Icc (-c - R) (-c + R))
    (volume_union_Icc_lt_top _ _ _) (C := L * |c|)
    (g := fun y => e y * q (x, y) - e y * q (x, y + c))
    (fun y => by
      rw [← mul_sub, norm_mul, he, norm_phase, one_mul, norm_sub_rev]
      have := h.lip_snd x y (y + c)
      rwa [add_sub_cancel_left] at this)
    (fun y hy => by
      rw [mem_union, not_or] at hy
      obtain ⟨h1, h2⟩ := hy
      have hy1 : R < |y| := by
        rw [zero_sub, zero_add, mem_Icc, ← abs_le] at h1; exact not_le.1 h1
      have hy2 : R < |y + c| := by
        rw [mem_Icc, show -c - R = -R + -c by ring, show -c + R = R + -c by ring,
          ← sub_le_iff_le_add, ← le_sub_iff_add_le] at h2
        rw [← abs_le, sub_neg_eq_add] at h2
        exact not_le.1 h2
      simp [h.eq_zero_of_snd x hy1, h.eq_zero_of_snd x hy2])
  have hU := volume_real_union_Icc_le (R := R) (c := 0) (d := -c) hR
  have hL : 0 ≤ L := by
    have := h.lip_snd x 0 1
    have h0 := norm_nonneg (q (x, 1) - q (x, 0))
    norm_num at this; linarith
  rw [← h2, norm_mul, Complex.norm_two] at hb
  have hcabs : |c| = 1 / (2 * |s|) := by rw [hc, abs_div, abs_mul]; norm_num
  have hspos : 0 < |s| := abs_pos.2 hs
  have : 2 * ‖pft q x s‖ ≤ L * |c| * (4 * R) :=
    hb.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  rw [hcabs] at this
  rw [le_div_iff₀ hspos]
  field_simp at this
  nlinarith

theorem IsLipBox.nonneg_L (h : IsLipBox R L q) : 0 ≤ L := by
  have := h.lip_snd 0 0 1
  have h0 := norm_nonneg (q (0, 1) - q (0, 0))
  norm_num at this; linarith

/-- The `x`-shifted difference `D(x, s) = P(x - s/a, s) - P(x, s)`. -/
def shiftDiff (q : ℝ × ℝ → ℂ) (a x s : ℝ) : ℂ := pft q (x - s / a) s - pft q x s

theorem continuous_shiftDiff (h : IsLipBox R L q) (a : ℝ) :
    Continuous fun p : ℝ × ℝ => shiftDiff q a p.1 p.2 := by
  have hc := continuous_pft h
  exact (hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2 / a, p.2))).sub
    (hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2)))

theorem shiftDiff_eq_zero (h : IsLipBox R L q) {a x s : ℝ}
    (hx : x ∉ Icc (0 - R) (0 + R) ∪ Icc (s / a - R) (s / a + R)) : shiftDiff q a x s = 0 := by
  rw [mem_union, not_or] at hx
  obtain ⟨h1, h2⟩ := hx
  have hx1 : R < |x| := by
    rw [zero_sub, zero_add, mem_Icc, ← abs_le] at h1; exact not_le.1 h1
  have hx2 : R < |x - s / a| := by
    rw [mem_Icc, ← sub_le_iff_le_add', show s / a - R = -R + s / a by ring] at h2
    have h2' : ¬ |x - s / a| ≤ R := by
      rw [abs_le]; rintro ⟨h3, h4⟩; exact h2 ⟨by linarith, h4⟩
    exact not_le.1 h2'
  rw [shiftDiff, pft_eq_zero h hx1, pft_eq_zero h hx2, sub_zero]

theorem min_le_two_div {a s : ℝ} (ha : 0 < a) {A : ℝ} (h1 : A ≤ s ^ 2 / a ^ 2)
    (h2 : s ≠ 0 → A ≤ 1 / s ^ 2) : A ≤ 2 / (a + s ^ 2) := by
  have hpos : 0 < a + s ^ 2 := by positivity
  rcases le_or_gt (s ^ 2) a with hs | hs
  · refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [sq_nonneg s]
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    refine (h2 hs0).trans ?_
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith

/-- **Pointwise bound** `‖D(x, s)‖² ≤ (2RL)² · 2 / (a + s²)`: the `x`-Lipschitz bound
`2RL |s|/a` for `s² ≤ a`, the decay bound `2RL/|s|` beyond. -/
theorem norm_shiftDiff_sq_le (h : IsLipBox R L q) (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a)
    (x s : ℝ) : ‖shiftDiff q a x s‖ ^ 2 ≤ (2 * R * L) ^ 2 * (2 / (a + s ^ 2)) := by
  have hL := h.nonneg_L
  set K := 2 * R * L with hK
  have hK0 : 0 ≤ K := by positivity
  rcases eq_or_lt_of_le hK0 with hK' | hKpos
  · have : ‖shiftDiff q a x s‖ ≤ 0 := by
      have := norm_pft_sub_le h hR x (x - s / a) s
      rw [shiftDiff]; rw [← hK, ← hK'] at this; simpa using this
    have h0 : ‖shiftDiff q a x s‖ = 0 := le_antisymm this (norm_nonneg _)
    rw [h0, ← hK']; simp
  have hdiv : ‖shiftDiff q a x s‖ ^ 2 / K ^ 2 ≤ 2 / (a + s ^ 2) := by
    refine min_le_two_div ha ?_ ?_
    · have h1 := norm_pft_sub_le h hR x (x - s / a) s
      rw [show x - s / a - x = -(s / a) by ring, abs_neg, abs_div, abs_of_pos ha] at h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : ‖shiftDiff q a x s‖ * a ≤ K * |s| := by
        rw [shiftDiff]; rw [← hK] at h1
        rw [← le_div_iff₀ ha, mul_div_assoc]; exact h1
      have hn := norm_nonneg (shiftDiff q a x s)
      have : (‖shiftDiff q a x s‖ * a) ^ 2 ≤ (K * |s|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1' 2
      nlinarith [sq_abs s]
    · intro hs
      have hspos : 0 < |s| := abs_pos.2 hs
      have h1 := norm_pft_le h hR (x - s / a) hs
      have h2 := norm_pft_le h hR x hs
      have h3 : ‖shiftDiff q a x s‖ ≤ K / |s| := by
        rw [shiftDiff]
        refine (norm_sub_le _ _).trans ?_
        rw [hK, show 2 * R * L / |s| = R * L / |s| + R * L / |s| by ring]
        exact add_le_add h1 h2
      have h4 : ‖shiftDiff q a x s‖ * |s| ≤ K := by rwa [le_div_iff₀ hspos] at h3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn := norm_nonneg (shiftDiff q a x s)
      have : (‖shiftDiff q a x s‖ * |s|) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      nlinarith [sq_abs s]
  rwa [div_le_iff₀ (by positivity), mul_comm] at hdiv

/-! ### The centre average as an inverse partial Fourier transform -/

/-- **Partial-Fourier form of the centre average**:
`a E_a q (x, y) = ∫ e^{2π i s y} P(x - s/a, s) ds`. -/
theorem centreAvg_eq_integral_pft (h : IsLipBox R L q) {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (a : ℂ) * centreAvg a q (x, y) =
      ∫ s, Complex.exp (((2 * π * s * y : ℝ) : ℂ) * I) * pft q (x - s / a) s := by
  have hint := integrable_mul_chirp_centred h.integrable a (x, y)
  rw [Measure.volume_eq_prod] at hint
  have h0 : centreAvg a q (x, y) = ∫ x₀, ∫ y₀, q (x₀, y₀) * chirp a (x - x₀) (y - y₀) := by
    rw [centreAvg, Measure.volume_eq_prod, integral_prod _ hint]
  have h1 : ∀ x₀, ∫ y₀, q (x₀, y₀) * chirp a (x - x₀) (y - y₀) =
      Complex.exp (((2 * π * (a * (x - x₀)) * y : ℝ) : ℂ) * I) * pft q x₀ (a * (x - x₀)) :=
    fun x₀ => integral_chirp_y (fun y₀ => q (x₀, y₀)) a (x - x₀) y
  set Ψ : ℝ → ℂ := fun s => Complex.exp (((2 * π * s * y : ℝ) : ℂ) * I) * pft q (x - s / a) s
  have h2 : ∫ x₀, Complex.exp (((2 * π * (a * (x - x₀)) * y : ℝ) : ℂ) * I) *
      pft q x₀ (a * (x - x₀)) = ∫ u, Ψ (a * u) := by
    rw [← integral_sub_left_eq_self (fun u => Ψ (a * u)) volume x]
    congr 1; ext x₀
    simp only [Ψ]
    rw [mul_div_cancel_left₀ _ ha.ne', sub_sub_cancel]
  rw [h0, funext h1, h2, Measure.integral_comp_mul_left Ψ a, abs_inv, abs_of_pos ha,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

/-! ### Plancherel for a difference on `ℝ` -/

theorem fourier_eq_integral (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ y, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * f y := by
  rw [Real.fourier_eq']
  congr 1; ext y
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [show -2 * π * (s * y) = -2 * π * y * s by ring]

/-- `‖A - B‖₂² = ‖A‖₂² + ‖B‖₂² - 2 Re ⟨A, B⟩` on `L²(ℝ)`. -/
theorem integral_norm_sub_sq {A B : ℝ → ℂ} (hA : MemLp A 2) (hB : MemLp B 2) :
    ∫ y, ‖A y - B y‖ ^ 2 =
      (∫ y, ‖A y‖ ^ 2) + (∫ y, ‖B y‖ ^ 2) - 2 * (∫ y, conj (A y) * B y).re := by
  have hA2 : Integrable fun y => ‖A y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA
  have hB2 : Integrable fun y => ‖B y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
  have hAB : Integrable fun y => conj (A y) * B y := hA.star.integrable_mul hB
  have hpt : ∀ y, ‖A y - B y‖ ^ 2 = ‖A y‖ ^ 2 + ‖B y‖ ^ 2 - 2 * (conj (A y) * B y).re := by
    intro y
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    congr 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsum : Integrable fun y => ‖A y‖ ^ 2 + ‖B y‖ ^ 2 := hA2.add hB2
  have hre : Integrable fun y => 2 * (conj (A y) * B y).re := hAB.re.const_mul 2
  have hre' : ∫ y, (conj (A y) * B y).re = (∫ y, conj (A y) * B y).re := integral_re hAB
  simp_rw [hpt]
  rw [integral_sub hsum hre, integral_add hA2 hB2, integral_const_mul, hre']

/-- **Plancherel for a difference**: for `f, g ∈ L¹ ∩ L²(ℝ)`,
`∫ |𝓕⁻¹ g - f|² = ∫ |g - 𝓕 f|²` (with `𝓕⁻¹ g (y) = ∫ e^{2π i s y} g(s) ds`); only the
forward Fourier integral of `L¹ ∩ L²` functions is used. -/
theorem integral_norm_sq_inv_sub {f g : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ y, ‖(∫ s, Complex.exp (((2 * π * s * y : ℝ) : ℂ) * I) * g s) - f y‖ ^ 2 =
      ∫ s, ‖g s - 𝓕 f s‖ ^ 2 := by
  set gn : ℝ → ℂ := fun s => g (-s) with hgn
  have hgn1 : Integrable gn := hg1.comp_neg
  have hgn2 : MemLp gn 2 := hg2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  set K : ℝ → ℂ := fun y => ∫ s, Complex.exp (((2 * π * s * y : ℝ) : ℂ) * I) * g s with hK
  have hKF : K = 𝓕 gn := by
    ext y
    rw [fourier_eq_integral]
    simp only [hK]
    rw [← integral_neg_eq_self (fun s => Complex.exp (((2 * π * s * y : ℝ) : ℂ) * I) * g s)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hgn]
    congr 3; push_cast; ring
  have hK2 : MemLp K 2 := hKF ▸ memLp_two_fourier hgn1 hgn2
  have hF2 : MemLp (𝓕 f) 2 := memLp_two_fourier hf1 hf2
  change ∫ y, ‖K y - f y‖ ^ 2 = _
  rw [integral_norm_sub_sq hK2 hf2, integral_norm_sub_sq hg2 hF2]
  have e1 : ∫ y, ‖K y‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 := by
    rw [hKF, integral_norm_sq_fourier_eq hgn1 hgn2]
    exact integral_neg_eq_self (fun s => ‖g s‖ ^ 2) volume
  have e2 : ∫ s, ‖𝓕 f s‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := integral_norm_sq_fourier_eq hf1 hf2
  have e3 : ∫ y, conj (K y) * f y = ∫ s, conj (g s) * 𝓕 f s := by
    have hc : ∀ y, conj (K y) =
        ∫ s, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * conj (g s) := by
      intro y
      rw [hK, ← integral_conj]
      congr 1; ext s
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
    have hint : Integrable (Function.uncurry fun (y s : ℝ) =>
        Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * (conj (g s) * f y))
        (volume.prod volume) := by
      have hp : Integrable (fun z : ℝ × ℝ => f z.1 * conj (g z.2)) (volume.prod volume) :=
        hf1.mul_prod (memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 hg1).star)
      refine (hp.bdd_mul (c := 1) (f := fun z : ℝ × ℝ =>
        Complex.exp (((-2 * π * z.1 * z.2 : ℝ) : ℂ) * I)) ?_ ?_).congr ?_
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
          Complex.exp (((-2 * π * z.1 * z.2 : ℝ) : ℂ) * I)).aestronglyMeasurable
      · exact Eventually.of_forall fun z => (norm_phase _).le
      · exact Eventually.of_forall fun z => by
          obtain ⟨y, s⟩ := z
          simp only [Function.uncurry_apply_pair]; ring
    simp_rw [hc]
    calc ∫ y, (∫ s, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * conj (g s)) * f y
        = ∫ y, ∫ s, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * (conj (g s) * f y) := by
          congr 1; ext y; rw [← integral_mul_const]; congr 1; ext s; ring
      _ = ∫ s, ∫ y, Complex.exp (((-2 * π * y * s : ℝ) : ℂ) * I) * (conj (g s) * f y) :=
          integral_integral_swap hint
      _ = ∫ s, conj (g s) * 𝓕 f s := by
          congr 1; ext s; rw [fourier_eq_integral, ← integral_const_mul]
          congr 1; ext y; ring
  rw [e1, e2, e3]

/-! ### The `L²` estimate -/

theorem hasCompactSupport_pft_shift (h : IsLipBox R L q) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasCompactSupport fun s => pft q (x - s / a) s := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a * (x - R)) (b := a * (x + R)))
    fun s hs => pft_eq_zero h ?_ s
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · have : s / a < x - R := by rw [div_lt_iff₀ ha]; linarith
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have : x + R < s / a := by rw [lt_div_iff₀ ha]; linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- **Slice identity**: for each `x`, `∫ |a E_a q (x, y) - q (x, y)|² dy = ∫ |D(x, s)|² ds`. -/
theorem integral_norm_sq_slice (h : IsLipBox R L q) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y, ‖(a : ℂ) * centreAvg a q (x, y) - q (x, y)‖ ^ 2 = ∫ s, ‖shiftDiff q a x s‖ ^ 2 := by
  have hg : Continuous fun s => pft q (x - s / a) s :=
    (continuous_pft h).comp (by fun_prop : Continuous fun s : ℝ => (x - s / a, s))
  have hgc := hasCompactSupport_pft_shift h ha x
  simp_rw [centreAvg_eq_integral_pft h ha x]
  exact integral_norm_sq_inv_sub (h.integrable_slice x) (h.memLp_slice x)
    (hg.integrable_of_hasCompactSupport hgc) (hg.memLp_of_hasCompactSupport hgc)

theorem integral_two_div_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, 2 / (a + s ^ 2) = 2 * π / √a := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hpt : ∀ s : ℝ, 2 / (a + s ^ 2) = 2 / a * (1 + (s / √a) ^ 2)⁻¹ := by
    intro s
    rw [div_pow, Real.sq_sqrt ha.le]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hsa, smul_eq_mul]
  have h2 : √a * √a = a := Real.mul_self_sqrt ha.le
  field_simp
  nlinarith [h2, Real.pi_pos]

theorem integrable_two_div_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun s : ℝ => 2 / (a + s ^ 2) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hpt : (fun s : ℝ => 2 / (a + s ^ 2)) = fun s => 2 / a * (1 + (s / √a) ^ 2)⁻¹ := by
    funext s
    rw [div_pow, Real.sq_sqrt ha.le]
    field_simp
  rw [hpt]
  exact (integrable_inv_one_add_sq.comp_div hsa.ne').const_mul _

/-- Per-frequency bound `∫ |D(x, s)|² dx ≤ 4R (2RL)² · 2/(a + s²)`. -/
theorem integral_norm_sq_shiftDiff_le (h : IsLipBox R L q) (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a)
    (s : ℝ) : ∫ x, ‖shiftDiff q a x s‖ ^ 2 ≤ (2 * R * L) ^ 2 * (2 / (a + s ^ 2)) * (4 * R) := by
  have hb := norm_integral_le_of_bound
    (S := Icc (0 - R) (0 + R) ∪ Icc (s / a - R) (s / a + R)) (volume_union_Icc_lt_top _ _ _)
    (C := (2 * R * L) ^ 2 * (2 / (a + s ^ 2))) (g := fun x => ‖shiftDiff q a x s‖ ^ 2)
    (fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact norm_shiftDiff_sq_le h hR ha x s)
    (fun x hx => by simp [shiftDiff_eq_zero h hx])
  have hU := volume_real_union_Icc_le (R := R) (c := 0) (d := s / a) hR
  have hC : 0 ≤ (2 * R * L) ^ 2 * (2 / (a + s ^ 2)) := by positivity
  exact (Real.le_norm_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hU hC))

theorem integrable_shiftDiff_sq (h : IsLipBox R L q) (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry fun x s => ‖shiftDiff q a x s‖ ^ 2) (volume.prod volume) := by
  have hc : Continuous (Function.uncurry fun x s => ‖shiftDiff q a x s‖ ^ 2) :=
    ((continuous_shiftDiff h a).norm.pow 2).congr fun p => rfl
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
  · refine (hc.comp (by fun_prop : Continuous fun x : ℝ => (x, s))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((isCompact_Icc (a := 0 - R) (b := 0 + R)).union
        (isCompact_Icc (a := s / a - R) (b := s / a + R))) fun x hx => ?_)
    simp [shiftDiff_eq_zero h hx]
  · refine (((integrable_two_div_add_sq ha).const_mul ((2 * R * L) ^ 2)).mul_const
      (4 * R)).mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact (hc.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Function.uncurry_apply_pair, norm_pow, norm_norm]
      exact integral_norm_sq_shiftDiff_le h hR ha s

/-- **Quantitative Bukhgeim stationary phase in `L²` (Lipschitz class).** For `q` Lipschitz
(constant `L` in each variable) and vanishing off `[-R, R]²`, and `a > 0`,
`∫_{ℝ²} |a E_a q - q|² ≤ 32 π R³ L² / √a`, i.e. `‖a E_a q - q‖_{L²} = O(a^{-1/4})`. -/
theorem integral_norm_sq_centreAvg_sub_le (h : IsLipBox R L q) (hR : 0 ≤ R) {a : ℝ}
    (ha : 0 < a) :
    ∫ z, ‖(a : ℂ) * centreAvg a q z - q z‖ ^ 2 ≤ 32 * π * R ^ 3 * L ^ 2 / √a := by
  have hmem : MemLp (fun z => (a : ℂ) * centreAvg a q z - q z) 2 :=
    (memLp_two_centreAvg ha h.integrable h.memLp).sub h.memLp
  have hE : Integrable (fun z => ‖(a : ℂ) * centreAvg a q z - q z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  rw [Measure.volume_eq_prod] at hE ⊢
  rw [integral_prod _ hE]
  simp_rw [integral_norm_sq_slice h ha]
  rw [integral_integral_swap (integrable_shiftDiff_sq h hR ha)]
  have hbound : Integrable fun s : ℝ => (2 * R * L) ^ 2 * (2 / (a + s ^ 2)) * (4 * R) :=
    ((integrable_two_div_add_sq ha).const_mul _).mul_const _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun s =>
    integral_nonneg fun _ => by positivity) hbound
    (Eventually.of_forall fun s => integral_norm_sq_shiftDiff_le h hR ha s)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul, integral_two_div_add_sq ha]
  ring

/-- The Bukhgeim moment is the centre average (the chirp is even). -/
theorem bukhgeimMoment_eq_centreAvg (q : ℝ × ℝ → ℂ) (a : ℝ) (z : ℝ × ℝ) :
    bukhgeimMoment q a z = centreAvg a q z := by
  rw [bukhgeimMoment, centreAvg]
  congr 1; ext z₀
  rw [← chirp_neg_neg, neg_sub, neg_sub]

/-- `L²` stationary phase in the moment form `‖a M_a q - q‖²_{L²} ≤ 32 π R³ L² / √a`. -/
theorem integral_norm_sq_bukhgeimMoment_sub_le (h : IsLipBox R L q) (hR : 0 ≤ R) {a : ℝ}
    (ha : 0 < a) :
    ∫ z, ‖(a : ℂ) * bukhgeimMoment q a z - q z‖ ^ 2 ≤ 32 * π * R ^ 3 * L ^ 2 / √a := by
  simp_rw [bukhgeimMoment_eq_centreAvg]
  exact integral_norm_sq_centreAvg_sub_le h hR ha

/-! ### From moment bounds on the box to an `L²` bound on `q` -/

theorem volume_real_box (hR : 0 ≤ R) :
    volume.real (Icc (-R) R ×ˢ Icc (-R) R : Set (ℝ × ℝ)) = 4 * R ^ 2 := by
  rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **Quantitative Bukhgeim inequality (`ℝ²` form).** If the scaled moments are at most `ε`
at every centre of the box `[-R, R]²`, then `‖q‖²_{L²} ≤ 8 R² ε² + 64 π R³ L² / √a`. -/
theorem integral_norm_sq_le_of_moment_le (h : IsLipBox R L q) (hR : 0 ≤ R) {a ε : ℝ}
    (ha : 0 < a)
    (hε : ∀ z : ℝ × ℝ, |z.1| ≤ R → |z.2| ≤ R → ‖(a : ℂ) * bukhgeimMoment q a z‖ ≤ ε) :
    ∫ z, ‖q z‖ ^ 2 ≤ 8 * R ^ 2 * ε ^ 2 + 64 * π * R ^ 3 * L ^ 2 / √a := by
  set S : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  set A : ℝ × ℝ → ℂ := fun z => (a : ℂ) * bukhgeimMoment q a z with hA
  have hAm : MemLp A 2 := by
    simp only [hA, bukhgeimMoment_eq_centreAvg]
    exact memLp_two_centreAvg ha h.integrable h.memLp
  have hA2 : Integrable fun z => ‖A z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hAm.aestronglyMeasurable).1 hAm
  have hD2 : Integrable fun z => ‖A z - q z‖ ^ 2 := by
    have hm := hAm.sub h.memLp
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hq0 : ∀ z ∉ S, ‖q z‖ ^ 2 = 0 := by
    rintro ⟨x, y⟩ hz
    by_contra hne
    have hne' : q (x, y) ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨h1, h2⟩ := h.supp x y hne'
    exact hz ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hpt : ∀ z, ‖q z‖ ^ 2 ≤ 2 * ‖A z - q z‖ ^ 2 + 2 * ‖A z‖ ^ 2 := by
    intro z
    have h1 : ‖q z‖ ≤ ‖A z‖ + ‖A z - q z‖ := by
      calc ‖q z‖ = ‖A z - (A z - q z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h2 := norm_nonneg (q z)
    nlinarith [sq_nonneg (‖A z‖ - ‖A z - q z‖), norm_nonneg (A z), norm_nonneg (A z - q z)]
  have hAS : ∫ z in S, ‖A z‖ ^ 2 ≤ ε ^ 2 * (4 * R ^ 2) := by
    rw [← volume_real_box hR, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hA2.integrableOn (integrableOn_const (by
      rw [hS, Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Icc, ENNReal.mul_eq_top])) hSm fun z hz => ?_
    have hz1 := abs_le.2 hz.1
    have hz2 := abs_le.2 hz.2
    exact pow_le_pow_left₀ (norm_nonneg _) (hε z hz1 hz2) 2
  have hsum : Integrable fun z => 2 * ‖A z - q z‖ ^ 2 + 2 * ‖A z‖ ^ 2 :=
    (hD2.const_mul 2).add (hA2.const_mul 2)
  calc ∫ z, ‖q z‖ ^ 2 = ∫ z in S, ‖q z‖ ^ 2 :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hq0).symm
    _ ≤ ∫ z in S, (2 * ‖A z - q z‖ ^ 2 + 2 * ‖A z‖ ^ 2) :=
        integral_mono (h.memLp.integrable_norm_pow (by norm_num)).integrableOn
          hsum.integrableOn hpt
    _ = 2 * (∫ z in S, ‖A z - q z‖ ^ 2) + 2 * ∫ z in S, ‖A z‖ ^ 2 := by
        rw [integral_add (hD2.const_mul 2).integrableOn (hA2.const_mul 2).integrableOn,
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (32 * π * R ^ 3 * L ^ 2 / √a) + 2 * (ε ^ 2 * (4 * R ^ 2)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (mul_le_mul_of_nonneg_left hAS (by norm_num))
        exact (setIntegral_le_integral hD2 (Eventually.of_forall fun _ => by positivity)).trans
          (integral_norm_sq_bukhgeimMoment_sub_le h hR ha)
    _ = 8 * R ^ 2 * ε ^ 2 + 64 * π * R ^ 3 * L ^ 2 / √a := by ring

/-! ### The complex-plane form and the CGO pairing -/

/-- `q : ℂ → ℂ` read on `ℝ²`. -/
def toR2 (q : ℂ → ℂ) : ℝ × ℝ → ℂ := fun p => q (Complex.measurableEquivRealProd.symm p)

theorem toR2_apply (q : ℂ → ℂ) (x y : ℝ) : toR2 q (x, y) = q (x + y * I) := by
  simp only [toR2, Complex.measurableEquivRealProd_symm_apply]
  congr 1; apply Complex.ext <;> simp

/-- A Lipschitz function supported in `D_ρ` is in the Lipschitz box class on `[-ρ, ρ]²`. -/
theorem isLipBox_toR2 {q : ℂ → ℂ} {C : ℝ≥0} (hq : LipschitzWith C q) {ρ : ℝ}
    (hs : tsupport q ⊆ disc ρ) : IsLipBox ρ C (toR2 q) where
  lip_fst x x' y := by
    rw [toR2_apply, toR2_apply, ← dist_eq_norm]
    refine (hq.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [dist_eq_norm, show (x' : ℂ) + y * I - (x + y * I) = ((x' - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  lip_snd x y y' := by
    rw [toR2_apply, toR2_apply, ← dist_eq_norm]
    refine (hq.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [dist_eq_norm, show (x : ℂ) + y' * I - (x + y * I) = ((y' - y : ℝ) : ℂ) * I by
      push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  supp x y hne := by
    rw [toR2_apply] at hne
    have hm : (x : ℂ) + y * I ∈ disc ρ := hs (subset_tsupport _ hne)
    rw [disc, Metric.mem_ball, dist_zero_right] at hm
    have h1 := Complex.abs_re_le_norm ((x : ℂ) + y * I)
    have h2 := Complex.abs_im_le_norm ((x : ℂ) + y * I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im] at h1 h2
    constructor <;> [skip; skip] <;> norm_num at h1 h2 <;> linarith

theorem bukhgeimMoment_toR2 (q : ℂ → ℂ) {τ : ℝ} (p : ℝ × ℝ) :
    bukhgeimMoment (toR2 q) (2 * τ / π) p =
      ∫ ζ, q ζ * bukhgeimPhase (Complex.measurableEquivRealProd.symm p) τ ζ := by
  have h := bukhgeimMoment_eq_integral q (2 * τ / π) p
  rw [show π * (2 * τ / π) / 2 = τ by field_simp] at h
  exact h

theorem integral_norm_sq_toR2 (q : ℂ → ℂ) : ∫ p, ‖toR2 q p‖ ^ 2 = ∫ ζ, ‖q ζ‖ ^ 2 :=
  (Complex.volume_preserving_equiv_real_prod).symm.integral_comp'
    (fun ζ => ‖q ζ‖ ^ 2)

/-- **Quantitative Bukhgeim inequality (complex form).** For `q` `C`-Lipschitz with support in
`D_ρ` and `τ > 0`: if the scaled Bukhgeim moments `(2τ/π) ∫ q e^{2iτψ_{z₀}}` are at most `ε`
at every centre `z₀` of the square `[-ρ, ρ]²`, then
`‖q‖²_{L²} ≤ 8 ρ² ε² + 64 π ρ³ C² / √(2τ/π)`. -/
theorem integral_norm_sq_le_of_phase_moment_le {q : ℂ → ℂ} {C : ℝ≥0} (hq : LipschitzWith C q)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : tsupport q ⊆ disc ρ) {τ ε : ℝ} (hτ : 0 < τ)
    (hε : ∀ z₀ : ℂ, |z₀.re| ≤ ρ → |z₀.im| ≤ ρ →
      ‖((2 * τ / π : ℝ) : ℂ) * ∫ ζ, q ζ * bukhgeimPhase z₀ τ ζ‖ ≤ ε) :
    ∫ ζ, ‖q ζ‖ ^ 2 ≤ 8 * ρ ^ 2 * ε ^ 2 + 64 * π * ρ ^ 3 * (C : ℝ) ^ 2 / √(2 * τ / π) := by
  rw [← integral_norm_sq_toR2]
  refine integral_norm_sq_le_of_moment_le (isLipBox_toR2 hq hs) hρ (by positivity)
    fun p h1 h2 => ?_
  rw [bukhgeimMoment_toR2]
  refine hε _ ?_ ?_ <;> simpa [Complex.measurableEquivRealProd_symm_apply]

/-- **Quantitative Bukhgeim inequality for CGO pairings.** Let `V₁, V₂ ∈ Lip_c(D_ρ)` with the
CGO data of `exists_pairing_sub_moment_le`. There are `D, T, K ≥ 0` such that for every `τ ≥ T`
and `η`: if at every centre `z₀ ∈ [-ρ, ρ]²` some pair of Bukhgeim CGO solutions
`u₁ = e^{τ(z-z₀)²}(1 + r₁)`, `u₂ = conj(e^{-τ(z-z₀)²}(1 + r₂))` has `|∫ (V₁ - V₂) u₁ u₂| ≤ η`, then
`‖V₁ - V₂‖²_{L²} ≤ 8 ρ² ((2τ/π)(η + D τ^{-12/11}))² + K / √τ`.
With `η` the noisy-orthogonality bound this is the pointwise-in-`τ` inequality behind the
logarithmic stability estimate. -/
theorem exists_integral_norm_sq_le_of_pairing {ρ : ℝ} {V₁ V₂ : ℂ → ℂ} (hρ : 0 < ρ)
    (h₁ : IsLipc ρ V₁) (h₂ : IsLipc ρ V₂)
    (hV₁ : Measurable V₁) {M₁ : ℝ≥0} (hM₁ : ∀ z, ‖V₁ z‖ ≤ M₁)
    (hW : Measurable (fun z => conj (V₂ z))) {M₂ : ℝ≥0} (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M₂) :
    ∃ D T K : ℝ, 0 ≤ D ∧ 1 ≤ T ∧ 0 ≤ K ∧ ∀ τ : ℝ, T ≤ τ → ∀ η : ℝ,
      (∀ z₀ : ℂ, |z₀.re| ≤ ρ → |z₀.im| ≤ ρ → ∃ r₁ r₂ : Lp ℂ 2 (μD ρ),
        r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) ∧
        r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) ∧
        ‖∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ‖
          ≤ η) →
      ∫ z, ‖V₁ z - V₂ z‖ ^ 2 ≤
        8 * ρ ^ 2 * (2 * τ / π * (η + D * τ ^ (-(12 / 11 : ℝ)))) ^ 2 + K / √τ := by
  obtain ⟨D, T, hD, hT, hP⟩ := exists_pairing_sub_moment_le hρ h₁ h₂ hV₁ hM₁ hW hM₂
  have hqc : IsLipc ρ (fun z => V₁ z - V₂ z) := isLipc_sub h₁ h₂
  obtain ⟨C, hC⟩ := hqc.lipschitz
  have hs2 : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  refine ⟨D, T, 64 * π * ρ ^ 3 * (C : ℝ) ^ 2 / √(2 / π), hD, hT, by positivity,
    fun τ hτ η hη => ?_⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos (hT.trans hτ)
  have key := integral_norm_sq_le_of_phase_moment_le hC hρ.le hqc.tsupport_subset hτ0
    (ε := 2 * τ / π * (η + D * τ ^ (-(12 / 11 : ℝ)))) fun z₀ h1 h2 => by
      obtain ⟨r₁, r₂, hr₁, hr₂, hpair⟩ := hη z₀ h1 h2
      have hd := hP τ (by rw [abs_of_pos hτ0]; exact hτ) z₀ r₁ r₂ hr₁ hr₂
      rw [abs_of_pos hτ0] at hd
      set m := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z ∂μD ρ with hm
      set pr := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z)))
        ∂μD ρ with hpr
      have hm' : ‖m‖ ≤ η + D * τ ^ (-(12 / 11 : ℝ)) := by
        have : ‖m‖ ≤ ‖pr‖ + ‖pr - m‖ := by
          calc ‖m‖ = ‖pr - (pr - m)‖ := by rw [sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hzero : ∀ z ∉ disc ρ, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z = 0 := by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (f := fun z => V₁ z - V₂ z)
          fun h => hz (hqc.tsupport_subset h), zero_mul]
      rw [hm, integral_disc_eq_integral hzero] at hm'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
  refine key.trans (le_of_eq ?_)
  rw [show 2 * τ / π = 2 / π * τ by ring, Real.sqrt_mul (by positivity), div_div]

end MathlibExt.Analysis.Scattering.BukhgeimQuantitativeStationaryPhase2D
