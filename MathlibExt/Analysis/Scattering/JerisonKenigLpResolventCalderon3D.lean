/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Gamma
public import MathlibExt.Analysis.PDE.HeatKernel
public import MathlibExt.Analysis.PDE.HeatSmoothing
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The scale-invariant `L^{6/5} → L^6` frame for `L^{3/2}` potentials in 3D (AH85, rung 1)

Jerison–Kenig and Kenig–Ruiz–Sogge solve the complex geometrical optics equation
`ψ = G_ζ (q (1 + ψ))` for an unbounded potential `q ∈ L^{3/2}(ℝ³)` using a resolvent `G_ζ` that is
bounded `L^{6/5} → L^6` uniformly in `ζ`. The exponents are forced by scaling:
`(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`, so multiplication by `q ∈ L^{3/2}` maps `L^6` to `L^{6/5}`, and the
resolvent maps it back. Nothing gains a power of `|ζ|`, so the equation is solved by smallness,
after splitting `q` into an `L^{3/2}`-small part and a bounded part.

This file proves that operator-theoretic frame on `ℝ³` with no hypotheses on any particular
resolvent: every statement holds for an arbitrary bounded operator `G : L^{6/5} → L^6`. The
uniform bound for the Faddeev resolvent itself is a later rung.

## Main results

* `holderTriple_threeHalves_six`: `(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`.
* `mulPot q : L^6 →L L^{6/5}`, multiplication by `q ∈ L^{3/2}`, with `‖mulPot q‖ ≤ ‖q‖`.
* `cgoOp G q = G ∘ mulPot q : L^6 →L L^6`, with `‖cgoOp G q‖ ≤ ‖G‖ ‖q‖`.
* **`existsUnique_cgo_fixed`**: if `‖G‖ ‖q‖ < 1`, then for every `f ∈ L^6` there is exactly one
  `u ∈ L^6` with `u = f + G (q u)`, and `‖u‖ ≤ ‖f‖ / (1 - ‖G‖ ‖q‖)`.
* **`exists_split_small_bounded`**: every `q ∈ L^p` (`1 ≤ p`) is `q₁ + q₂` with `‖q₁‖_p ≤ ε`
  and `q₂` essentially bounded.
* **`exists_split_cgo`**: for `q ∈ L^{3/2}` and any `G`, the split can be chosen so that the small
  part is in the contraction regime `‖G‖ ‖q₁‖ ≤ 1/2`, whatever the size of `‖G‖`.

## Rung 3a: the explicit Faddeev kernel and its pointwise bound

For `ζ = τ (e₁ - i e₂)` the Faddeev resolvent of `Δ + 2ζ·∇` has, numerically, the closed form
`G(x) = e^{i τ x₂} g(x)` with real profile
`g = (4π)⁻¹ (A - 2·1_{x₁>0} e^{-τ x₁} / |x|)`, where `r = |(x₂, x₃)|` and
`A = (2π)⁻¹ ∫₀^{2π} (x₁ cos(τ r cos θ) + r cos θ sin(τ r cos θ)) / (x₁² + r² cos² θ) dθ`.
This section **defines** that kernel (`faddeevKernel3D`) and proves, with no hypotheses beyond
`τ ≥ 0` and `x₁ ≠ 0`, the scale-invariant bound

* **`norm_faddeevKernel3D_le`**: `‖G(x)‖ ≤ 8 / (π |x|)`, uniformly in `τ`;
* `faddeevProfile_axis`: on the negative `x₁`-axis `|g(x)| |x| = 1/(4π)`, the numerically sharp
  constant, so the order `1/|x|` cannot be improved.

The proof splits the angle at `π/3`; on `[π/3, π/2]` the oscillating term is handled by an Abel
summation against the bounded sine integral (`abs_sineIntegral_le : |Si y| ≤ 4`).
That this kernel is a fundamental solution of `Δ_ζ`, and equals `𝓕⁻¹[1/habSym]`, is **not**
proved here (rungs 3b and 3c): it is cross-checked against the Fourier integral numerically only.

## Rung 2 (started): the Newton kernel by heat subordination

Rung 2 (the `L^{6/5} → L^6` bound for convolution with `1/|x|`) goes through the Sobolev
inequality, which needs the Newton potential `u = f ∗ 1/(4π|x|)` with `-Δu = f`. That is built
from the heat kernel `MathlibExt.Analysis.PDE.HeatKernel.heatKernel`:

* `integral_heatKernel_R3`: `∫₀^∞ heatKernel t x dt = 1/(4π|x|)` for `x ≠ 0`.

## Rung 2, step 1b: the Newton identity on `ℝ³`

With `Φ = newtonKernel3D = 1/(4π|x|)` and `ψ ∈ C_c²(ℝ³)`:

* `laplacian_conv`: `Δ(g ⋆ ψ) = g ⋆ Δψ` for locally integrable `g` (any `ℝⁿ`).
* `hasDerivAt_heatConvolution_time`: `∂ₜ (K_t ⋆ ψ)(x) = (K_t ⋆ Δψ)(x)` for `t > 0`, from the heat
  equation of `MathlibExt.Analysis.PDE.HeatSmoothing` and `laplacian_conv`.
* `tendsto_heatConvolution_zero`, `tendsto_heatConvolution_atTop`: `K_t ⋆ ψ → ψ` as `t → 0⁺`
  (scaling + dominated convergence) and `→ 0` as `t → ∞`.
* **`integral_laplacian_mul_newton`**: `∫ Δψ(y) / (4π|x - y|) dy = -ψ(x)` for every `x`
  (Fubini against `integral_heatKernel_R3`, then the fundamental theorem of calculus on `(0, ∞)`).
* `locallyIntegrable_newtonKernel3D`, `contDiff_newtonPotential3D`, and
  **`laplacian_newtonPotential3D`**: `Δ(Φ ⋆ ψ) = -ψ` pointwise.

## Rung 2, steps S2-S3: the `L^{6/5} → L⁶` bound on smooth data

* `integral_gradSq_mul`: `∫ |∇(χu)|² = -∫ χ² u Δu + ∫ u² |∇χ|²` (`χ ∈ C_c²`, `u ∈ C²`).
* `cutoff R = χ(·/R)`, with `|∇χ_R| ≤ D/R` and `∇χ_R = 0` on `B(0, R)`.
* `abs_newtonPotential3D_le`: `|Φ ⋆ ψ|(x) ≤ ‖ψ‖₁/(2π|x|)` for `|x| ≥ 2ρ`, `supp ψ ⊆ B̄(0, ρ)`;
  hence `integral_sq_mul_gradSq_cutoff_le`: the cutoff error is `O(1/R)`.
* `toReal_eLpNorm_cutoff_mul_le`: Mathlib's Gagliardo–Nirenberg–Sobolev inequality
  (`gnsConst`), the energy identity and Hölder give `‖χ_R u‖₆ ≤ S²‖ψ‖_{6/5} + S √(K/R)`.
* **`eLpNorm_newtonPotential3D_le`**: `‖Φ ⋆ ψ‖_{L⁶} ≤ S² ‖ψ‖_{L^{6/5}}` for `ψ ∈ C_c²(ℝ³)`
  (Fatou as `R → ∞`). Extension to all of `L^{6/5}` (density) is the next step.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal
open scoped NNReal

namespace MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The scale-invariant Hölder triple of the problem: `(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`. -/
instance holderTriple_threeHalves_six : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) := by
  refine ⟨?_⟩
  have h1 : ((3 : ℝ≥0∞) / 2)⁻¹ = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h2 : (6 : ℝ≥0∞)⁻¹ = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h3 : ((6 : ℝ≥0∞) / 5)⁻¹ = ((5 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [h1, h2, h3, ← ENNReal.coe_add]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

instance fact_one_le_threeHalves : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

instance fact_one_le_six : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

instance fact_one_le_sixFifths : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

/-- `L^{3/2}(ℝ³)`, the scale-invariant class of potentials. -/
abbrev L32 := Lp ℂ (3 / 2) (volume : Measure R3)
/-- `L^6(ℝ³)`, where the CGO remainder lives. -/
abbrev L6 := Lp ℂ 6 (volume : Measure R3)
/-- `L^{6/5}(ℝ³)`, the dual source space. -/
abbrev L65 := Lp ℂ (6 / 5) (volume : Measure R3)

/-- Multiplication by a potential `q ∈ L^{3/2}`, as a bounded operator `L^6 → L^{6/5}`. -/
def mulPot (q : L32) : L6 →L[ℂ] L65 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6 (6 / 5) q

theorem mulPot_apply_ae (q : L32) (u : L6) :
    (mulPot q u : R3 → ℂ) =ᵐ[volume] fun x => q x * u x := by
  simpa [mulPot] using (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (6 / 5 : ℝ≥0∞)) q u

theorem norm_mulPot_le (q : L32) : ‖mulPot q‖ ≤ ‖q‖ := by
  have hB := (ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le (μ := (volume : Measure R3))
    (p := 3 / 2) (q := 6) (r := 6 / 5)
  have h := ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6
    (6 / 5)).le_opNorm q
  calc ‖mulPot q‖ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6
        (6 / 5)‖ * ‖q‖ := h
    _ ≤ 1 * ‖q‖ := by
        gcongr
        exact hB.trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    _ = ‖q‖ := one_mul _

/-- The CGO operator `u ↦ G (q u)` on `L^6`, for a resolvent `G : L^{6/5} → L^6`. -/
def cgoOp (G : L65 →L[ℂ] L6) (q : L32) : L6 →L[ℂ] L6 := G.comp (mulPot q)

theorem norm_cgoOp_le (G : L65 →L[ℂ] L6) (q : L32) : ‖cgoOp G q‖ ≤ ‖G‖ * ‖q‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_mulPot_le q) (norm_nonneg _))

/-- A fixed point of `u = f + T u` for a contraction `T` on a Banach space obeys the Neumann
bound. Used for the existence/uniqueness theorem below. -/
theorem norm_le_of_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {a : ℝ} (hTa : ‖T‖ ≤ a) (ha : a < 1) {f u : E} (hu : u = f + T u) :
    ‖u‖ ≤ ‖f‖ / (1 - a) := by
  have h1 : ‖u‖ ≤ ‖f‖ + a * ‖u‖ := by
    calc ‖u‖ = ‖f + T u‖ := by rw [← hu]
      _ ≤ ‖f‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖T‖ * ‖u‖ := by gcongr; exact T.le_opNorm u
      _ ≤ ‖f‖ + a * ‖u‖ := by gcongr
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Neumann solvability in the scale-invariant frame.** If `‖G‖ ‖q‖ < 1`, the CGO equation
`u = f + G (q u)` has exactly one solution `u ∈ L^6` for every `f ∈ L^6`, and
`‖u‖ ≤ ‖f‖ / (1 - ‖G‖ ‖q‖)`. -/
theorem existsUnique_cgo_fixed (G : L65 →L[ℂ] L6) (q : L32) (hsmall : ‖G‖ * ‖q‖ < 1)
    (f : L6) :
    ∃! u : L6, u = f + G (mulPot q u) ∧ ‖u‖ ≤ ‖f‖ / (1 - ‖G‖ * ‖q‖) := by
  set T := cgoOp G q with hT
  have hTn : ‖T‖ < 1 := (norm_cgoOp_le G q).trans_lt hsmall
  let U : (L6 →L[ℂ] L6)ˣ := Units.oneSub T hTn
  have hU : (U : L6 →L[ℂ] L6) = 1 - T := rfl
  set u : L6 := (↑U⁻¹ : L6 →L[ℂ] L6) f with hu
  have hfix : u = f + T u := by
    have h1 : (1 - T) u = f := by
      rw [← hU, hu]
      change ((U : L6 →L[ℂ] L6) * ↑U⁻¹) f = f
      rw [Units.mul_inv]
      rfl
    have h2 : (1 - T) u = u - T u := rfl
    rw [h2] at h1
    rw [← h1]
    abel
  refine ⟨u, ⟨hfix, norm_le_of_eq_add T (norm_cgoOp_le G q) hsmall hfix⟩, ?_⟩
  rintro v ⟨hv, -⟩
  have hv' : v = f + T v := hv
  have hd : v - u = T (v - u) := by
    rw [map_sub]
    calc v - u = (f + T v) - (f + T u) := by rw [← hv', ← hfix]
      _ = T v - T u := by abel
  have hz := norm_le_of_eq_add T (le_refl _) hTn (f := 0) (u := v - u) (by rw [zero_add]; exact hd)
  rw [norm_zero, zero_div] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- **Splitting an `L^p` potential.** Every `q ∈ L^p` is the sum of a part of
`L^p`-norm at most `ε` (the large values of `q`) and an essentially bounded part. -/
theorem exists_split_small_bounded {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℂ p (volume : Measure R3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₁ q₂ : Lp ℂ p (volume : Measure R3), ∃ M : ℝ, q = q₁ + q₂ ∧ ‖q₁‖ ≤ ε ∧
      ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M := by
  have hq : MemLp q p volume := Lp.memLp q
  obtain ⟨M, hM0, hM⟩ := hq.eLpNorm_indicator_norm_ge_pos_le (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε)
  set S : Set R3 := {x | M ≤ ‖q x‖₊}
  have hS : NullMeasurableSet S volume :=
    nullMeasurableSet_le aemeasurable_const
      (Lp.aestronglyMeasurable q).nnNorm.aemeasurable.coe_nnreal_real
  have hm₁ : MemLp (S.indicator q) p volume :=
    hq.of_le ((Lp.aestronglyMeasurable q).indicator₀ hS)
      (Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
  have hm₂ : MemLp (Sᶜ.indicator q) p volume :=
    hq.of_le ((Lp.aestronglyMeasurable q).indicator₀ hS.compl)
      (Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
  refine ⟨hm₁.toLp _, hm₂.toLp _, M, ?_, ?_, ?_⟩
  · rw [← MemLp.toLp_add]
    conv_lhs => rw [← Lp.toLp_coeFn q hq]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => by
      simp [Set.indicator_self_add_compl_apply]
  · rw [Lp.norm_toLp]
    have hfin : eLpNorm (S.indicator q) p volume ≠ ∞ := hm₁.eLpNorm_ne_top
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ENNReal.ofReal_toReal hfin]
    exact hM
  · filter_upwards [hm₂.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS), norm_zero]
      exact hM0.le
    · rw [Set.indicator_of_mem (Set.mem_compl hxS)]
      simp only [S, Set.mem_ofPred_eq, not_le] at hxS
      exact (by simpa using hxS.le)

/-- **The scale-invariant split.** For `q ∈ L^{3/2}` and *any* resolvent `G : L^{6/5} → L^6`
(however large its norm), `q = q₁ + q₂` with `q₁` in the contraction regime
`‖G‖ ‖q₁‖ ≤ 1/2` and `q₂` essentially bounded. The bounded part is what the decaying (non
scale-invariant) estimates of later rungs handle. -/
theorem exists_split_cgo (G : L65 →L[ℂ] L6) (q : L32) :
    ∃ q₁ q₂ : L32, ∃ M : ℝ, q = q₁ + q₂ ∧ ‖G‖ * ‖q₁‖ ≤ 1 / 2 ∧
      ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M := by
  have hε : (0 : ℝ) < 1 / (2 * (‖G‖ + 1)) := by positivity
  obtain ⟨q₁, q₂, M, hq, h₁, h₂⟩ :=
    exists_split_small_bounded (p := 3 / 2) q hε
  refine ⟨q₁, q₂, M, hq, ?_, h₂⟩
  have hG : 0 ≤ ‖G‖ := norm_nonneg _
  calc ‖G‖ * ‖q₁‖ ≤ ‖G‖ * (1 / (2 * (‖G‖ + 1))) := by gcongr
    _ ≤ (‖G‖ + 1) * (1 / (2 * (‖G‖ + 1))) := by gcongr; linarith
    _ = 1 / 2 := by field_simp

/-- **Small `L^{3/2}` potentials need no decay.** If `‖G‖ ‖q‖ ≤ 1/2`, the CGO equation has a
unique solution for every source, with `‖u‖ ≤ 2 ‖f‖`: the bound does not depend on `ζ` beyond
`‖G_ζ‖`, so a `ζ`-uniform resolvent bound gives a `ζ`-uniform solution. -/
theorem existsUnique_cgo_of_half (G : L65 →L[ℂ] L6) (q : L32) (hsmall : ‖G‖ * ‖q‖ ≤ 1 / 2)
    (f : L6) :
    ∃! u : L6, u = f + G (mulPot q u) ∧ ‖u‖ ≤ 2 * ‖f‖ := by
  obtain ⟨u, ⟨hu, hb⟩, huniq⟩ := existsUnique_cgo_fixed G q (by linarith) f
  have h2 : ‖f‖ / (1 - ‖G‖ * ‖q‖) ≤ 2 * ‖f‖ := by
    rw [div_le_iff₀ (by linarith)]
    have := norm_nonneg f
    nlinarith
  refine ⟨u, ⟨hu, hb.trans h2⟩, fun v ⟨hv, _⟩ => ?_⟩
  have hvb := norm_le_of_eq_add (cgoOp G q) (norm_cgoOp_le G q) (by linarith) (f := f) (u := v) hv
  exact (huniq v ⟨hv, hvb⟩)


section KernelBound

open Real intervalIntegral Set


/-- The sine integral `Si y = ∫₀^y sinc`. -/
noncomputable def sineIntegral (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, sinc u

theorem hasDerivAt_sineIntegral (y : ℝ) : HasDerivAt sineIntegral (sinc y) y :=
  (continuous_sinc.integral_hasStrictDerivAt 0 y).hasDerivAt

theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx]; field_simp

/-- Abel/second-mean-value bound: if `h` has a primitive bounded by `M`, then
`|∫ h ψ| ≤ M (|ψ a| + |ψ b| + ∫ |ψ'|)`. -/
theorem abs_integral_mul_le_of_primitive {a b M : ℝ} {h S ψ ψ' : ℝ → ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (h x) x) (hψ : ∀ x ∈ uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hh : IntervalIntegrable h volume a b) (hψ' : IntervalIntegrable ψ' volume a b)
    (hM : ∀ x ∈ uIcc a b, |S x| ≤ M) :
    |∫ x in a..b, h x * ψ x| ≤ M * (|ψ a| + |ψ b| + ∫ x in a..b, |ψ' x|) := by
  have hparts := integral_mul_deriv_eq_deriv_mul hψ hS hψ' hh
  have e : (∫ x in a..b, h x * ψ x) = ∫ x in a..b, ψ x * h x := by simp_rw [mul_comm]
  rw [e, hparts]
  have hSc : ContinuousOn S (uIcc a b) := fun x hx => (hS x hx).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a left_mem_uIcc)
  have h1 : |ψ b * S b| ≤ M * |ψ b| := by
    rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM b right_mem_uIcc) (abs_nonneg _)
  have h2 : |ψ a * S a| ≤ M * |ψ a| := by
    rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM a left_mem_uIcc) (abs_nonneg _)
  have hint : IntervalIntegrable (fun x => ψ' x * S x) volume a b := hψ'.mul_continuousOn hSc
  have h3 : |∫ x in a..b, ψ' x * S x| ≤ M * ∫ x in a..b, |ψ' x| := by
    calc |∫ x in a..b, ψ' x * S x| ≤ ∫ x in a..b, |ψ' x * S x| :=
          abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, M * |ψ' x| := by
          apply integral_mono_on hab hint.abs (hψ'.abs.const_mul M)
          intro x hx
          rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM x (Icc_subset_uIcc hx)) (abs_nonneg _)
      _ = M * ∫ x in a..b, |ψ' x| := integral_const_mul _ _
  calc |ψ b * S b - ψ a * S a - ∫ x in a..b, ψ' x * S x|
      ≤ |ψ b * S b| + |ψ a * S a| + |∫ x in a..b, ψ' x * S x| := by
        have := abs_sub (ψ b * S b - ψ a * S a) (∫ x in a..b, ψ' x * S x)
        have := abs_sub (ψ b * S b) (ψ a * S a)
        linarith
    _ ≤ M * |ψ b| + M * |ψ a| + M * ∫ x in a..b, |ψ' x| := by linarith
    _ = M * (|ψ a| + |ψ b| + ∫ x in a..b, |ψ' x|) := by ring

theorem abs_sineIntegral_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) : |sineIntegral y| ≤ 4 := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have := norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := 1) (f := sinc)
      (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one x)
    rw [Real.norm_eq_abs] at this
    unfold sineIntegral
    calc _ ≤ 1 * |y - 0| := this
      _ ≤ 4 := by rw [sub_zero, abs_of_nonneg hy]; linarith
  · have hsplit : sineIntegral y = (∫ u in (0 : ℝ)..1, sinc u) + ∫ u in (1 : ℝ)..y, sinc u :=
      (integral_add_adjacent_intervals (continuous_sinc.intervalIntegrable _ _)
        (continuous_sinc.intervalIntegrable _ _)).symm
    have hA : |∫ u in (0 : ℝ)..1, sinc u| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1) (f := sinc)
        (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one x)
      rw [Real.norm_eq_abs] at this; simpa using this
    have hpos : ∀ x ∈ uIcc (1 : ℝ) y, 0 < x := fun x hx => by
      rw [uIcc_of_le hy1.le] at hx; linarith [hx.1]
    have hcongr : (∫ u in (1 : ℝ)..y, sinc u) = ∫ u in (1 : ℝ)..y, sin u * u⁻¹ := by
      apply integral_congr
      intro x hx
      simp only
      rw [sinc_of_ne_zero (hpos x hx).ne', div_eq_mul_inv]
    have hB := abs_integral_mul_le_of_primitive (a := 1) (b := y) (M := 1) (h := sin)
      (S := fun x => -cos x) (ψ := fun x => x⁻¹) (ψ' := fun x => -(x ^ 2)⁻¹) hy1.le
      (fun x _ => by
        have := (hasDerivAt_cos x).neg
        simp only [neg_neg] at this
        exact this)
      (fun x hx => hasDerivAt_inv (hpos x hx).ne')
      (continuous_sin.intervalIntegrable 1 y)
      ((ContinuousOn.inv₀ (continuousOn_pow 2)
        (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).neg.intervalIntegrable)
      (fun x _ => by simpa using abs_cos_le_one x)
    have hI : (∫ x in (1 : ℝ)..y, |-(x ^ 2)⁻¹|) = 1 - y⁻¹ := by
      have : (∫ x in (1 : ℝ)..y, |-(x ^ 2)⁻¹|) = ∫ x in (1 : ℝ)..y, (x ^ 2)⁻¹ := by
        apply integral_congr; intro x hx
        simp only [abs_neg]; exact abs_of_pos (by have := hpos x hx; positivity)
      rw [this, integral_eq_sub_of_hasDerivAt (f := fun x => -x⁻¹)]
      · simp; ring
      · intro x hx
        have := (hasDerivAt_inv (hpos x hx).ne').neg
        simp only [neg_neg] at this
        exact this
      · exact (ContinuousOn.inv₀ (continuousOn_pow 2)
          (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).intervalIntegrable
    rw [hI] at hB
    have hy0 : 0 < y⁻¹ := inv_pos.mpr (by linarith)
    have hyl : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1.le
    rw [hsplit, hcongr]
    have : |∫ u in (1 : ℝ)..y, sin u * u⁻¹| ≤ 3 := by
      refine hB.trans ?_
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1⁻¹), abs_of_pos hy0]; simp; linarith
    calc _ ≤ |∫ u in (0 : ℝ)..1, sinc u| + |∫ u in (1 : ℝ)..y, sin u * u⁻¹| := abs_add_le _ _
      _ ≤ 4 := by linarith

theorem sineIntegral_neg (y : ℝ) : sineIntegral (-y) = -sineIntegral y := by
  unfold sineIntegral
  have : (∫ u in (0 : ℝ)..(-y), sinc u) = ∫ u in (0 : ℝ)..(-y), sinc (-u) := by
    simp_rw [sinc_neg]
  rw [this, integral_comp_neg, neg_neg, neg_zero, integral_symm]

theorem abs_sineIntegral_le (y : ℝ) : |sineIntegral y| ≤ 4 := by
  rcases le_or_gt 0 y with hy | hy
  · exact abs_sineIntegral_le_of_nonneg hy
  · have := abs_sineIntegral_le_of_nonneg (y := -y) (by linarith)
    rwa [sineIntegral_neg, abs_neg] at this


/-- Even functions of `cos θ`: the integral over a period is four times the quarter period. -/
theorem integral_comp_cos_two_pi {F : ℝ → ℝ} (hF : Continuous F) (heven : ∀ c, F (-c) = F c) :
    (∫ θ in (0 : ℝ)..2 * π, F (cos θ)) = 4 * ∫ θ in (0 : ℝ)..π / 2, F (cos θ) := by
  have hc : Continuous fun θ => F (cos θ) := hF.comp continuous_cos
  have h1 : (∫ θ in (0 : ℝ)..2 * π, F (cos θ)) =
      (∫ θ in (0 : ℝ)..π, F (cos θ)) + ∫ θ in π..2 * π, F (cos θ) :=
    (integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h2 : (∫ θ in π..2 * π, F (cos θ)) = ∫ θ in (0 : ℝ)..π, F (cos θ) := by
    have := integral_comp_sub_left (fun θ => F (cos θ)) (2 * π) (a := 0) (b := π)
    simp only [cos_two_pi_sub, sub_zero] at this
    rw [this]; congr 1; ring
  have h3 : (∫ θ in (0 : ℝ)..π, F (cos θ)) =
      (∫ θ in (0 : ℝ)..π / 2, F (cos θ)) + ∫ θ in π / 2..π, F (cos θ) :=
    (integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h4 : (∫ θ in π / 2..π, F (cos θ)) = ∫ θ in (0 : ℝ)..π / 2, F (cos θ) := by
    have := integral_comp_sub_left (fun θ => F (cos θ)) π (a := 0) (b := π / 2)
    simp only [cos_pi_sub, heven, sub_zero] at this
    rw [this]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

theorem half_le_cos_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 3) : 1 / 2 ≤ cos θ := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h1

theorem half_le_sin_of_mem {θ : ℝ} (h0 : π / 3 ≤ θ) (h1 : θ ≤ π / 2) : 1 / 2 ≤ sin θ := by
  have : sin (π / 6) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 (by linarith [pi_pos])
  rwa [sin_pi_div_six] at this

theorem cos_nonneg_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : 0 ≤ cos θ :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1

/-- Integrand of the `sin`-part. -/
noncomputable def qf (α β θ : ℝ) : ℝ := cos θ * sin (β * cos θ) / (α ^ 2 + cos θ ^ 2)
/-- Weight in the Abel step. -/
noncomputable def qψ (α θ : ℝ) : ℝ := cos θ ^ 2 / ((α ^ 2 + cos θ ^ 2) * sin θ)
/-- Its derivative. -/
noncomputable def qψ' (α θ : ℝ) : ℝ := -(2 * cos θ * α ^ 2 / (α ^ 2 + cos θ ^ 2) ^ 2) -
    cos θ ^ 3 / ((α ^ 2 + cos θ ^ 2) * sin θ ^ 2)
/-- The oscillating factor, `-(d/dθ) Si(β cos θ)`. -/
noncomputable def qh (β θ : ℝ) : ℝ := β * sinc (β * cos θ) * sin θ

theorem den_pos (α θ : ℝ) (hα : α ≠ 0) : 0 < α ^ 2 + cos θ ^ 2 := by positivity

theorem continuous_qf (α β : ℝ) (hα : α ≠ 0) : Continuous (qf α β) := by
  unfold qf
  exact ((continuous_cos.mul (continuous_sin.comp (continuous_const.mul continuous_cos)))).div
    (continuous_const.add (continuous_cos.pow 2)) (fun θ => (den_pos α θ hα).ne')

theorem continuous_qh (β : ℝ) : Continuous (qh β) := by
  unfold qh
  exact (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_cos))).mul
    continuous_sin

/-- The `sin`-part over a quarter period: bounded uniformly in `α ≠ 0` and `β`. -/
theorem abs_integral_quarter_sin_le (α β : ℝ) (hα : α ≠ 0) :
    |∫ θ in (0 : ℝ)..π / 2, qf α β θ| ≤ 2 * (π / 3) + 16 := by
  have hden := fun θ => den_pos α θ hα
  have hfc := continuous_qf α β hα
  have hsplit : (∫ θ in (0 : ℝ)..π / 2, qf α β θ) =
      (∫ θ in (0 : ℝ)..π / 3, qf α β θ) + ∫ θ in π / 3..π / 2, qf α β θ :=
    (integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
  have hP1 : |∫ θ in (0 : ℝ)..π / 3, qf α β θ| ≤ 2 * (π / 3) := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := π / 3) (C := 2) (f := qf α β) (by
      intro θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hc := half_le_cos_of_mem hθ.1.le hθ.2
      rw [Real.norm_eq_abs]
      unfold qf
      rw [abs_div, abs_mul, abs_of_pos (hden θ), abs_of_pos (by linarith : 0 < cos θ)]
      rw [div_le_iff₀ (hden θ)]
      have := abs_sin_le_one (β * cos θ)
      nlinarith [sq_nonneg α])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < π / 3)] at this
    exact this
  have hab : π / 3 ≤ π / 2 := by linarith [pi_pos]
  have hmem : ∀ θ ∈ uIcc (π / 3) (π / 2), π / 3 ≤ θ ∧ θ ≤ π / 2 := fun θ hθ => by
    rw [uIcc_of_le hab] at hθ; exact hθ
  have hsin : ∀ θ ∈ uIcc (π / 3) (π / 2), 1 / 2 ≤ sin θ := fun θ hθ =>
    half_le_sin_of_mem (hmem θ hθ).1 (hmem θ hθ).2
  have hcos : ∀ θ ∈ uIcc (π / 3) (π / 2), 0 ≤ cos θ := fun θ hθ =>
    cos_nonneg_of_mem (by linarith [(hmem θ hθ).1, pi_pos]) (hmem θ hθ).2
  have hψd : ∀ θ ∈ uIcc (π / 3) (π / 2), HasDerivAt (qψ α) (qψ' α θ) θ := by
    intro θ hθ
    have hs : sin θ ≠ 0 := (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne'
    have hN : HasDerivAt (fun θ => cos θ ^ 2) (↑2 * cos θ ^ (2 - 1) * (-sin θ)) θ :=
      (hasDerivAt_cos θ).fun_pow 2
    have hD : HasDerivAt (fun θ => (α ^ 2 + cos θ ^ 2) * sin θ)
        ((↑2 * cos θ ^ (2 - 1) * (-sin θ)) * sin θ + (α ^ 2 + cos θ ^ 2) * cos θ) θ :=
      (hN.const_add (α ^ 2)).fun_mul (hasDerivAt_sin θ)
    have hq := hN.fun_div hD (mul_ne_zero (hden θ).ne' hs)
    unfold qψ
    convert hq using 1
    unfold qψ'
    have hd := (hden θ).ne'
    field_simp
    ring
  have hψ'c : ContinuousOn (qψ' α) (uIcc (π / 3) (π / 2)) := by
    unfold qψ'
    apply ContinuousOn.sub
    · exact (Continuous.continuousOn ((continuous_const.mul continuous_cos).mul continuous_const
        |>.div ((continuous_const.add (continuous_cos.pow 2)).pow 2)
          (fun θ => pow_ne_zero 2 (hden θ).ne'))).neg
    · apply ContinuousOn.div (continuous_cos.pow 3).continuousOn
        ((continuous_const.add (continuous_cos.pow 2)).mul (continuous_sin.pow 2)).continuousOn
      intro θ hθ
      exact mul_ne_zero (hden θ).ne' (pow_ne_zero 2 (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne')
  have hSd : ∀ θ ∈ uIcc (π / 3) (π / 2),
      HasDerivAt (fun θ => -sineIntegral (β * cos θ)) (qh β θ) θ := by
    intro θ _
    have := ((hasDerivAt_sineIntegral (β * cos θ)).comp θ ((hasDerivAt_cos θ).const_mul β)).neg
    convert this using 1
    all_goals first | (unfold qh; ring) | (funext t; simp [Function.comp_def])
  have hB := abs_integral_mul_le_of_primitive (M := 4) hab hSd hψd
    ((continuous_qh β).intervalIntegrable _ _)
    (hψ'c.intervalIntegrable) (fun θ _ => by rw [abs_neg]; exact abs_sineIntegral_le _)
  have heq : (∫ θ in π / 3..π / 2, qf α β θ) = ∫ θ in π / 3..π / 2, qh β θ * qψ α θ := by
    apply integral_congr
    intro θ hθ
    have hs : sin θ ≠ 0 := (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne'
    have hd := (hden θ).ne'
    unfold qf qh qψ
    dsimp only
    have key : β * sinc (β * cos θ) * sin θ * (cos θ ^ 2 / ((α ^ 2 + cos θ ^ 2) * sin θ)) =
        (β * cos θ * sinc (β * cos θ)) * cos θ / (α ^ 2 + cos θ ^ 2) := by
      field_simp
    rw [key, mul_sinc]; ring
  have hψa : |qψ α (π / 3)| ≤ 2 := by
    have hs := hsin (π / 3) left_mem_uIcc
    unfold qψ
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos (hden _) (by linarith))]
    nlinarith [sq_nonneg (cos (π / 3)), hden (π / 3), sq_nonneg α]
  have hψb : qψ α (π / 2) = 0 := by simp [qψ]
  have hψ'neg : ∀ θ ∈ uIcc (π / 3) (π / 2), qψ' α θ ≤ 0 := by
    intro θ hθ
    have hc := hcos θ hθ
    unfold qψ'
    have h1 : 0 ≤ 2 * cos θ * α ^ 2 / (α ^ 2 + cos θ ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ cos θ ^ 3 / ((α ^ 2 + cos θ ^ 2) * sin θ ^ 2) := by positivity
    linarith
  have hint : (∫ θ in π / 3..π / 2, |qψ' α θ|) = qψ α (π / 3) - qψ α (π / 2) := by
    have : (∫ θ in π / 3..π / 2, |qψ' α θ|) = ∫ θ in π / 3..π / 2, -qψ' α θ := by
      apply integral_congr; intro θ hθ; exact abs_of_nonpos (hψ'neg θ hθ)
    rw [this, intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivAt hψd hψ'c.intervalIntegrable]
    ring
  have hP2 : |∫ θ in π / 3..π / 2, qf α β θ| ≤ 16 := by
    rw [heq]
    refine hB.trans ?_
    rw [hint, hψb, abs_zero]
    have : qψ α (π / 3) ≤ 2 := (le_abs_self _).trans hψa
    nlinarith
  calc |∫ θ in (0 : ℝ)..π / 2, qf α β θ|
      ≤ |∫ θ in (0 : ℝ)..π / 3, qf α β θ| + |∫ θ in π / 3..π / 2, qf α β θ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 2 * (π / 3) + 16 := by linarith

/-- Integrand of the `cos`-part. -/
noncomputable def qc (α β θ : ℝ) : ℝ := α * cos (β * cos θ) / (α ^ 2 + cos θ ^ 2)

theorem continuous_qc (α β : ℝ) (hα : α ≠ 0) : Continuous (qc α β) := by
  unfold qc
  exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_cos))).div
    (continuous_const.add (continuous_cos.pow 2)) (fun θ => (den_pos α θ hα).ne')

/-- The `cos`-part over a quarter period: bounded uniformly in `α ≠ 0` and `β`. -/
theorem abs_integral_quarter_cos_le (α β : ℝ) (hα : α ≠ 0) :
    |∫ θ in (0 : ℝ)..π / 2, qc α β θ| ≤ π / 3 + π := by
  have hden := fun θ => den_pos α θ hα
  have hfc := continuous_qc α β hα
  have hsplit : (∫ θ in (0 : ℝ)..π / 2, qc α β θ) =
      (∫ θ in (0 : ℝ)..π / 3, qc α β θ) + ∫ θ in π / 3..π / 2, qc α β θ :=
    (integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
  have hpt : ∀ θ, |qc α β θ| ≤ |α| / (α ^ 2 + cos θ ^ 2) := by
    intro θ
    unfold qc
    rw [abs_div, abs_mul, abs_of_pos (hden θ)]
    gcongr
    calc |α| * |cos (β * cos θ)| ≤ |α| * 1 := by gcongr; exact abs_cos_le_one _
      _ = |α| := mul_one _
  have hP1 : |∫ θ in (0 : ℝ)..π / 3, qc α β θ| ≤ π / 3 := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := π / 3) (C := 1) (f := qc α β) (by
      intro θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hc := half_le_cos_of_mem hθ.1.le hθ.2
      rw [Real.norm_eq_abs]
      refine (hpt θ).trans ?_
      rw [div_le_one (hden θ)]
      have h1 : |α| ^ 2 = α ^ 2 := sq_abs α
      nlinarith [abs_nonneg α, sq_nonneg (|α| - 1 / 2)])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < π / 3), one_mul] at this
    exact this
  have hab : π / 3 ≤ π / 2 := by linarith [pi_pos]
  have hmem : ∀ θ ∈ Icc (π / 3) (π / 2), 1 / 2 ≤ sin θ := fun θ hθ =>
    half_le_sin_of_mem hθ.1 hθ.2
  have ha : 0 < |α| := abs_pos.mpr hα
  set g : ℝ → ℝ := fun θ => 2 * |α| * sin θ / (α ^ 2 + cos θ ^ 2) with hg
  have hgc : Continuous g := by
    rw [hg]
    exact ((continuous_const.mul continuous_sin)).div
      (continuous_const.add (continuous_cos.pow 2)) (fun θ => (hden θ).ne')
  have hFd : ∀ θ ∈ uIcc (π / 3) (π / 2),
      HasDerivAt (fun θ => -(2 * arctan (cos θ / |α|))) (g θ) θ := by
    intro θ _
    have h1 := (((hasDerivAt_cos θ).div_const |α|).arctan).const_mul 2 |>.neg
    convert h1 using 1
    rw [hg]
    have h2 : |α| ^ 2 = α ^ 2 := sq_abs α
    have h3 := (hden θ).ne'
    field_simp
    rw [h2]
  have hP2 : |∫ θ in π / 3..π / 2, qc α β θ| ≤ π := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (f := qc α β) (μ := volume) hab
    have hmono : (∫ θ in π / 3..π / 2, |qc α β θ|) ≤ ∫ θ in π / 3..π / 2, g θ := by
      apply intervalIntegral.integral_mono_on hab (hfc.abs.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
      intro θ hθ
      refine (hpt θ).trans ?_
      rw [hg]
      dsimp only
      rw [div_le_div_iff_of_pos_right (hden θ)]
      nlinarith [hmem θ hθ]
    have hval := integral_eq_sub_of_hasDerivAt hFd (hgc.intervalIntegrable _ _)
    rw [hval] at hmono
    simp only [cos_pi_div_two, zero_div, arctan_zero, mul_zero, neg_zero, zero_sub,
      neg_neg] at hmono
    have := arctan_lt_pi_div_two (cos (π / 3) / |α|)
    linarith
  calc |∫ θ in (0 : ℝ)..π / 2, qc α β θ|
      ≤ |∫ θ in (0 : ℝ)..π / 3, qc α β θ| + |∫ θ in π / 3..π / 2, qc α β θ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ π / 3 + π := by linarith

/-- The angular integrand of the averaged part `A` of the Faddeev profile. -/
noncomputable def avgIntegrand (τ x₁ r θ : ℝ) : ℝ :=
  (x₁ * cos (τ * r * cos θ) + r * cos θ * sin (τ * r * cos θ)) / (x₁ ^ 2 + r ^ 2 * cos θ ^ 2)

/-- `A(x₁, r) = (2π)⁻¹ ∫₀^{2π} avgIntegrand`. -/
noncomputable def faddeevAvg (τ x₁ r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ

theorem abs_faddeevAvg_le_of_le {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) (hr : r ≤ |x₁|) :
    |faddeevAvg τ x₁ r| ≤ 2 / |x₁| := by
  have hx1 : 0 < |x₁| := abs_pos.mpr hx
  have hpt : ∀ θ, ‖avgIntegrand τ x₁ r θ‖ ≤ 2 / |x₁| := by
    intro θ
    rw [Real.norm_eq_abs]
    unfold avgIntegrand
    have hd : x₁ ^ 2 ≤ x₁ ^ 2 + r ^ 2 * cos θ ^ 2 := by nlinarith [sq_nonneg (r * cos θ)]
    have hd0 : 0 < x₁ ^ 2 := by positivity
    rw [abs_div, abs_of_pos (show 0 < x₁ ^ 2 + r ^ 2 * cos θ ^ 2 by linarith),
      div_le_div_iff₀ (by linarith) hx1]
    have hn : |x₁ * cos (τ * r * cos θ) + r * cos θ * sin (τ * r * cos θ)| ≤ 2 * |x₁| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
      have := abs_cos_le_one (τ * r * cos θ)
      have := abs_cos_le_one θ
      have := abs_sin_le_one (τ * r * cos θ)
      have h1 : |x₁| * |cos (τ * r * cos θ)| ≤ |x₁| := by
        nlinarith [abs_nonneg (cos (τ * r * cos θ))]
      have hcs : |cos θ| * |sin (τ * r * cos θ)| ≤ 1 := by
        nlinarith [abs_nonneg (cos θ), abs_nonneg (sin (τ * r * cos θ))]
      have h2 : r * |cos θ| * |sin (τ * r * cos θ)| ≤ r := by
        calc r * |cos θ| * |sin (τ * r * cos θ)| = r * (|cos θ| * |sin (τ * r * cos θ)|) := by ring
          _ ≤ r * 1 := by gcongr
          _ = r := mul_one r
      linarith
    have hsq : |x₁| * |x₁| = x₁ ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have hI := norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 2 / |x₁|)
    (f := avgIntegrand τ x₁ r) (fun θ _ => hpt θ)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hI
  unfold faddeevAvg
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ|
      ≤ (2 * π)⁻¹ * (2 / |x₁| * (2 * π)) := by gcongr
    _ = 2 / |x₁| := by field_simp

theorem abs_faddeevAvg_le_of_lt {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr : |x₁| < r) :
    |faddeevAvg τ x₁ r| ≤ 15 / r := by
  have hr0 : 0 < r := (abs_nonneg x₁).trans_lt hr
  set α := x₁ / r with hαdef
  set β := τ * r with hβdef
  have hα : α ≠ 0 := div_ne_zero hx hr0.ne'
  set F : ℝ → ℝ := fun c => α * cos (β * c) / (α ^ 2 + c ^ 2) + c * sin (β * c) / (α ^ 2 + c ^ 2)
    with hF
  have hden : ∀ c : ℝ, 0 < α ^ 2 + c ^ 2 := fun c => by positivity
  have hFc : Continuous F := by
    rw [hF]
    exact ((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add (continuous_id.pow 2)) (fun c => (hden c).ne')).add
      ((continuous_id.mul (continuous_sin.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add (continuous_id.pow 2)) (fun c => (hden c).ne'))
  have hFe : ∀ c, F (-c) = F c := by
    intro c; rw [hF]; dsimp only
    rw [mul_neg, cos_neg, sin_neg, neg_sq]; ring
  have hpt : ∀ θ, avgIntegrand τ x₁ r θ = r⁻¹ * F (cos θ) := by
    intro θ
    unfold avgIntegrand
    rw [hF, hαdef, hβdef]
    dsimp only
    have := hden (cos θ)
    rw [hαdef] at this
    field_simp
  have hint : (∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ) =
      r⁻¹ * (4 * ((∫ θ in (0 : ℝ)..π / 2, qc α β θ) + ∫ θ in (0 : ℝ)..π / 2, qf α β θ)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_comp_cos_two_pi hFc hFe]
    congr 2
    rw [← intervalIntegral.integral_add ((continuous_qc α β hα).intervalIntegrable _ _)
      ((continuous_qf α β hα).intervalIntegrable _ _)]
    rfl
  have hq := abs_integral_quarter_cos_le α β hα
  have hs := abs_integral_quarter_sin_le α β hα
  unfold faddeevAvg
  rw [hint, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹),
    abs_of_pos (inv_pos.mpr hr0), abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hsum := (abs_add_le (∫ θ in (0 : ℝ)..π / 2, qc α β θ) (∫ θ in (0 : ℝ)..π / 2, qf α β θ))
  have hpi := pi_gt_three
  have hB : |(∫ θ in (0 : ℝ)..π / 2, qc α β θ) + ∫ θ in (0 : ℝ)..π / 2, qf α β θ| ≤ 2 * π + 16 := by
    linarith
  calc (2 * π)⁻¹ * (r⁻¹ * (4 * |(∫ θ in (0 : ℝ)..π / 2, qc α β θ) +
        ∫ θ in (0 : ℝ)..π / 2, qf α β θ|))
      ≤ (2 * π)⁻¹ * (r⁻¹ * (4 * (2 * π + 16))) := by gcongr
    _ = (4 + 32 / π) / r := by field_simp; ring
    _ ≤ 15 / r := by
        gcongr
        have : 32 / π ≤ 11 := by rw [div_le_iff₀ pi_pos]; linarith
        linarith

/-- The averaged part is `O(1/|x|)`, with `|x| = √(x₁² + r²)`. -/
theorem abs_faddeevAvg_le {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) :
    |faddeevAvg τ x₁ r| ≤ 30 / √(x₁ ^ 2 + r ^ 2) := by
  have hx1 : 0 < |x₁| := abs_pos.mpr hx
  have hnorm : √(x₁ ^ 2 + r ^ 2) ≤ |x₁| + r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x₁, mul_nonneg hx1.le hr0]
  have hpos : 0 < √(x₁ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases le_or_gt r |x₁| with hr | hr
  · refine (abs_faddeevAvg_le_of_le hx hr0 hr).trans ?_
    rw [div_le_div_iff₀ hx1 hpos]
    linarith
  · refine (abs_faddeevAvg_le_of_lt hx hr).trans ?_
    rw [div_le_div_iff₀ (by linarith) hpos]
    linarith

/-- The real profile `g` of the explicit Faddeev kernel. -/
noncomputable def faddeevProfile (τ x₁ r : ℝ) : ℝ :=
  (4 * π)⁻¹ * (faddeevAvg τ x₁ r - 2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) / √(x₁ ^ 2 + r ^ 2))

theorem abs_faddeevProfile_le {τ x₁ r : ℝ} (hτ : 0 ≤ τ) (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) :
    |faddeevProfile τ x₁ r| ≤ 8 / (π * √(x₁ ^ 2 + r ^ 2)) := by
  have hpos : 0 < √(x₁ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hA := abs_faddeevAvg_le (τ := τ) hx hr0
  have hE : |2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) / √(x₁ ^ 2 + r ^ 2)| ≤
      2 / √(x₁ ^ 2 + r ^ 2) := by
    rw [abs_div, abs_of_pos hpos]
    gcongr
    split_ifs with h
    · rw [abs_mul, abs_two, abs_of_pos (exp_pos _)]
      have : exp (-(τ * x₁)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      linarith
    · simp
  unfold faddeevProfile
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (4 * π)⁻¹)]
  calc (4 * π)⁻¹ * |faddeevAvg τ x₁ r - 2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) /
        √(x₁ ^ 2 + r ^ 2)|
      ≤ (4 * π)⁻¹ * (30 / √(x₁ ^ 2 + r ^ 2) + 2 / √(x₁ ^ 2 + r ^ 2)) := by
        gcongr; exact (abs_sub _ _).trans (add_le_add hA hE)
    _ = 8 / (π * √(x₁ ^ 2 + r ^ 2)) := by field_simp; ring

/-- On the negative `x₁`-axis the profile is `-1/(4π|x₁|)`: the constant `1/(4π)` is attained. -/
theorem faddeevProfile_axis {τ x₁ : ℝ} (hx : x₁ < 0) :
    faddeevProfile τ x₁ 0 = -(4 * π)⁻¹ / |x₁| := by
  have hx0 : x₁ ≠ 0 := hx.ne
  have hI : ∀ θ, avgIntegrand τ x₁ 0 θ = x₁⁻¹ := by
    intro θ; unfold avgIntegrand; simp; field_simp
  unfold faddeevProfile faddeevAvg
  simp_rw [hI]
  simp [not_lt.mpr hx.le, abs_of_neg hx]
  field_simp


/-- The explicit Faddeev kernel on `ℝ³`, `G(x) = e^{i τ x₂} g(x₁, |(x₂, x₃)|)`
(coordinates `x 0, x 1, x 2`). -/
noncomputable def faddeevKernel3D (τ : ℝ) (x : R3) : ℂ :=
  Complex.exp (((τ * x 1 : ℝ) : ℂ) * Complex.I) *
    (faddeevProfile τ (x 0) √(x 1 ^ 2 + x 2 ^ 2) : ℂ)

theorem norm_R3_eq (x : R3) : ‖x‖ = √(x 0 ^ 2 + √(x 1 ^ 2 + x 2 ^ 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

/-- **Rung 3a.** The explicit Faddeev kernel is `O(1/|x|)` uniformly in `τ ≥ 0`. -/
theorem norm_faddeevKernel3D_le {τ : ℝ} (hτ : 0 ≤ τ) (x : R3) (hx : x 0 ≠ 0) :
    ‖faddeevKernel3D τ x‖ ≤ 8 / (π * ‖x‖) := by
  unfold faddeevKernel3D
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_R3_eq]
  exact abs_faddeevProfile_le hτ hx (Real.sqrt_nonneg _)

end KernelBound

section NewtonKernel

open Real Set


/-- The heat kernel profile on `ℝ³`: `H(s, ρ) = (4πs)^{-3/2} e^{-ρ²/(4s)}`. -/
noncomputable def heat3 (s ρ : ℝ) : ℝ := (4 * π * s) ^ (-(3 / 2 : ℝ)) * exp (-(ρ ^ 2) / (4 * s))

/-- Subordination: `∫₀^∞ H(s, ρ) ds = 1/(4πρ)` for `ρ > 0`. -/
theorem integral_heat3 {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ s in Ioi (0 : ℝ), heat3 s ρ = 1 / (4 * π * ρ) := by
  have h1 := MeasureTheory.integral_comp_rpow_Ioi (fun s => heat3 s ρ) (p := -1) (by norm_num)
  rw [← h1]
  have h2 : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • heat3 (x ^ (-1 : ℝ)) ρ =
      (4 * π) ^ (-(3 / 2 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * exp (-(ρ ^ 2 / 4) * x ^ (1 : ℝ))) := by
    intro x hx
    have hx : 0 < x := hx
    unfold heat3
    rw [smul_eq_mul, Real.rpow_neg_one, abs_neg, abs_one, one_mul, Real.rpow_one,
      Real.mul_rpow (by positivity) (inv_pos.mpr hx).le, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, neg_neg]
    have e2 : -(ρ ^ 2) / (4 * x⁻¹) = -(ρ ^ 2 / 4) * x := by field_simp
    rw [e2]
    have e3 : x ^ ((-1 : ℝ) - 1) * x ^ (3 / 2 : ℝ) = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [← e3]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by positivity)]
  norm_num
  rw [Gamma_one_half_eq]
  have a1 : (ρ ^ 2 / 4) ^ (-(1 / 2 : ℝ)) = 2 / ρ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, show ρ ^ 2 / 4 = (ρ / 2) ^ 2 by ring,
      sqrt_sq (by positivity)]
    field_simp
  have hs : 0 < √π := sqrt_pos.mpr pi_pos
  have a2 : (4 * π) ^ (-(3 / 2 : ℝ)) = 1 / (8 * π * √π) := by
    rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    field_simp
    ring
  rw [a1, a2]
  field_simp
  norm_num


open MathlibExt.Analysis.PDE.HeatKernel in
theorem heatKernel_R3_eq (t : ℝ) (x : R3) : heatKernel R3 t x = heat3 t ‖x‖ := by
  unfold heatKernel heat3
  rw [finrank_euclideanSpace, Fintype.card_fin]
  norm_num

open MathlibExt.Analysis.PDE.HeatKernel in
/-- **Heat subordination of the Newton kernel on `ℝ³`**: `∫₀^∞ Φ(t, x) dt = 1/(4π|x|)`. -/
theorem integral_heatKernel_R3 {x : R3} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), heatKernel R3 t x = 1 / (4 * π * ‖x‖) := by
  simp_rw [heatKernel_R3_eq]
  exact integral_heat3 (norm_pos_iff.mpr hx)

end NewtonKernel

section NewtonIdentity

open Filter Topology Set MathlibExt.Analysis.PDE.HeatKernel
open scoped Convolution

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Directional derivative of a convolution, falling on the compactly supported factor. -/
theorem fderiv_conv_apply {g ψ : E → ℝ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ) (x a : E) :
    fderiv ℝ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x a =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => fderiv ℝ ψ z a) x := by
  rw [(HasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hψc hg hψ
    x).fderiv]
  exact convolution_precompR_apply _ hg (hψc.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero) x a

/-- `fderiv_conv_apply` as an equality of functions. -/
theorem fderiv_conv {g ψ : E → ℝ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ) (a : E) :
    (fun x => fderiv ℝ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x a) =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => fderiv ℝ ψ z a) := by
  funext x; exact fderiv_conv_apply hg hψc hψ x a

/-- The diagonal second derivative as an iterated directional derivative. -/
theorem iteratedFDeriv_two_diag {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x a : E) :
    iteratedFDeriv ℝ 2 F x ![a, a] = fderiv ℝ (fun y => fderiv ℝ F y a) x a := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simp

/-- Diagonal second derivatives commute with convolution by a locally integrable kernel. -/
theorem iteratedFDeriv_two_conv {g ψ : E → ℝ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 2 ψ) (x a : E) :
    iteratedFDeriv ℝ 2 (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x ![a, a] =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => iteratedFDeriv ℝ 2 ψ z ![a, a]) x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hD : ContDiff ℝ 1 (fun z => fderiv ℝ ψ z a) := by
    have := hψ.fderiv_right (m := 1) (by norm_num)
    exact this.clm_apply contDiff_const
  have hDc : HasCompactSupport (fun z => fderiv ℝ ψ z a) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L a) (by simp)
  have hconv2 : ContDiff ℝ 2 (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) :=
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (n := 2) hψc hg hψ
  rw [iteratedFDeriv_two_diag hconv2, fderiv_conv hg hψc hψ1, fderiv_conv_apply hg hDc hD]
  congr 1
  funext z
  rw [iteratedFDeriv_two_diag hψ]

/-- **The Laplacian commutes with convolution**: `Δ(g ⋆ ψ) = g ⋆ Δψ` for `g` locally integrable
and `ψ ∈ C_c²`. -/
theorem laplacian_conv {g ψ : E → ℝ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 2 ψ) (x : E) :
    Laplacian.laplacian (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Laplacian.laplacian ψ) x := by
  set v := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  simp_rw [iteratedFDeriv_two_conv hg hψc hψ x]
  have hcont : ∀ i, Continuous (fun z => iteratedFDeriv ℝ 2 ψ z ![v i, v i]) := fun i =>
    by fun_prop
  have hsupp : ∀ i, HasCompactSupport (fun z => iteratedFDeriv ℝ 2 ψ z ![v i, v i]) := fun i =>
    (hψc.iteratedFDeriv 2).comp_left
      (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
      L ![v i, v i]) (by simp)
  simp only [convolution_def]
  rw [← MeasureTheory.integral_finsetSum]
  · congr 1; funext y; simp
  · intro i _
    exact (hsupp i).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hg (hcont i) x

/-- `heatConvolution` is the convolution `K_t ⋆ g`. -/
theorem heatConvolution_eq_conv (g : E → ℝ) (t : ℝ) :
    heatConvolution n g t = (heatKernel E t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  funext x
  rw [← convolution_flip]
  simp only [heatConvolution, convolution_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp_rw [mul_comm]

/-- `∂ₜ (K_t ⋆ ψ)(x) = (K_t ⋆ Δψ)(x)` at `t > 0` for `ψ ∈ C_c²`. -/
theorem hasDerivAt_heatConvolution_time {ψ : E → ℝ} (hψc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 2 ψ) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatConvolution n ψ s x)
      (heatConvolution n (Laplacian.laplacian ψ) t x) t := by
  have hmeas : AEStronglyMeasurable ψ volume := hψ.continuous.aestronglyMeasurable
  have hbdd : ∃ M : ℝ, ∀ᵐ y, |ψ y| ≤ M := by
    obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ.continuous
    exact ⟨C, Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y⟩
  have hsm := heat_convolution_smooth n hmeas hbdd
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × E => heatConvolution n ψ p.1 p.2) (t, x) :=
    (hsm.contDiffAt (hopen.mem_nhds (show (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) from
      ⟨ht, trivial⟩))).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun s => heatConvolution n ψ s x) t :=
    hdiff.comp t (f := fun s : ℝ => (s, x))
      ((differentiableAt_id).prodMk (differentiableAt_const x))
  have heq := heat_convolution_satisfies_heat_equation n hmeas hbdd ht x
  convert hd1.hasDerivAt using 1
  rw [heq, heatConvolution_eq_conv, heatConvolution_eq_conv,
    laplacian_conv (integrable_heatKernel ht).locallyIntegrable hψc hψ]

/-- Parabolic scaling of the heat kernel: `√t^n K_t(√t w) = K_1(w)`. -/
theorem heatKernel_scale {t : ℝ} (ht : 0 < t) (w : E) :
    √t ^ n * heatKernel E t (√t • w) = heatKernel E 1 w := by
  unfold heatKernel
  rw [finrank_euclideanSpace, Fintype.card_fin, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le, mul_one]
  have h1 : -(t * ‖w‖ ^ 2) / (4 * t) = -‖w‖ ^ 2 / 4 := by field_simp
  rw [h1, Real.mul_rpow (by positivity) ht.le]
  have h2 : √t ^ n * t ^ (-(n : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have : (2⁻¹ * (n : ℝ) + -(n : ℝ) / 2) = 0 := by ring
    simp [this]
  calc √t ^ n * ((4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 4))
      = (√t ^ n * t ^ (-(n : ℝ) / 2)) *
          ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 4)) := by
        ring
    _ = _ := by rw [h2]; simp

/-- `(K_t ⋆ g)(x) = ∫ K_1(w) g(x - √t w) dw`. -/
theorem heatConvolution_scaled (g : E → ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    heatConvolution n g t x = ∫ w, heatKernel E 1 w * g (x - √t • w) := by
  rw [heatConvolution_eq_conv, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hs := MeasureTheory.Measure.integral_comp_smul (volume : Measure E)
    (fun z => heatKernel E t z * g (x - z)) (√t)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hs
  have hpos : 0 < √t ^ n := pow_pos (Real.sqrt_pos.mpr ht) n
  rw [abs_of_pos (inv_pos.mpr hpos), smul_eq_mul] at hs
  rw [eq_inv_mul_iff_mul_eq₀ hpos.ne'] at hs
  rw [← hs, ← integral_const_mul]
  congr 1; funext w
  rw [← heatKernel_scale ht w]; ring

/-- `(K_t ⋆ ψ)(x) → ψ(x)` as `t → 0⁺` for continuous compactly supported `ψ`. -/
theorem tendsto_heatConvolution_zero {ψ : E → ℝ} (hψc : HasCompactSupport ψ)
    (hψ : Continuous ψ) (x : E) :
    Tendsto (fun t => heatConvolution n ψ t x) (𝓝[>] 0) (𝓝 (ψ x)) := by
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ
  have hev : (fun t => heatConvolution n ψ t x) =ᶠ[𝓝[>] 0]
      (fun t => ∫ w, heatKernel E 1 w * ψ (x - √t • w)) :=
    eventually_nhdsWithin_of_forall fun t ht => heatConvolution_scaled ψ ht x
  rw [tendsto_congr' hev]
  have hlim : ψ x = ∫ w, heatKernel E 1 w * ψ x := by
    rw [integral_mul_const, integral_heatKernel one_pos, one_mul]
  rw [hlim]
  apply tendsto_integral_filter_of_dominated_convergence (fun w => M * heatKernel E 1 w)
  · exact Eventually.of_forall fun t =>
      ((integrable_heatKernel one_pos).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun w : E => ψ (x - √t • w)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos one_pos w).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (heatKernel_pos one_pos w).le
  · exact (integrable_heatKernel one_pos).const_mul M
  · refine Eventually.of_forall fun w => ?_
    apply Filter.Tendsto.const_mul
    have : Tendsto (fun t : ℝ => x - √t • w) (𝓝[>] 0) (𝓝 x) := by
      have h0 : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      simpa using tendsto_const_nhds.sub (h0.smul_const w)
    exact (hψ.tendsto x).comp this

/-- `K_t ≤ (4πt)^{-n/2}`. -/
theorem heatKernel_le_sup {t : ℝ} (ht : 0 < t) (z : E) :
    heatKernel E t z ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  unfold heatKernel
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have h1 : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)
  have h2 : 0 ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by positivity
  calc _ ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

/-- `|(K_t ⋆ g)(x)| ≤ (4πt)^{-n/2} ‖g‖₁`. -/
theorem abs_heatConvolution_le {g : E → ℝ} (hg : Integrable g) {t : ℝ} (ht : 0 < t) (x : E) :
    |heatConvolution n g t x| ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y, |g y| := by
  unfold heatConvolution
  calc |∫ y, g y * heatKernel E t (x - y)| ≤ ∫ y, |g y * heatKernel E t (x - y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * |g y| := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          (hg.abs.const_mul _)
        refine Eventually.of_forall fun y => ?_
        simp only
        rw [abs_mul, abs_of_pos (heatKernel_pos ht _), mul_comm]
        exact mul_le_mul_of_nonneg_right (heatKernel_le_sup ht _) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- `(K_t ⋆ g)(x) → 0` as `t → ∞` for integrable `g`, in dimension `n ≥ 1`. -/
theorem tendsto_heatConvolution_atTop (hn : 0 < n) {g : E → ℝ} (hg : Integrable g) (x : E) :
    Tendsto (fun t => heatConvolution n g t x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 4 * Real.pi * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h2 := tendsto_rpow_neg_atTop (y := (n : ℝ) / 2) (by positivity)
    rw [neg_div]; exact h2.comp h1
  have hb := hpow.mul_const (∫ y, |g y|)
  rw [zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact abs_heatConvolution_le hg ht x


/-- Joint measurability of `(t, y) ↦ K_t(x - y)`. -/
theorem measurable_heatKernel_uncurry {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      heatKernel (EuclideanSpace ℝ (Fin n)) p.1 (x - p.2)) := by
  unfold heatKernel
  fun_prop

/-- `(t, y) ↦ h(y) K_t(x - y)` is integrable on `(0, ∞) × ℝ³` for `h ∈ C_c(ℝ³)`. -/
theorem integrable_heat_prod {h : R3 → ℝ} (hc : HasCompactSupport h) (hh : Continuous h) (x : R3) :
    Integrable (fun p : ℝ × R3 => h p.2 * heatKernel R3 p.1 (x - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hh
  have hmeas : AEStronglyMeasurable (fun p : ℝ × R3 => h p.2 * heatKernel R3 p.1 (x - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((hh.measurable.comp measurable_snd).mul (measurable_heatKernel_uncurry x)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hK : Integrable (fun y => heatKernel R3 t (x - y)) :=
      (integrable_heatKernel ht).comp_sub_left x
    exact hK.bdd_mul (c := M) hh.aestronglyMeasurable (Eventually.of_forall hM)
  · have hint1 : Integrable (fun y => |h y|) := (hh.integrable_of_hasCompactSupport hc).abs
    set C := ∫ y, |h y|
    have hnorm : ∀ t, 0 < t → ∫ y, ‖h y * heatKernel R3 t (x - y)‖ =
        heatConvolution 3 (fun y => |h y|) t x := by
      intro t ht
      unfold heatConvolution
      congr 1; funext y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht _)]
    have hb1 : ∀ t, 0 < t → ∫ y, ‖h y * heatKernel R3 t (x - y)‖ ≤ M := by
      intro t ht
      rw [hnorm t ht]
      unfold heatConvolution
      calc ∫ y, |h y| * heatKernel R3 t (x - y) ≤ ∫ y, M * heatKernel R3 t (x - y) := by
            apply integral_mono_of_nonneg
              (Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (heatKernel_pos ht _).le)
              (((integrable_heatKernel ht).comp_sub_left x).const_mul M)
            exact Eventually.of_forall fun y =>
              mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM y)
                (heatKernel_pos ht _).le
        _ = M := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun y => heatKernel R3 t y),
              integral_heatKernel ht, mul_one]
    have hb2 : ∀ t, 0 < t → ∫ y, ‖h y * heatKernel R3 t (x - y)‖ ≤
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) * C * t ^ (-(3 : ℝ) / 2) := by
      intro t ht
      rw [hnorm t ht]
      have := abs_heatConvolution_le (n := 3) hint1 ht x
      simp only [abs_abs] at this
      calc _ ≤ |heatConvolution 3 (fun y => |h y|) t x| := le_abs_self _
        _ ≤ _ := this
        _ = _ := by rw [Nat.cast_ofNat, Real.mul_rpow (by positivity) ht.le]; ring
    have hm2 : AEStronglyMeasurable (fun t : ℝ => ∫ y, ‖h y * heatKernel R3 t (x - y)‖)
        (volume.restrict (Ioi (0 : ℝ))) := hmeas.norm.integral_prod_right'
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have : IntegrableOn (fun _ : ℝ => M) (Ioc 0 1) := integrableOn_const (by simp)
      refine this.mono' (hm2.mono_set Ioc_subset_Ioi_self) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hb1 t ht.1
    · have : IntegrableOn (fun t : ℝ => (4 * Real.pi) ^ (-(3 : ℝ) / 2) * C * t ^ (-(3 : ℝ) / 2))
          (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
      refine this.mono' (hm2.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hb2 t (zero_lt_one.trans ht)

/-- Fubini: `∫₀^∞ (K_t ⋆ h)(x) dt = ∫ h(y) / (4π|x - y|) dy`. -/
theorem integral_heatConvolution_eq_newton {h : R3 → ℝ} (hc : HasCompactSupport h)
    (hh : Continuous h) (x : R3) :
    ∫ t in Ioi (0 : ℝ), heatConvolution 3 h t x = ∫ y, h y * (1 / (4 * Real.pi * ‖x - y‖)) := by
  have hI := integrable_heat_prod hc hh x
  unfold heatConvolution
  rw [integral_integral_swap (f := fun t y => h y * heatKernel R3 t (x - y)) hI]
  apply integral_congr_ae
  have hne : ∀ᵐ y ∂(volume : Measure R3), y ≠ x := by
    rw [ae_iff]; simp [measure_singleton]
  filter_upwards [hne] with y hy
  rw [integral_const_mul, integral_heatKernel_R3 (sub_ne_zero.mpr hy.symm)]

/-- `t ↦ (K_t ⋆ h)(x)` is integrable on `(0, ∞)` for `h ∈ C_c(ℝ³)`. -/
theorem integrableOn_heatConvolution {h : R3 → ℝ} (hc : HasCompactSupport h)
    (hh : Continuous h) (x : R3) :
    IntegrableOn (fun t => heatConvolution 3 h t x) (Ioi (0 : ℝ)) :=
  (integrable_heat_prod hc hh x).integral_prod_left

/-- **Newton identity on `ℝ³`.** For `ψ ∈ C_c²(ℝ³)`,
`∫ Δψ(y) / (4π|x - y|) dy = -ψ(x)`. -/
theorem integral_laplacian_mul_newton {ψ : R3 → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    ∫ y, Laplacian.laplacian ψ y * (1 / (4 * Real.pi * ‖x - y‖)) = -ψ x := by
  have hΔc : HasCompactSupport (Laplacian.laplacian ψ) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine HasCompactSupport.intro hc.isCompact fun y hy => ?_
    have h0 : iteratedFDeriv ℝ 2 ψ y = 0 := by
      exact image_eq_zero_of_notMem_tsupport
        (fun h => hy (tsupport_iteratedFDeriv_subset (n := 2) h))
    simp [h0]
  have hΔ : Continuous (Laplacian.laplacian ψ) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have := hψ.continuous_iteratedFDeriv (m := 2) le_rfl
    fun_prop
  rw [← integral_heatConvolution_eq_newton hΔc hΔ x]
  set F : ℝ → ℝ := fun t => if 0 < t then heatConvolution 3 ψ t x else ψ x with hF
  have hF0 : F 0 = ψ x := by simp [hF]
  have hev : ∀ t, 0 < t → F =ᶠ[𝓝 t] fun s => heatConvolution 3 ψ s x := fun t ht =>
    (eventually_gt_nhds ht).mono fun s hs => by simp [hF, hs]
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (m := 0) (a := 0)
    (f' := fun t => heatConvolution 3 (Laplacian.laplacian ψ) t x) ?_ ?_
    (integrableOn_heatConvolution hΔc hΔ x) ?_
  · rw [key, hF0, zero_sub]
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    refine (tendsto_heatConvolution_zero hc hψ.continuous x).congr' ?_
    exact eventually_nhdsWithin_of_forall fun t ht => by simp [hF, show 0 < t from ht]
  · intro t ht
    exact (hasDerivAt_heatConvolution_time hc hψ ht x).congr_of_eventuallyEq (hev t ht)
  · refine (tendsto_heatConvolution_atTop (by norm_num)
      (hψ.continuous.integrable_of_hasCompactSupport hc) x).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [hF, ht]

/-- The Newton kernel `Φ(x) = 1/(4π|x|)` on `ℝ³` (`Φ(0) = 0`). -/
noncomputable def newtonKernel3D (x : R3) : ℝ := 1 / (4 * Real.pi * ‖x‖)

/-- `1/(4π|x|)` is locally integrable on `ℝ³`. -/
theorem locallyIntegrable_newtonKernel3D : LocallyIntegrable newtonKernel3D volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1 / (4 * Real.pi)) (α := 1) (by simp)
    (by simp) (Eventually.of_forall fun x => ?_) ?_
  · unfold newtonKernel3D
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
      field_simp
      rfl
  · unfold newtonKernel3D
    exact (measurable_const.div (measurable_const.mul measurable_norm)).aestronglyMeasurable

/-- The Newton potential `Φ ⋆ ψ`. -/
noncomputable def newtonPotential3D (ψ : R3 → ℝ) : R3 → ℝ :=
  newtonKernel3D ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ

/-- The Newton potential of a `C_c^k` function is `C^k`. -/
theorem contDiff_newtonPotential3D {ψ : R3 → ℝ} (hc : HasCompactSupport ψ)
    {k : ℕ∞} (hψ : ContDiff ℝ k ψ) : ContDiff ℝ k (newtonPotential3D ψ) :=
  HasCompactSupport.contDiff_convolution_right _ hc locallyIntegrable_newtonKernel3D hψ

/-- **Strong Newton identity on `ℝ³`.** For `ψ ∈ C_c²(ℝ³)`, `Δ(Φ ⋆ ψ) = -ψ`. -/
theorem laplacian_newtonPotential3D {ψ : R3 → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    Laplacian.laplacian (newtonPotential3D ψ) x = -ψ x := by
  unfold newtonPotential3D
  rw [laplacian_conv locallyIntegrable_newtonKernel3D hc hψ, ← convolution_flip,
    ← integral_laplacian_mul_newton hc hψ x]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, newtonKernel3D]
  simp_rw [mul_comm]

end NewtonIdentity

section SobolevBound

open Filter Topology Set
open scoped Convolution NNReal ENNReal

/-- Coordinate basis of `ℝ³`. -/
noncomputable abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- `|∇v|² = Σᵢ (∂ᵢ v)²`. -/
noncomputable def gradSq (v : R3 → ℝ) (x : R3) : ℝ := ∑ i, (fderiv ℝ v x (e3 i)) ^ 2

theorem norm_sq_eq_sum (L : R3 →L[ℝ] ℝ) : ‖L‖ ^ 2 = ∑ i, (L (e3 i)) ^ 2 := by
  have h1 : ‖L‖ = ‖(InnerProductSpace.toDual ℝ R3).symm L‖ :=
    ((InnerProductSpace.toDual ℝ R3).symm.norm_map L).symm
  rw [h1, ← real_inner_self_eq_norm_sq, ← e3.sum_inner_mul_inner]
  congr 1; funext i
  rw [real_inner_comm ((InnerProductSpace.toDual ℝ R3).symm L) (e3 i),
    InnerProductSpace.toDual_symm_apply, sq]

theorem norm_fderiv_sq (v : R3 → ℝ) (x : R3) : ‖fderiv ℝ v x‖ ^ 2 = gradSq v x :=
  norm_sq_eq_sum _

theorem laplacian_eq_sum_e3 {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Laplacian.laplacian u x = ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (e3 i)) x (e3 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  simp only
  congr 1; funext i
  exact iteratedFDeriv_two_diag hu x (e3 i)

theorem fderiv_mul_apply' {χ u : R3 → ℝ} (hχ : Differentiable ℝ χ) (hu : Differentiable ℝ u)
    (x v : R3) :
    fderiv ℝ (fun y => χ y * u y) x v = χ x * fderiv ℝ u x v + u x * fderiv ℝ χ x v := by
  rw [fderiv_fun_mul (hχ x) (hu x)]
  simp [smul_eq_mul]

/-- **Energy identity with a cutoff.** For `χ ∈ C_c²` and `u ∈ C²` on `ℝ³`,
`∫ |∇(χu)|² = -∫ χ² u Δu + ∫ u² |∇χ|²`. -/
theorem integral_gradSq_mul {χ u : R3 → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) :
    ∫ x, gradSq (fun y => χ y * u y) x =
      -(∫ x, χ x ^ 2 * u x * Laplacian.laplacian u x) + ∫ x, u x ^ 2 * gradSq χ x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hχ' : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hu' : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  set D : Fin 3 → R3 → ℝ := fun i y => fderiv ℝ u y (e3 i) with hD
  have hDc1 : ∀ i, ContDiff ℝ 1 (D i) := fun i =>
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDD : ∀ i, Continuous (fun y => fderiv ℝ (D i) y (e3 i)) := fun i =>
    ((hDc1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set f : R3 → ℝ := fun y => χ y * (χ y * u y) with hf
  have hfC : ContDiff ℝ 2 f := hχ.mul (hχ.mul hu)
  have hfd : Differentiable ℝ f := hχd.mul (hχd.mul hud)
  have hf'c : ∀ i, Continuous (fun y => fderiv ℝ f y (e3 i)) := fun i =>
    (hfC.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfc : HasCompactSupport f := hχc.mul_right
  have hf' : ∀ y i, fderiv ℝ f y (e3 i) =
      2 * χ y * fderiv ℝ χ y (e3 i) * u y + χ y ^ 2 * D i y := by
    intro y i
    rw [hf, fderiv_mul_apply' (u := fun y => χ y * u y) hχd (hχd.mul hud),
      fderiv_mul_apply' hχd hud]
    simp only [hD]; ring
  -- integration by parts in each coordinate
  have hibp : ∀ i, ∫ y, f y * fderiv ℝ (D i) y (e3 i) = -∫ y, fderiv ℝ f y (e3 i) * D i y := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun y _ => hfd y) (fun y _ => (hDc1 i).differentiable one_ne_zero y)
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (hf'c i).mul (hDc1 i).continuous
      · exact (hfc.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] ℝ => L (e3 i)) (by simp) |>.mul_right
    · exact (hfC.continuous.mul (hDD i)).integrable_of_hasCompactSupport hfc.mul_right
    · exact (hfC.continuous.mul (hDc1 i).continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hgcs : ∀ i, HasCompactSupport (fun y => fderiv ℝ f y (e3 i)) := fun i =>
    (hfc.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] ℝ => L (e3 i)) (by simp)
  have hint1 : ∀ i, Integrable (fun y => fderiv ℝ f y (e3 i) * D i y) := fun i =>
    ((hf'c i).mul (hDc1 i).continuous).integrable_of_hasCompactSupport (hgcs i).mul_right
  have hgs : ∀ y, y ∉ tsupport χ → gradSq χ y = 0 := by
    intro y hy
    have : fderiv ℝ χ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_fderiv_subset ℝ h))
    simp [gradSq, this]
  have hint2 : Integrable (fun y => u y ^ 2 * gradSq χ y) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [gradSq]
      exact (hu.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (hχ'.clm_apply continuous_const).pow 2)
    · refine HasCompactSupport.mul_left ?_
      exact HasCompactSupport.intro hχc.isCompact fun y hy => hgs y hy
  have hpt : ∀ y, gradSq (fun y => χ y * u y) y =
      ∑ i, fderiv ℝ f y (e3 i) * D i y + u y ^ 2 * gradSq χ y := by
    intro y
    unfold gradSq
    simp_rw [fderiv_mul_apply' hχd hud, hf', Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; funext i; simp only [hD]; ring
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun i _ => hint1 i) hint2,
    integral_finsetSum _ fun i _ => hint1 i]
  have hlap : ∀ y, f y * Laplacian.laplacian u y = ∑ i, f y * fderiv ℝ (D i) y (e3 i) := by
    intro y; rw [laplacian_eq_sum_e3 hu, Finset.mul_sum]
  have hfeq : ∀ y, χ y ^ 2 * u y * Laplacian.laplacian u y = f y * Laplacian.laplacian u y := by
    intro y; simp only [hf]; ring
  have key : ∑ i, ∫ y, fderiv ℝ f y (e3 i) * D i y =
      -∫ y, χ y ^ 2 * u y * Laplacian.laplacian u y := by
    simp_rw [hfeq, hlap]
    rw [integral_finsetSum (f := fun i y => f y * fderiv ℝ (D i) y (e3 i)) _ fun i _ =>
      (hfC.continuous.mul (hDD i)).integrable_of_hasCompactSupport hfc.mul_right,
      ← Finset.sum_neg_distrib]
    congr 1; funext i
    rw [hibp i, neg_neg]
  rw [key]

/-- The fixed bump `= 1` on the unit ball, supported in the ball of radius 2. -/
noncomputable def cutoffBump : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The cutoff `χ_R(x) = χ(x/R)`. -/
noncomputable def cutoff (R : ℝ) (x : R3) : ℝ := cutoffBump (R⁻¹ • x)

theorem contDiff_cutoff (R : ℝ) {k : ℕ∞} : ContDiff ℝ k (cutoff R) :=
  cutoffBump.contDiff.comp (contDiff_id.const_smul R⁻¹)

theorem cutoff_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoff R x := cutoffBump.nonneg

theorem cutoff_le_one (R : ℝ) (x : R3) : cutoff R x ≤ 1 := cutoffBump.le_one

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR]; linarith

theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  change 2 ≤ R⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hR]; linarith

theorem tsupport_cutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff R) ⊆ Metric.closedBall 0 (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (cutoff_eq_zero hR (by linarith))

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) :=
  (isCompact_closedBall 0 (2 * R)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutoff_subset hR)

theorem hasFDerivAt_cutoff (R : ℝ) (x : R3) :
    HasFDerivAt (cutoff R) ((fderiv ℝ cutoffBump (R⁻¹ • x)).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ R3)) x := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  exact ((cutoffBump.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x h1

/-- A bound for the derivative of the fixed bump. -/
theorem exists_bound_fderiv_cutoffBump : ∃ D, 0 ≤ D ∧ ∀ y, ‖fderiv ℝ cutoffBump y‖ ≤ D := by
  obtain ⟨D, hD⟩ := (cutoffBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((cutoffBump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨max D 0, le_max_right _ _, fun y => (hD y).trans (le_max_left _ _)⟩

theorem norm_fderiv_cutoff_le {R : ℝ} (hR : 0 < R) {D : ℝ}
    (hD : ∀ y, ‖fderiv ℝ cutoffBump y‖ ≤ D) (x : R3) : ‖fderiv ℝ (cutoff R) x‖ ≤ D / R := by
  rw [(hasFDerivAt_cutoff R x).fderiv]
  calc _ ≤ ‖fderiv ℝ cutoffBump (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ R3‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ D * R⁻¹ := by
        have h2 : ‖R⁻¹ • ContinuousLinearMap.id ℝ R3‖ ≤ R⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
          exact mul_le_of_le_one_right (inv_pos.mpr hR).le ContinuousLinearMap.norm_id_le
        exact mul_le_mul (hD _) h2 (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
    _ = D / R := by rw [div_eq_mul_inv]

theorem fderiv_cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ < R) :
    fderiv ℝ (cutoff R) x = 0 := by
  have hev : cutoff R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have : Metric.ball (0 : R3) R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [this] with y hy
    exact cutoff_eq_one hR (le_of_lt (by simpa using hy))
  rw [hev.fderiv_eq]; exact fderiv_const_apply _

theorem newtonPotential3D_eq (ψ : R3 → ℝ) (x : R3) :
    newtonPotential3D ψ x = ∫ y, ψ y * newtonKernel3D (x - y) := by
  unfold newtonPotential3D
  rw [← convolution_flip]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  simp_rw [mul_comm]

/-- Decay of the Newton potential: `|u(x)| ≤ ‖ψ‖₁ / (2π|x|)` once `|x| ≥ 2ρ`,
where `supp ψ ⊆ B̄(0, ρ)`. -/
theorem abs_newtonPotential3D_le {ψ : R3 → ℝ} (hψ : Integrable ψ) {ρ : ℝ}
    (hsupp : ∀ y, ρ < ‖y‖ → ψ y = 0) {x : R3} (hx : 2 * ρ ≤ ‖x‖) (hx0 : 0 < ‖x‖) :
    |newtonPotential3D ψ x| ≤ (∫ y, |ψ y|) / (2 * Real.pi * ‖x‖) := by
  rw [newtonPotential3D_eq, ← Real.norm_eq_abs, div_eq_mul_inv, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hψ.abs.mul_const _) (Eventually.of_forall fun y => ?_)
  by_cases hy : ρ < ‖y‖
  · simp [hsupp y hy]
  · push Not at hy
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith
    have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by linarith) hxy
    rw [norm_mul, Real.norm_eq_abs, newtonKernel3D, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

theorem gradSq_eq_zero_of_notMem {χ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport χ) : gradSq χ x = 0 := by
  have : fderiv ℝ χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  simp [gradSq, this]

/-- The cutoff error `∫ u² |∇χ_R|²` is `O(1/R)` for the Newton potential. -/
theorem integral_sq_mul_gradSq_cutoff_le {ψ : R3 → ℝ} (hψ : Integrable ψ) {ρ : ℝ}
    (hsupp : ∀ y, ρ < ‖y‖ → ψ y = 0) {D : ℝ}
    (hD : ∀ y, ‖fderiv ℝ cutoffBump y‖ ≤ D) {R : ℝ} (hR : 0 < R) (hρR : 2 * ρ ≤ R) :
    ∫ x, newtonPotential3D ψ x ^ 2 * gradSq (cutoff R) x ≤
      ((∫ y, |ψ y|) / (2 * Real.pi)) ^ 2 * D ^ 2 * 8 *
        (volume (Metric.ball (0 : R3) 1)).toReal / R := by
  set A := (∫ y, |ψ y|) / (2 * Real.pi)
  have hA : 0 ≤ A := div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  set c := A ^ 2 * D ^ 2 / R ^ 4
  have hpt : ∀ x, newtonPotential3D ψ x ^ 2 * gradSq (cutoff R) x ≤
      (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => c) x := by
    intro x
    by_cases hx2 : x ∈ Metric.closedBall (0 : R3) (2 * R)
    · rw [Set.indicator_of_mem hx2]
      by_cases hxR : ‖x‖ < R
      · rw [← norm_fderiv_sq, fderiv_cutoff_eq_zero hR hxR, norm_zero]
        have : 0 ≤ c := by positivity
        simpa using this
      · push Not at hxR
        have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hR hxR
        have hu := abs_newtonPotential3D_le hψ hsupp (by linarith) hx0
        have hu' : |newtonPotential3D ψ x| ≤ A / R := by
          have e : (∫ y, |ψ y|) / (2 * Real.pi * ‖x‖) = A / ‖x‖ := by
            simp only [A]; rw [div_div]
          rw [e] at hu
          exact hu.trans (div_le_div_of_nonneg_left hA hR hxR)
        have hg : gradSq (cutoff R) x ≤ (D / R) ^ 2 := by
          rw [← norm_fderiv_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cutoff_le hR hD x) 2
        have hu2 : newtonPotential3D ψ x ^ 2 ≤ (A / R) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
        calc _ ≤ (A / R) ^ 2 * (D / R) ^ 2 :=
              mul_le_mul hu2 hg (by rw [gradSq]; positivity) (by positivity)
          _ = c := by simp only [c]; field_simp
    · rw [Set.indicator_of_notMem hx2,
        gradSq_eq_zero_of_notMem (fun h => hx2 (tsupport_cutoff_subset hR h)), mul_zero]
  have hint : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => c)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  calc _ ≤ ∫ x, (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => c) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by
          have : 0 ≤ gradSq (cutoff R) x := by rw [gradSq]; positivity
          positivity) hint (Eventually.of_forall hpt)
    _ = c * (volume (Metric.closedBall (0 : R3) (2 * R))).toReal := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
        rfl
    _ = _ := by
        rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace,
          Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp only [c]
        field_simp
        ring

instance holderTriple_six_sixFifths_one : ENNReal.HolderTriple 6 (6 / 5) 1 := by
  refine ⟨?_⟩
  have h2 : (6 : ℝ≥0∞)⁻¹ = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h3 : ((6 : ℝ≥0∞) / 5)⁻¹ = ((5 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [h2, h3, ← ENNReal.coe_add, inv_one]
  rw [← ENNReal.coe_one]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

theorem le_add_sqrt_of_sq_le {a B E : ℝ} (hB : 0 ≤ B)
    (h : a ^ 2 ≤ B * a + E) : a ≤ B + √E := by
  by_cases hab : a ≤ B
  · linarith [Real.sqrt_nonneg E]
  · push Not at hab
    have h1 : (a - B) ^ 2 ≤ E := by nlinarith
    have h2 : a - B ≤ √E := Real.le_sqrt_of_sq_le h1
    linarith

theorem sq_toReal_eLpNorm_two {f : R3 → R3 →L[ℝ] ℝ} (hf : MemLp f 2) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) := integral_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num

/-- The Gagliardo–Nirenberg–Sobolev constant for `‖u‖₆ ≤ S ‖∇u‖₂` on `ℝ³` (Mathlib). -/
noncomputable abbrev gnsConst : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2

theorem eLpNorm_six_le_gns {v : R3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    eLpNorm v 6 volume ≤ gnsConst * eLpNorm (fderiv ℝ v) 2 volume := by
  have := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure R3)) (F := ℝ) hv hvc
    (p := 2) (p' := 6) (by norm_num) (by simp)
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
  simpa using this

/-- The truncated Sobolev bound for the Newton potential, at a fixed cutoff radius `R`. -/
theorem toReal_eLpNorm_cutoff_mul_le {ψ : R3 → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 2 ψ) {ρ : ℝ} (hsupp : ∀ y, ρ < ‖y‖ → ψ y = 0) {D : ℝ}
    (hD : ∀ y, ‖fderiv ℝ cutoffBump y‖ ≤ D) {R : ℝ} (hR : 0 < R) (hρR : 2 * ρ ≤ R) :
    (eLpNorm (fun x => cutoff R x * newtonPotential3D ψ x) 6 volume).toReal ≤
      (gnsConst : ℝ) ^ 2 * (eLpNorm ψ (6 / 5) volume).toReal +
        gnsConst * √(((∫ y, |ψ y|) / (2 * Real.pi)) ^ 2 * D ^ 2 * 8 *
          (volume (Metric.ball (0 : R3) 1)).toReal / R) := by
  set u := newtonPotential3D ψ
  set K := ((∫ y, |ψ y|) / (2 * Real.pi)) ^ 2 * D ^ 2 * 8 *
    (volume (Metric.ball (0 : R3) 1)).toReal / R
  set S : ℝ := (gnsConst : ℝ)
  set P := (eLpNorm ψ (6 / 5) volume).toReal
  have hu2 : ContDiff ℝ 2 u := contDiff_newtonPotential3D hc hψ
  set v : R3 → ℝ := fun x => cutoff R x * u x with hv
  have hvC : ContDiff ℝ 2 v := (contDiff_cutoff R).mul hu2
  have hvc : HasCompactSupport v := (hasCompactSupport_cutoff hR).mul_right
  have hfv : MemLp (fderiv ℝ v) 2 :=
    (hvC.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hvc.fderiv ℝ)
  have hv6 : MemLp v 6 := hvC.continuous.memLp_of_hasCompactSupport hvc
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hψ65 : MemLp ψ (6 / 5) := hψ.continuous.memLp_of_hasCompactSupport hc
  set a := (eLpNorm (fderiv ℝ v) 2 volume).toReal
  set b := (eLpNorm v 6 volume).toReal
  have hS : 0 ≤ S := NNReal.coe_nonneg _
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : b ≤ S * a := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfv.eLpNorm_ne_top)
      (eLpNorm_six_le_gns (hvC.of_le (by norm_num)) hvc)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
  have ha2 : a ^ 2 = (∫ x, cutoff R x ^ 2 * u x * ψ x) +
      ∫ x, u x ^ 2 * gradSq (cutoff R) x := by
    rw [sq_toReal_eLpNorm_two hfv]
    simp_rw [norm_fderiv_sq]
    rw [integral_gradSq_mul (contDiff_cutoff R) (hasCompactSupport_cutoff hR) hu2,
      ← integral_neg]
    have e : ∫ x, -(cutoff R x ^ 2 * u x * Laplacian.laplacian u x) =
        ∫ x, cutoff R x ^ 2 * u x * ψ x := by
      congr 1; funext x
      rw [laplacian_newtonPotential3D hc hψ x]; ring
    rw [e]
  have hH : ∫ x, cutoff R x ^ 2 * u x * ψ x ≤ b * P := by
    have hvψ : MemLp (v • ψ) 1 := hv6.smul hψ65
    have hcont : Continuous (fun x => |v x| * |ψ x|) :=
      (continuous_abs.comp hvC.continuous).mul (continuous_abs.comp hψ.continuous)
    have h1 : ∫ x, cutoff R x ^ 2 * u x * ψ x ≤ ∫ x, |v x| * |ψ x| := by
      refine integral_mono ?_ ?_ fun x => ?_
      · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact (((contDiff_cutoff R (k := 0)).continuous.pow 2).mul hu2.continuous).mul
            hψ.continuous
        · exact hc.mul_left
      · exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact
          fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      · have h0 := cutoff_nonneg R x
        have h1' := cutoff_le_one R x
        simp only [hv]
        rw [abs_mul, abs_of_nonneg h0]
        calc cutoff R x ^ 2 * u x * ψ x ≤ |cutoff R x ^ 2 * u x * ψ x| := le_abs_self _
          _ = cutoff R x * (cutoff R x * (|u x| * |ψ x|)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 2)]; ring
          _ ≤ 1 * (cutoff R x * (|u x| * |ψ x|)) := by
              apply mul_le_mul_of_nonneg_right h1'; positivity
          _ = cutoff R x * |u x| * |ψ x| := by ring
    have h2 : ∫ x, |v x| * |ψ x| = (eLpNorm (v • ψ) 1 volume).toReal := by
      rw [hvψ.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
      simp
    have h3 : (eLpNorm (v • ψ) 1 volume).toReal ≤ b * P := by
      have := eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6 / 5) (r := 1)
        hv6.aestronglyMeasurable hψ65.aestronglyMeasurable
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hv6.eLpNorm_ne_top hψ65.eLpNorm_ne_top)
        this
      rwa [ENNReal.toReal_mul] at h
    exact h1.trans (h2.trans_le h3)
  have hE : ∫ x, u x ^ 2 * gradSq (cutoff R) x ≤ K :=
    integral_sq_mul_gradSq_cutoff_le hψi hsupp hD hR hρR
  have hK : 0 ≤ K := le_trans (integral_nonneg fun x => by
    have : 0 ≤ gradSq (cutoff R) x := by rw [gradSq]; positivity
    positivity) hE
  have hq : a ^ 2 ≤ (S * P) * a + K := by
    have := mul_le_mul_of_nonneg_right hb hP
    nlinarith [ha2, hH, hE, this]
  have ha' := le_add_sqrt_of_sq_le (mul_nonneg hS hP) hq
  calc b ≤ S * a := hb
    _ ≤ S * (S * P + √K) := mul_le_mul_of_nonneg_left ha' hS
    _ = S ^ 2 * P + S * √K := by ring

/-- **Rung 2 on smooth data: the Hardy–Littlewood–Sobolev bound for `1/|x|` on `ℝ³`.**
For `ψ ∈ C_c²(ℝ³)`, the Newton potential `u = ψ ∗ 1/(4π|x|)` satisfies
`‖u‖_{L⁶} ≤ S² ‖ψ‖_{L^{6/5}}`, with `S` Mathlib's Gagliardo–Nirenberg–Sobolev constant
for `‖v‖₆ ≤ S ‖∇v‖₂`. -/
theorem eLpNorm_newtonPotential3D_le {ψ : R3 → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 2 ψ) :
    eLpNorm (newtonPotential3D ψ) 6 volume ≤
      ((gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm ψ (6 / 5) volume := by
  obtain ⟨ρ0, hρ0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set ρ := max ρ0 0
  have hsupp : ∀ y, ρ < ‖y‖ → ψ y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hρ0 h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd (lt_of_le_of_lt (this.trans (le_max_left _ _)) hy) (lt_irrefl _)
  obtain ⟨D, -, hD⟩ := exists_bound_fderiv_cutoffBump
  set u := newtonPotential3D ψ
  have hu : ContDiff ℝ 2 u := contDiff_newtonPotential3D hc hψ
  set R : ℕ → ℝ := fun n => 2 * ρ + n + 1
  have hRpos : ∀ n, 0 < R n := fun n => by
    have : 0 ≤ ρ := le_max_right _ _
    simp only [R]; positivity
  have hρR : ∀ n, 2 * ρ ≤ R n := fun n => by simp only [R]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  set f : ℕ → R3 → ℝ := fun n x => cutoff (R n) x * u x
  set S : ℝ := (gnsConst : ℝ)
  set P := (eLpNorm ψ (6 / 5) volume).toReal
  set K' := ((∫ y, |ψ y|) / (2 * Real.pi)) ^ 2 * D ^ 2 * 8 *
    (volume (Metric.ball (0 : R3) 1)).toReal
  have hbound : ∀ n, eLpNorm (f n) 6 volume ≤ ENNReal.ofReal (S ^ 2 * P + S * √(K' / R n)) := by
    intro n
    have hm : MemLp (f n) 6 :=
      ((contDiff_cutoff (R n) (k := 0)).continuous.mul hu.continuous).memLp_of_hasCompactSupport
        (hasCompactSupport_cutoff (hRpos n)).mul_right
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal
      (toReal_eLpNorm_cutoff_mul_le hc hψ hsupp hD (hRpos n) (hρR n))
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [f]
    rw [cutoff_eq_one (hRpos n)]
    · ring
    · have : 0 ≤ ρ := le_max_right _ _
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [R]; linarith
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6) (μ := (volume : Measure R3)) (f := f)
    (fun n => ((contDiff_cutoff (R n) (k := 0)).continuous.mul hu.continuous).aestronglyMeasurable)
    u hu.continuous.aestronglyMeasurable (Eventually.of_forall hlim)
  have hg : Tendsto (fun n => ENNReal.ofReal (S ^ 2 * P + S * √(K' / R n))) atTop
      (𝓝 (ENNReal.ofReal (S ^ 2 * P))) := by
    apply ENNReal.tendsto_ofReal
    have hR : Tendsto R atTop atTop := by
      simp only [R]
      exact tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n => K' / R n) atTop (𝓝 0) := hR.const_div_atTop K' |>.congr fun _ => rfl
    have h2 : Tendsto (fun n => √(K' / R n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at this
      exact this
    simpa using (h2.const_mul S).const_add (S ^ 2 * P)
  calc eLpNorm u 6 volume ≤ atTop.liminf fun n => eLpNorm (f n) 6 volume := hfatou
    _ ≤ atTop.liminf fun n => ENNReal.ofReal (S ^ 2 * P + S * √(K' / R n)) :=
        Filter.liminf_le_liminf (Eventually.of_forall hbound)
    _ = ENNReal.ofReal (S ^ 2 * P) := hg.liminf_eq
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal
          (hψ.continuous.memLp_of_hasCompactSupport hc (p := 6 / 5)).eLpNorm_ne_top]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast; rfl

end SobolevBound

end MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
