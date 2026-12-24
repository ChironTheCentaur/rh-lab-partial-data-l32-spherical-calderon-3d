/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D

/-!
# The Fourier transform of the contrast is a limit of far-field sums (3D)

`NovikovHerglotzDensity3D` shows that for every Novikov parameter `s` above the threshold and
every `ε > 0` the CGO datum `t_η(ξ, k, s)` is within `ε` of `4π ∑_i ∑_j d_i g_j A(-θ'_i; θ_j)`
for finitely many unit directions. `FaddeevCGOInversion3D` shows
`‖(k²)⁻¹ t_η(ξ, k, s) - 𝓕(1_X η)(ξ/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)`. This file takes the
diagonal: with `ε(s) = k²/s` the far-field sums themselves converge to `𝓕(1_X η)(ξ/2π)`.

## Main results

1. `farFieldSum`: the reconstruction formula `(4π/k²) ∑_{i ∈ T} ∑_{j ∈ S} d_i g_j A(-θ'_i; θ_j)`
   applied to measured plane-wave far fields with unit directions.
2. `norm_farFieldSum_sub_fourier_le`: if `‖t_η(ξ, k, s) - 4π ∑ …‖ ≤ e` then
   `‖farFieldSum - 𝓕(1_X η)(ξ/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖) + e / k²`.
3. `tendsto_farFieldSum_of_approx`: any families of far-field sums that approximate `t_η(·, k, s)`
   with an error `e(s) → 0` converge to `𝓕(1_X η)(ξ/2π)` as `s → ∞`.
4. `exists_contrastDependent_farFieldSums_tendsto_fourier_3D` (passive bounded `η`, `k > 0`):
   for each `η` there are families `T(s), S(s), d(s), g(s)` of unit directions and weights whose
   far-field sums satisfy the explicit bound `L⁴ k² ‖η‖² / (2πs - L k² ‖η‖) + 1/s` for every
   `s` above the threshold and converge to `𝓕(1_X η)(ξ/2π)`.

## Scope

The directions and weights exist (Hilbert density, `NovikovHerglotzDensity3D`) and are chosen
**after `η`**; no formula for them is given. This is **not** a closed-form reconstruction: with
`η` known, one pair of directions and a constant weight already give the target exactly
(`NovikovExplicitWeightsDecomposition3D.exists_exact_farFieldSum_of_uniqueness`). The statement
therefore carries no more than uniqueness. The η-free (explicit,
Jacobi–Anger) weights and the exact gap they leave (the Novikov correction term, Tier B) are in
`NovikovExplicitWeightsDecomposition3D`. The bound is explicit in `s`; the number of directions
needed is not quantified.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D

open MeasureTheory Filter Topology Metric Set

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D

variable {X : Set R3}

/-- The far-field reconstruction formula
`(4π/k²) ∑_{i ∈ T} ∑_{j ∈ S} d_i g_j A(-θ'_i; θ_j)` on unit directions. -/
def farFieldSum (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (T S : Finset (sphere (0 : R3) 1))
    (d g : sphere (0 : R3) 1 → ℂ) : ℂ :=
  ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) *
    ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)

/-- `farFieldSum` is `(k²)⁻¹` times the far-field approximant `4π ∑ …` of `t_η`. -/
theorem farFieldSum_eq (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (T S : Finset (sphere (0 : R3) 1))
    (d g : sphere (0 : R3) 1 → ℂ) :
    farFieldSum k hX hR hXsub η T S d g = ((k ^ 2 : ℝ) : ℂ)⁻¹ * ((4 * Real.pi : ℂ) *
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)) := by
  rw [farFieldSum, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- **Explicit error of a far-field sum.** If the far-field approximant is within `e` of the
CGO datum, the far-field sum is within `L⁴ k² ‖η‖² / (2πs - L k² ‖η‖) + e / k²` of
`𝓕(1_X η)(ξ/2π)`. -/
theorem norm_farFieldSum_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ξ : R3) {s L : ℝ}
    (hs : 0 < s) (hRL : 2 * R < L) (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s)
    (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ) {e : ℝ}
    (he : ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL - (4 * Real.pi : ℂ) *
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ ≤ e) :
    ‖farFieldSum k hX hR hXsub η T S d g -
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) + e / k ^ 2 := by
  have hk2 : 0 < k ^ 2 := pow_pos hk 2
  have hrate := norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ hs hRL hsbig
  obtain ⟨t, ht⟩ : ∃ t, t = cgoScatteringTransform hX hR hXsub k η ξ s hRL := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (4 * Real.pi : ℂ) *
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3) :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) :=
    ⟨_, rfl⟩
  rw [← ht, ← hF] at hrate
  rw [← ht, ← hA] at he
  rw [farFieldSum_eq, ← hA, ← hF]
  have hsplit : ((k ^ 2 : ℝ) : ℂ)⁻¹ * A - F =
      (((k ^ 2 : ℝ) : ℂ)⁻¹ * t - F) - ((k ^ 2 : ℝ) : ℂ)⁻¹ * (t - A) := by ring
  have hnorm : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t - A)‖ ≤ e / k ^ 2 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk2.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right he hk2.le
  rw [hsplit]
  calc ‖(((k ^ 2 : ℝ) : ℂ)⁻¹ * t - F) - ((k ^ 2 : ℝ) : ℂ)⁻¹ * (t - A)‖
      ≤ ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t - F‖ + ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t - A)‖ := norm_sub_le _ _
    _ ≤ L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) + e / k ^ 2 :=
      add_le_add hrate hnorm

/-- The rate `L⁴ k² ‖η‖² / (2πs - L k² ‖η‖) + e(s)/k²` tends to `0` when `e(s) → 0`. -/
theorem tendsto_rate_add_zero (k L c : ℝ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun s : ℝ => L ^ 4 * k ^ 2 * c ^ 2 / (2 * Real.pi * s - L * k ^ 2 * c) +
      e s / k ^ 2) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ => 2 * Real.pi * s - L * k ^ 2 * c) atTop atTop := by
    have h := (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_add
      (tendsto_const_nhds (x := -(L * k ^ 2 * c)))
    refine h.congr fun s => ?_
    simp only [id]
    ring
  have h1 : Tendsto (fun s : ℝ => L ^ 4 * k ^ 2 * c ^ 2 / (2 * Real.pi * s - L * k ^ 2 * c))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlin
  have h2 : Tendsto (fun s : ℝ => e s / k ^ 2) atTop (𝓝 0) := by
    simpa using he.div_const (k ^ 2)
  simpa using h1.add h2

/-- **Any far-field approximants with vanishing error recover `𝓕(1_X η)(ξ/2π)`.** If for all
large `s` the far-field approximant built from `T(s), S(s), d(s), g(s)` is within `e(s)` of
`t_η(ξ, k, s)` and `e(s) → 0`, the far-field sums converge to `𝓕(1_X η)(ξ/2π)`. -/
theorem tendsto_farFieldSum_of_approx {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ξ : R3) {L : ℝ}
    (hRL : 2 * R < L) (T S : ℝ → Finset (sphere (0 : R3) 1)) (d g : ℝ → sphere (0 : R3) 1 → ℂ)
    {e : ℝ → ℝ} (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL - (4 * Real.pi : ℂ) *
        ∑ i ∈ T s, ∑ j ∈ S s, d s i * g s j *
          farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ ≤ e s) :
    Tendsto (fun s : ℝ => farFieldSum k hX hR hXsub η (T s) (S s) (d s) (g s)) atTop
      (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_
    (tendsto_rate_add_zero k L ‖η‖ he0)
  filter_upwards [eventually_gt_atTop 0,
    eventually_gt_atTop (L * k ^ 2 * ‖η‖ / (2 * Real.pi))] with s hs hsb
  exact norm_farFieldSum_sub_fourier_le hk hX hR hXsub η ξ hs hRL hsb (T s) (S s) (d s) (g s)
    (happrox s hs hsb)

/-- **CONTRAST-DEPENDENT FAR-FIELD SUMS CONVERGING TO `𝓕(1_X η)` (3D).** Not a closed-form
reconstruction: the families `T, S, d, g` are quantified **after** `η` and may depend on it (see
the module docstring: given `η`, the conclusion follows from uniqueness alone). Passive
bounded `η ∈ L^∞(X)`, `k > 0`, box `L > 2R`. For every frequency `ξ` there are finite sets of unit
directions `T(s), S(s)` and weights `d(s), g(s)` such that the far-field sums
`(4π/k²) ∑_{i ∈ T(s)} ∑_{j ∈ S(s)} d_i(s) g_j(s) A(-θ'_i; θ_j)` of the measured plane-wave far
fields are within `L⁴ k² ‖η‖² / (2πs - L k² ‖η‖) + 1/s` of `𝓕(1_X η)(ξ/2π)` for every `s` above
the Novikov threshold, and converge to it as `s → ∞`. -/
theorem exists_contrastDependent_farFieldSums_tendsto_fourier_3D {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (η : LInfR3 X) (hp : IsPassive η) (ξ : R3) :
    ∃ (T S : ℝ → Finset (sphere (0 : R3) 1)) (d g : ℝ → sphere (0 : R3) 1 → ℂ),
      (∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖farFieldSum k hX hR hXsub η (T s) (S s) (d s) (g s) -
            FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) + 1 / s) ∧
      Tendsto (fun s : ℝ => farFieldSum k hX hR hXsub η (T s) (S s) (d s) (g s)) atTop
        (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) := by
  have hk2 : 0 < k ^ 2 := pow_pos hk 2
  have key : ∀ s : ℝ, ∃ (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ),
      0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL - (4 * Real.pi : ℂ) *
          ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ ≤
        k ^ 2 / s := by
    intro s
    by_cases hgood : 0 < s ∧ L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s
    · obtain ⟨T, S, d, g, h⟩ :=
        exists_contrastDependent_farFieldSum_approx_cgoTransform_3D hk hX hR hXsub hL hRL η hp
          ξ hgood.1 hgood.2 (div_pos hk2 hgood.1)
      exact ⟨T, S, d, g, fun _ _ => h.le⟩
    · exact ⟨∅, ∅, 0, 0, fun hs hsb => absurd ⟨hs, hsb⟩ hgood⟩
  choose T S d g hTS using key
  have hone : ∀ s : ℝ, 0 < s → k ^ 2 / s / k ^ 2 = 1 / s := fun s _ => by
    field_simp
  refine ⟨T, S, d, g, fun s hs hsb => ?_, ?_⟩
  · have h := norm_farFieldSum_sub_fourier_le hk hX hR hXsub η ξ hs hRL hsb (T s) (S s) (d s)
      (g s) (hTS s hs hsb)
    rwa [hone s hs] at h
  · refine tendsto_farFieldSum_of_approx hk hX hR hXsub η ξ hRL T S d g ?_ hTS
    have h := (tendsto_const_nhds (x := k ^ 2)).div_atTop tendsto_id
    simpa using h

end MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D
