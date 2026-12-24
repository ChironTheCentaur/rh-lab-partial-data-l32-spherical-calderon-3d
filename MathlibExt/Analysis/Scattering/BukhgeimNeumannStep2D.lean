/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D
public import MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D

/-!
# One Step of the Bounded-Contrast Neumann Series (rung R3b)

The Cârstea–Wang Neumann operator for a bounded contrast `q` is
`S^q f = ∂ψ⁻¹ χ ∂̄ψ⁻¹(q f)` (phases `e^{∓2iσψ}` around the stationary point `z₀`), and the initial
correction is `B_{z₀} = ∂ψ⁻¹(χ (A - A(z₀)))` with `A = ∂̄⁻¹q`. Both have the shape
`∂⁻¹(e^{2iσψ} χ (∂̄⁻¹U - c))` with `U` bounded data on `D_ρ` and `c` a constant. This file bounds
that shape, uniformly in the centre `z₀` and in `U` beyond its sup bound `K`:

* `isDzSob_cutCauchy`: `χ (∂̄⁻¹U - c)` is in R2's class `IsDzSob`, with weak `∂`-derivative
  `∂χ (∂̄⁻¹U - c) + χ · B(1_{D_ρ} U)` (R1's `∂ ∂̄⁻¹ = B` on `D_ρ`, Beurling transform `B`);
* `eLpNorm_cutCauchy_deriv_le`: that derivative is in `L^b`, `b ≥ 2`, with explicit constant
  `cutDerivConst` (Beurling `L^b` bound `1.575 (b - 1)`, proved unconditionally for `b ≥ 2`);
* `ae_norm_step_le`: **sup bound** `supConst · |σ|^{-1/2}` for `b > 2` (R3a);
* `eLpNorm_step_le`: **`L²` bound** `sobConst · |σ|^{-6/11}` (R2);
* `ae_norm_step_le_mul`: contraction form `K κ_b |σ|^{-1/2}` (`c = 0`), so `S^q` is a contraction
  on `L^∞(D_ρ)` for large `|σ|`, with a constant independent of `z₀`.

Supporting: `cauchySup` (`‖∂̄⁻¹u‖_∞ ≤ (2 + |D_ρ|/π) ‖u‖_∞`), `L^b` bounds of functions bounded and
supported on the disc, integration by parts for `∂` against a compactly supported `C¹` cut-off.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008).
* E. Blåsten, O. Imanuvilov, M. Yamamoto, *Stability and uniqueness for a two-dimensional inverse
  boundary value problem for less regular potentials*, Inverse Probl. Imaging 9 (2015).
* C. Cârstea, J.-N. Wang, arXiv:2609.28046 (2026, unreviewed), Lemma 4.1 and Prop. 4.2: the
  Neumann operator and its bounds; here with the log-free sup rate of R3a.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D
open MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D
open MathlibExt.Analysis.BeurlingAhlfors

namespace MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

/-! ### Sup and `L^b` bounds on the disc -/

section Bounds
variable {ρ : ℝ}

/-- `|D_ρ|` as a real number. -/
def discVol (ρ : ℝ) : ℝ := (volume (disc ρ)).toReal

theorem discVol_nonneg (ρ : ℝ) : 0 ≤ discVol ρ := ENNReal.toReal_nonneg

theorem ofReal_discVol (ρ : ℝ) : ENNReal.ofReal (discVol ρ) = volume (disc ρ) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

/-- The sup bound of a Cauchy-type operator on `D_ρ`: `2 + |D_ρ|/π`. -/
def cauchySup (ρ : ℝ) : ℝ := 2 + π⁻¹ * discVol ρ

theorem cauchySup_nonneg (ρ : ℝ) : 0 ≤ cauchySup ρ := by
  have := discVol_nonneg ρ; unfold cauchySup; positivity

/-- **Cauchy-type operators map `L^∞(D_ρ)` to bounded functions**, at every point of `ℂ`:
`|K u (z)| ≤ cauchySup ρ · K` when `|u| ≤ K` a.e. on `D_ρ`. -/
theorem norm_kernelApply_le_of_ae_bound {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ)
    {u : ℂ → ℂ} {K : ℝ} (hK0 : 0 ≤ K) (hu : ∀ᵐ ζ ∂μD ρ, ‖u ζ‖ ≤ K) (z : ℂ) :
    ‖kernelApply (μD ρ) k u z‖ ≤ cauchySup ρ * K := by
  have hu' : ∀ᵐ ζ ∂μD ρ, ‖u ζ‖ₑ ≤ (K.toNNReal : ℝ≥0) := by
    filter_upwards [hu] with ζ h
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    simpa [Real.coe_toNNReal _ hK0] using h
  have h := enorm_kernelApply_le_of_isCauchyType hk ρ one_pos hu' z
  refine norm_le_of_enorm_le (mul_nonneg (cauchySup_nonneg ρ) hK0) (h.trans (le_of_eq ?_))
  have hv := discVol_nonneg ρ
  rw [← ofReal_discVol, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show ((K.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K from rfl,
    ← ENNReal.ofReal_mul hK0, cauchySup]
  congr 1; ring

/-- A function supported in `D_ρ` and bounded by `C` has `‖v‖_{L^b} ≤ |D_ρ|^{1/b} C`. -/
theorem eLpNorm_le_of_bound_disc {v : ℂ → ℂ} (hv : AEStronglyMeasurable v)
    (hs : ∀ z ∉ disc ρ, v z = 0) {C : ℝ} (hC : ∀ᵐ z ∂μD ρ, ‖v z‖ ≤ C) {b : ℝ} (hb : 0 < b) :
    eLpNorm v (ENNReal.ofReal b) volume ≤ ENNReal.ofReal (discVol ρ ^ b⁻¹ * C) := by
  have hsupp : Function.support v ⊆ disc ρ := fun z hz => by
    by_contra h; exact hz (hs z h)
  rw [← eLpNorm_restrict_eq_of_support_subset hv hsupp]
  refine (eLpNorm_le_of_ae_bound hv.restrict hC).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hb.le, ← ofReal_discVol,
    ENNReal.ofReal_rpow_of_nonneg (discVol_nonneg ρ) (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (discVol_nonneg ρ) _)]

end Bounds

/-! ### `χ (∂̄⁻¹ u - c)` is weak `∂`-Sobolev data -/

section Cut
variable {ρ r : ℝ} {χ : ℂ → ℂ}

theorem integral_dz_eq_zero (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∫ z, dz χ z = 0 := by
  have hcont : ∀ v, Continuous fun z => fderiv ℝ χ z v := fun v =>
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : ∀ v, Integrable fun z => fderiv ℝ χ z v := fun v =>
    (hcont v).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  simp only [dz]
  rw [integral_const_mul, integral_sub (hi 1) ((hi I).const_mul I), integral_const_mul,
    integral_fderiv_apply_eq_zero hχ hc, integral_fderiv_apply_eq_zero hχ hc]
  simp

/-- Integration by parts in `∂`: `∫ χ ∂φ = -∫ (∂χ) φ` for `χ, φ ∈ C¹_c`. -/
theorem integral_mul_dz_eq_neg {φ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hφ : ContDiff ℝ 1 φ) :
    ∫ z, χ z * dz φ z = -∫ z, dz χ z * φ z := by
  have hψ : ContDiff ℝ 1 (fun z => χ z * φ z) := hχ.mul hφ
  have h0 := integral_dz_eq_zero hψ hχc.mul_right
  have hprod : ∀ z, dz (fun w => χ w * φ w) z = χ z * dz φ z + φ z * dz χ z := fun z =>
    dz_mul ((hχ.differentiable one_ne_zero) z) ((hφ.differentiable one_ne_zero) z)
  simp_rw [hprod] at h0
  have i1 : Integrable (fun z => χ z * dz φ z) :=
    (hχ.continuous.mul (continuous_dz hφ)).integrable_of_hasCompactSupport hχc.mul_right
  have i2 : Integrable (fun z => φ z * dz χ z) :=
    (hφ.continuous.mul (continuous_dz hχ)).integrable_of_hasCompactSupport
      (hχc.mono' fun z hz => by by_contra h; exact hz (dz_eq_zero_of_notMem h)).mul_left
  rw [integral_add i1 i2] at h0
  rw [show (fun z => dz χ z * φ z) = fun z => φ z * dz χ z from by ext z; ring]
  linear_combination h0

theorem tsupport_subset_closedBall (hχs : ∀ z, r < ‖z‖ → χ z = 0) :
    tsupport χ ⊆ Metric.closedBall 0 r := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hz (hχs z h)

theorem hasCompactSupport_of_eq_zero (hχs : ∀ z, r < ‖z‖ → χ z = 0) : HasCompactSupport χ :=
  (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_subset_closedBall hχs)

theorem dz_eq_zero_of_lt (hχs : ∀ z, r < ‖z‖ → χ z = 0) {z : ℂ} (hz : r < ‖z‖) : dz χ z = 0 :=
  dz_eq_zero_of_notMem fun h => by
    have := tsupport_subset_closedBall hχs h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith

theorem aestronglyMeasurable_of_restrict_disc {v : ℂ → ℂ} (hv : AEStronglyMeasurable v (μD ρ))
    (hs : ∀ z ∉ disc ρ, v z = 0) : AEStronglyMeasurable v volume := by
  have e : v = (disc ρ).indicator v := by
    ext z; by_cases h : z ∈ disc ρ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hs z h]
  rw [e]
  exact (aestronglyMeasurable_indicator_iff measurableSet_ball).2 hv

theorem notMem_disc_lt (hrρ : r < ρ) {z : ℂ} (hz : z ∉ disc ρ) : r < ‖z‖ := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hz; linarith

theorem exists_bound_of_eq_zero {P : ℂ → ℂ} (hP : Continuous P) (hPs : ∀ z, r < ‖z‖ → P z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖P z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_closedBall hP r
  refine ⟨C, hC0, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ r
  · exact hC z hz
  · rw [hPs z (lt_of_not_ge hz), norm_zero]; exact hC0

/-- **The cut-off Cauchy transform is weak `∂`-Sobolev data** (rung R3b). For a smooth `χ`
vanishing outside `{|z| ≤ r}`, `r < ρ`, a bounded `U ∈ L²(D_ρ)` and any constant `c`, the function
`χ (∂̄⁻¹U - c)` satisfies `IsDzSob ρ` with weak derivative `(∂χ)(∂̄⁻¹U - c) + χ B Ũ`
(`B` the Beurling transform, `Ũ` the zero extension; rung R1). With `c = 0` this is the inner
factor of the Neumann operator `S^q`; with `U = q` and `c = ∂̄⁻¹q(z₀)` it is the initial
correction of the CGO series. -/
theorem isDzSob_cutCauchy (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) (c : ℂ) :
    IsDzSob ρ (fun z => χ z * (cauchyT ρ (U : ℂ → ℂ) z - c))
      (fun z => dz χ z * (cauchyT ρ (U : ℂ → ℂ) z - c) +
        χ z * beurlingTransform ((disc ρ).indicator (U : ℂ → ℂ)) z) := by
  set A := cauchyT ρ (U : ℂ → ℂ)
  set Bu := beurlingTransform ((disc ρ).indicator (U : ℂ → ℂ))
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hχc := hasCompactSupport_of_eq_zero hχs
  have hA : ∀ z, ‖A z‖ ≤ cauchySup ρ * K := fun z =>
    norm_kernelApply_le_of_ae_bound isCauchyType_cauchyKernel ρ hK0 hK z
  have hAm : AEStronglyMeasurable A (μD ρ) := aestronglyMeasurable_cauchyT (Lp.memLp U)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_eq_zero hχ.continuous hχs
  obtain ⟨C', hC'0, hC'⟩ := exists_bound_of_eq_zero (continuous_dz hχ1)
    (fun z hz => dz_eq_zero_of_lt hχs hz)
  have hR1 := dbarInv_weakDerivs_of_bound U hK (b := 2) le_rfl
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2] at hR1
  obtain ⟨hBu, -, hweak⟩ := hR1
  have hAc : ∀ z, ‖A z - c‖ ≤ cauchySup ρ * K + ‖c‖ := fun z =>
    (norm_sub_le _ _).trans (by linarith [hA z])
  refine ⟨aestronglyMeasurable_of_restrict_disc
      (hχ.continuous.aestronglyMeasurable.mul (hAm.sub aestronglyMeasurable_const))
      (fun z hz => by rw [hχs z (notMem_disc_lt hrρ hz), zero_mul]),
    ⟨C * (cauchySup ρ * K + ‖c‖), fun z => by
      rw [norm_mul]; exact mul_le_mul (hC z) (hAc z) (norm_nonneg _) hC0⟩,
    ⟨r, hrρ, fun z hz => ⟨by rw [hχs z hz, zero_mul],
      by rw [hχs z hz, dz_eq_zero_of_lt hχs hz]; ring⟩⟩, ?_, ?_⟩
  · -- `L²`
    have m1 : MemLp (fun z => dz χ z * (A z - c)) 2 := by
      refine memLp_of_bound_of_eq_zero (u := fun z => dz χ z * (A z - c)) (r := r)
        (aestronglyMeasurable_of_restrict_disc
        ((continuous_dz hχ1).aestronglyMeasurable.mul (hAm.sub aestronglyMeasurable_const))
        (fun z hz => by rw [dz_eq_zero_of_lt hχs (notMem_disc_lt hrρ hz), zero_mul]))
        (fun z hz => by rw [dz_eq_zero_of_lt hχs hz, zero_mul])
        (C := C' * (cauchySup ρ * K + ‖c‖)) (fun z => ?_) 2
      rw [norm_mul]; exact mul_le_mul (hC' z) (hAc z) (norm_nonneg _) hC'0
    have m2 : MemLp (fun z => χ z * Bu z) 2 := by
      refine (hBu.const_mul (C : ℂ)).of_le
        (hχ.continuous.aestronglyMeasurable.mul hBu.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
    exact m1.add m2
  · -- the weak identity
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    set ψ : ℂ → ℂ := fun z => χ z * φ z
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.mul hφ
    have hψc : HasCompactSupport ψ := hχc.mul_right
    have hψs : tsupport ψ ⊆ disc ρ := fun z hz => by
      have := tsupport_subset_closedBall hχs (tsupport_mul_subset_left hz)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hE1 := (hweak ψ hψ hψc hψs).2
    have hE1' : ∫ z, A z * dz ψ z ∂μD ρ = -∫ z, Bu z * ψ z ∂μD ρ := by
      rw [← hE1]
      refine integral_congr_ae ?_
      filter_upwards [dbarInv_ae_eq (ρ := ρ) U] with z hz
      rw [hz]; rfl
    have hdzψ : ∀ z, dz ψ z = χ z * dz φ z + φ z * dz χ z := fun z =>
      dz_mul ((hχ1.differentiable one_ne_zero) z) ((hφ1.differentiable one_ne_zero) z)
    have hE2 := integral_mul_dz_eq_neg hχ1 hχc hφ1
    -- integrability on `D_ρ` (finite measure, bounded integrands)
    obtain ⟨Dφ, hDφ0, hDφ⟩ := exists_bound_closedBall (continuous_dz hφ1) ρ
    obtain ⟨Φ, hΦ0, hΦ⟩ := exists_bound_closedBall hφ1.continuous ρ
    have hball : ∀ᵐ z ∂μD ρ, ‖z‖ ≤ ρ := by
      filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (disc ρ))] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    have iA1 : Integrable (fun z => A z * (χ z * dz φ z)) (μD ρ) := by
      refine Integrable.of_bound
        (hAm.mul (hχ.continuous.mul (continuous_dz hφ1)).aestronglyMeasurable)
        (cauchySup ρ * K * (C * Dφ)) ?_
      filter_upwards [hball] with z hz
      rw [norm_mul, norm_mul]
      exact mul_le_mul (hA z) (mul_le_mul (hC z) (hDφ z hz) (norm_nonneg _) hC0)
        (by positivity) (by have := cauchySup_nonneg ρ; positivity)
    have iA2 : Integrable (fun z => A z * (φ z * dz χ z)) (μD ρ) := by
      refine Integrable.of_bound
        (hAm.mul (hφ1.continuous.mul (continuous_dz hχ1)).aestronglyMeasurable)
        (cauchySup ρ * K * (Φ * C')) ?_
      filter_upwards [hball] with z hz
      rw [norm_mul, norm_mul]
      exact mul_le_mul (hA z) (mul_le_mul (hΦ z hz) (hC' z) (norm_nonneg _) hΦ0)
        (by positivity) (by have := cauchySup_nonneg ρ; positivity)
    have hsplit : ∫ z, A z * dz ψ z ∂μD ρ =
        ∫ z, A z * (χ z * dz φ z) ∂μD ρ + ∫ z, A z * (φ z * dz χ z) ∂μD ρ := by
      simp_rw [hdzψ, mul_add]
      exact integral_add iA1 iA2
    have hvan : ∀ {w : ℂ → ℂ}, (∀ z, r < ‖z‖ → w z = 0) → ∫ z, w z ∂μD ρ = ∫ z, w z :=
      fun hw => integral_disc_eq_integral fun z hz => hw z (notMem_disc_lt hrρ hz)
    have iC1 : Integrable (fun z => χ z * dz φ z) (μD ρ) :=
      ((hχ.continuous.mul (continuous_dz hφ1)).integrable_of_hasCompactSupport
        hχc.mul_right).restrict
    have iC2 : Integrable (fun z => dz χ z * φ z) (μD ρ) :=
      (((continuous_dz hχ1).mul hφ1.continuous).integrable_of_hasCompactSupport
        hφc.mul_left).restrict
    have iB : Integrable (fun z => Bu z * ψ z) (μD ρ) := by
      have := ((hBu.restrict (disc ρ)).integrable one_le_two).bdd_mul
        (hψ.continuous.aestronglyMeasurable) (c := C * Φ) (by
          filter_upwards [hball] with z hz
          rw [norm_mul]; exact mul_le_mul (hC z) (hΦ z hz) (norm_nonneg _) hC0)
      simpa [mul_comm] using this
    -- assemble on `D_ρ`
    rw [← hvan (w := fun z => χ z * (A z - c) * dz φ z)
        (fun z hz => by rw [hχs z hz]; ring),
      ← hvan (w := fun z => (dz χ z * (A z - c) + χ z * Bu z) * φ z)
        (fun z hz => by rw [hχs z hz, dz_eq_zero_of_lt hχs hz]; ring)]
    have hE2' : ∫ z, χ z * dz φ z ∂μD ρ = -∫ z, dz χ z * φ z ∂μD ρ := by
      rw [hvan (fun z hz => by rw [hχs z hz, zero_mul]),
        hvan (fun z hz => by rw [dz_eq_zero_of_lt hχs hz, zero_mul]), hE2]
    have eL : ∫ z, χ z * (A z - c) * dz φ z ∂μD ρ =
        ∫ z, A z * (χ z * dz φ z) ∂μD ρ - c * ∫ z, χ z * dz φ z ∂μD ρ := by
      rw [← integral_const_mul, ← integral_sub iA1 (iC1.const_mul c)]
      congr 1; ext z; ring
    have eR : ∫ z, (dz χ z * (A z - c) + χ z * Bu z) * φ z ∂μD ρ =
        ∫ z, A z * (φ z * dz χ z) ∂μD ρ - c * ∫ z, dz χ z * φ z ∂μD ρ +
          ∫ z, Bu z * ψ z ∂μD ρ := by
      have i3 : Integrable (fun z => A z * (φ z * dz χ z) - c * (dz χ z * φ z)) (μD ρ) :=
        iA2.sub (iC2.const_mul c)
      rw [← integral_const_mul, ← integral_sub iA2 (iC2.const_mul c), ← integral_add i3 iB]
      congr 1; ext z; simp only [ψ]; ring
    rw [eL, eR, hE2']
    linear_combination hE1' - hsplit

end Cut

/-! ### The Neumann step and the initial correction: sup and `L²` bounds -/

section Step
variable {ρ r : ℝ} {χ : ℂ → ℂ} {σ : ℝ}

/-- The `L^b` bound of the weak `∂`-derivative of `χ (∂̄⁻¹U - c)`, for `‖χ‖ ≤ Cχ`, `‖∂χ‖ ≤ C'χ`,
`|U| ≤ K`: `|D_ρ|^{1/b} (C'χ (cauchySup ρ · K + |c|) + Cχ · 1.575 (b - 1) · K)`. -/
def cutDerivConst (ρ b Cχ C'χ K : ℝ) (c : ℂ) : ℝ :=
  discVol ρ ^ b⁻¹ * (C'χ * (cauchySup ρ * K + ‖c‖) + Cχ * ((1575 / 1000 : ℝ) * (b - 1)) * K)

theorem cutDerivConst_nonneg {ρ b Cχ C'χ K : ℝ} (c : ℂ) (hb : 1 ≤ b) (hCχ : 0 ≤ Cχ)
    (hC'χ : 0 ≤ C'χ) (hK : 0 ≤ K) : 0 ≤ cutDerivConst ρ b Cχ C'χ K c := by
  have := discVol_nonneg ρ; have := cauchySup_nonneg ρ
  have hb' : 0 ≤ b - 1 := by linarith
  unfold cutDerivConst; positivity

theorem eLpNorm_cutCauchy_deriv_le (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) (c : ℂ) {Cχ C'χ : ℝ} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 ≤ b) :
    eLpNorm (fun z => dz χ z * (cauchyT ρ (U : ℂ → ℂ) z - c) +
        χ z * beurlingTransform ((disc ρ).indicator (U : ℂ → ℂ)) z) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal (cutDerivConst ρ b Cχ C'χ K c) := by
  set A := cauchyT ρ (U : ℂ → ℂ)
  set Bu := beurlingTransform ((disc ρ).indicator (U : ℂ → ℂ))
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hA : ∀ z, ‖A z‖ ≤ cauchySup ρ * K := fun z =>
    norm_kernelApply_le_of_ae_bound isCauchyType_cauchyKernel ρ hK0 hK z
  have hAm : AEStronglyMeasurable A (μD ρ) := aestronglyMeasurable_cauchyT (Lp.memLp U)
  obtain ⟨hBu, hBuN, -⟩ := dbarInv_weakDerivs_of_bound U hK hb
  have hb1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hb0 : 0 < b := by linarith
  have m1 : AEStronglyMeasurable (fun z => dz χ z * (A z - c)) volume :=
    aestronglyMeasurable_of_restrict_disc
      ((continuous_dz hχ1).aestronglyMeasurable.mul (hAm.sub aestronglyMeasurable_const))
      (fun z hz => by rw [dz_eq_zero_of_lt hχs (notMem_disc_lt hrρ hz), zero_mul])
  have m2 : AEStronglyMeasurable (fun z => χ z * Bu z) volume :=
    hχ.continuous.aestronglyMeasurable.mul hBu.aestronglyMeasurable
  refine (eLpNorm_add_le hb1).trans ?_
  have b1 : eLpNorm (fun z => dz χ z * (A z - c)) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal (discVol ρ ^ b⁻¹ * (C'χ * (cauchySup ρ * K + ‖c‖))) := by
    refine eLpNorm_le_of_bound_disc m1
      (fun z hz => by rw [dz_eq_zero_of_lt hχs (notMem_disc_lt hrρ hz), zero_mul])
      (Eventually.of_forall fun z => ?_) hb0
    rw [norm_mul]
    exact mul_le_mul (hC'χ z) ((norm_sub_le _ _).trans (by linarith [hA z])) (norm_nonneg _)
      hC'χ0
  have hUi : eLpNorm ((disc ρ).indicator (U : ℂ → ℂ)) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal (discVol ρ ^ b⁻¹ * K) := by
    refine eLpNorm_le_of_bound_disc
      ((aestronglyMeasurable_indicator_iff measurableSet_ball).2 (Lp.aestronglyMeasurable U))
      (fun z hz => indicator_of_notMem hz _) ?_ hb0
    filter_upwards [hK, ae_restrict_mem (measurableSet_ball : MeasurableSet (disc ρ))]
      with z hz hzD
    rw [indicator_of_mem hzD]; exact hz
  have b2 : eLpNorm (fun z => χ z * Bu z) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal (Cχ * ((1575 / 1000 : ℝ) * (b - 1)) * (discVol ρ ^ b⁻¹ * K)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul m2 (g := Bu) (c := Cχ)
      (Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCχ z) (norm_nonneg _)) _).trans ?_
    have hb' : 0 ≤ b - 1 := by linarith
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCχ0, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine hBuN.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hUi _
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  have hb' : 0 ≤ b - 1 := by linarith
  have := discVol_nonneg ρ; have := cauchySup_nonneg ρ
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), cutDerivConst]
  congr 1; ring

/-- **Sup bound of one Neumann step** (and of the initial correction, `c = A(z₀)`): for a.e.
`z ∈ D_ρ`, `|∂⁻¹(e^{2iσψ} χ (∂̄⁻¹U - c))(z)| ≤ supConst ρ b M N · |σ|^{-1/2}` with
`M = Cχ (cauchySup ρ · K + |c|)`, `N = cutDerivConst ρ b Cχ C'χ K c`, any `b > 2`, every `z₀`.
`U` is arbitrary bounded data on `D_ρ`, in particular `e^{-2iσψ} q f` (inner phase, contrast and
previous iterate), so the constant is independent of the centre and of the phase parameter. -/
theorem ae_norm_step_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) (c : ℂ) {Cχ C'χ : ℝ} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) (hσ : σ ≠ 0) (z₀ : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖kernelApply (μD ρ) conjCauchyKernel
        (fun ζ => bukhgeimPhase z₀ σ ζ * (χ ζ * (cauchyT ρ (U : ℂ → ℂ) ζ - c))) z‖ ≤
      supConst ρ b (Cχ * (cauchySup ρ * K + ‖c‖)) (cutDerivConst ρ b Cχ C'χ K c) *
        |σ| ^ (-(1 / 2 : ℝ)) := by
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hA : ∀ z, ‖cauchyT ρ (U : ℂ → ℂ) z‖ ≤ cauchySup ρ * K := fun z =>
    norm_kernelApply_le_of_ae_bound isCauchyType_cauchyKernel ρ hK0 hK z
  refine ae_norm_conjCauchyT_phase_le hρ (isDzSob_cutCauchy hrρ hχ hχs U hK0 hK c)
    (fun ζ => ?_) hb (cutDerivConst_nonneg c (by linarith) hCχ0 hC'χ0 hK0)
    (eLpNorm_cutCauchy_deriv_le hrρ hχ hχs U hK0 hK c hCχ hC'χ hb.le) hσ z₀
  rw [norm_mul]
  exact mul_le_mul (hCχ ζ) ((norm_sub_le _ _).trans (by linarith [hA ζ])) (norm_nonneg _) hCχ0

/-- **`L²` bound of one Neumann step** (R2's rate): for `|σ| ≥ 1`,
`‖∂⁻¹(e^{2iσψ} χ (∂̄⁻¹U - c))‖_{L²(D_ρ)} ≤ sobConst ρ M N₂ · |σ|^{-6/11}` with
`M = Cχ (cauchySup ρ · K + |c|)`, `N₂ = cutDerivConst ρ 2 Cχ C'χ K c`, every `z₀`. -/
theorem eLpNorm_step_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) (c : ℂ) {Cχ C'χ : ℝ} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (kernelApply (μD ρ) conjCauchyKernel
        (fun ζ => bukhgeimPhase z₀ σ ζ * (χ ζ * (cauchyT ρ (U : ℂ → ℂ) ζ - c)))) 2 (μD ρ) ≤
      ENNReal.ofReal (sobConst ρ (Cχ * (cauchySup ρ * K + ‖c‖)) (cutDerivConst ρ 2 Cχ C'χ K c) *
        |σ| ^ (-(6 / 11 : ℝ))) := by
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hA : ∀ z, ‖cauchyT ρ (U : ℂ → ℂ) z‖ ≤ cauchySup ρ * K := fun z =>
    norm_kernelApply_le_of_ae_bound isCauchyType_cauchyKernel ρ hK0 hK z
  have hN := eLpNorm_cutCauchy_deriv_le hrρ hχ hχs U hK0 hK c hCχ hC'χ (b := 2) le_rfl
  rw [show ENNReal.ofReal 2 = 2 by simp] at hN
  refine eLpNorm_conjCauchyT_phase_le_of_isDzSob hρ (isDzSob_cutCauchy hrρ hχ hχs U hK0 hK c)
    (fun ζ => ?_) (cutDerivConst_nonneg c one_le_two hCχ0 hC'χ0 hK0) hN hσ1 z₀
  rw [norm_mul]
  exact mul_le_mul (hCχ ζ) ((norm_sub_le _ _).trans (by linarith [hA ζ])) (norm_nonneg _) hCχ0

/-- `supConst` is linear: `supConst ρ b (K a) (K d) = K · supConst ρ b a d`. -/
theorem supConst_mul (ρ b K a d : ℝ) : supConst ρ b (K * a) (K * d) = K * supConst ρ b a d := by
  unfold supConst; ring

/-- With `c = 0`, the derivative constant is linear in the data bound `K`. -/
theorem cutDerivConst_zero (ρ b Cχ C'χ K : ℝ) :
    cutDerivConst ρ b Cχ C'χ K 0 = K * cutDerivConst ρ b Cχ C'χ 1 0 := by
  unfold cutDerivConst; simp only [norm_zero, add_zero]; ring

/-- **Contraction form** of the sup bound (`c = 0`): `|S U| ≤ K · κ_b · |σ|^{-1/2}` with
`κ_b = supConst ρ b (Cχ cauchySup ρ) (cutDerivConst ρ b Cχ C'χ 1 0)`, independent of `U`, `z₀`,
`σ`. With `U = e^{-2iσψ} q f`, `K = sup|q| · sup|f|`, this makes `S^q` a contraction on `L^∞(D_ρ)`
once `|σ|^{1/2} > 2 κ_b sup|q|`. -/
theorem ae_norm_step_le_mul (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) {Cχ C'χ : ℝ} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) (hσ : σ ≠ 0) (z₀ : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖kernelApply (μD ρ) conjCauchyKernel
        (fun ζ => bukhgeimPhase z₀ σ ζ * (χ ζ * cauchyT ρ (U : ℂ → ℂ) ζ)) z‖ ≤
      K * supConst ρ b (Cχ * cauchySup ρ) (cutDerivConst ρ b Cχ C'χ 1 0) *
        |σ| ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [ae_norm_step_le hρ hrρ hχ hχs U hK0 hK 0 hCχ hC'χ hb hσ z₀] with z hz
  simp only [sub_zero, norm_zero, add_zero] at hz
  rw [cutDerivConst_zero, show Cχ * (cauchySup ρ * K) = K * (Cχ * cauchySup ρ) by ring,
    supConst_mul] at hz
  exact hz

end Step

end MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

end
