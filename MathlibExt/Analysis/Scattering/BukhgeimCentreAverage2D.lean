/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

/-!
# Centre-averaged Bukhgeim moments (DT closure link 5, rung L2a)

The `L^∞` (and `L^p`) uniqueness proofs for the two-dimensional Schrödinger/Helmholtz inverse
problem (Blåsten–Imanuvilov–Yamamoto 2015, Blåsten–Tzou–Wang 2017, Cârstea–Wang 2026) do not
bound the CGO remainder pairing pointwise in the stationary point `z₀`. They bound it after
averaging over `z₀`, typically in `L²(dz₀)` on a ball. The pointwise interface of rung R1,
`ae_eq_zero_of_bukhgeimMoment_isLittleO`, asks for `o(1/a)` uniformly in `z₀`; this file
weakens it to averaged forms that those proofs feed.

* `chirp_sub_sub`, `bukhgeimMoment_eq_twisted`: phase algebra. The chirp centred at `z₀`
  factors as `chirp(z) chirp(z₀) e^{-2π i a (x y₀ + x₀ y)}`, so the Bukhgeim moment is a
  chirp-twisted Fourier transform of `q`, evaluated at `a (y₀, x₀)`.
* `continuous_bukhgeimMoment`: the moment is continuous in `z₀` for `q ∈ L¹`.
* `centreAvg`, `norm_centreAvg_le`, `integral_mul_bukhgeimMoment_eq`: the centre average
  `E_a φ (z) = ∫ φ(z₀) e^{2π i a (x - x₀)(y - y₀)} dz₀` of a general `φ ∈ L¹(ℝ²)`, its `L¹ → L^∞`
  bound, and the Fubini swap `∫ φ M_a = ∫ q E_a φ`.
* `ae_eq_zero_of_integral_mul_bukhgeimMoment_tendsto`: averaged interface. If
  `a ∫ φ₁(x₀) φ₂(y₀) M_a(z₀) dz₀ → 0` for all product test functions, then `q = 0`.
* `ae_eq_zero_of_setIntegral_norm_bukhgeimMoment_isLittleO` (`L¹(dz₀)` on balls) and
  `ae_eq_zero_of_setIntegral_sq_bukhgeimMoment_isLittleO` (`L²(dz₀)` on balls).
* `ae_eq_zero_of_remainder_sq_isLittleO`: the form the `L^∞` remainder estimates feed. If `q`
  is orthogonal to every perturbed product `chirp · (1 + ρ)` and the remainder pairings are
  `o(1/a)` in `L²(dz₀)` on every ball, then `q = 0`.

## References

* E. Blåsten, O. Yu. Imanuvilov, M. Yamamoto, *Stability and uniqueness for a two-dimensional
  inverse boundary value problem for less regular potentials*, Inverse Probl. Imaging 9 (2015),
  709-723 (arXiv:1504.02207).
* C. I. Cârstea, J.-N. Wang, arXiv:2609.28046 (2026).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D

open MeasureTheory Real Filter Topology Complex
open scoped FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

/-! ### Phase algebra -/

/-- The chirp centred at `(x₀, y₀)` factors into the two uncentred chirps and a linear phase. -/
theorem chirp_sub_sub (a x y x₀ y₀ : ℝ) :
    chirp a (x - x₀) (y - y₀) =
      chirp a x y * chirp a x₀ y₀ *
        Complex.exp (((-(2 * π * a * (x * y₀ + x₀ * y)) : ℝ) : ℂ) * I) := by
  simp only [chirp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The Bukhgeim moment is a twisted Fourier transform.** -/
theorem bukhgeimMoment_eq_twisted (q : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    bukhgeimMoment q a z₀ = chirp a z₀.1 z₀.2 *
      ∫ z, q z * chirp a z.1 z.2 *
        Complex.exp (((-(2 * π * a * (z.1 * z₀.2 + z₀.1 * z.2)) : ℝ) : ℂ) * I) := by
  rw [bukhgeimMoment, ← integral_const_mul]
  congr 1; ext z; rw [chirp_sub_sub]; ring

/-- The chirp is unimodular, so the phase factor in `bukhgeimMoment_eq_twisted` drops out of
norms. -/
theorem norm_bukhgeimMoment_eq_twisted (q : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    ‖bukhgeimMoment q a z₀‖ = ‖∫ z, q z * chirp a z.1 z.2 *
        Complex.exp (((-(2 * π * a * (z.1 * z₀.2 + z₀.1 * z.2)) : ℝ) : ℂ) * I)‖ := by
  rw [bukhgeimMoment_eq_twisted, norm_mul, norm_chirp, one_mul]

/-! ### Regularity of the moment in the centre -/

theorem continuous_chirp_centred (a : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => chirp a (p.2.1 - p.1.1) (p.2.2 - p.1.2)) := by
  unfold chirp; fun_prop

/-- The Bukhgeim moment of an integrable `q` is continuous in the centre `z₀`. -/
theorem continuous_bukhgeimMoment {q : ℝ × ℝ → ℂ} (hq : Integrable q) (a : ℝ) :
    Continuous (bukhgeimMoment q a) := by
  change Continuous fun z₀ : ℝ × ℝ => ∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)
  refine continuous_of_dominated (bound := fun z => ‖q z‖) ?_ ?_ hq.norm ?_
  · intro z₀
    have hc : Continuous fun z : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
      unfold chirp; fun_prop
    exact hq.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · intro z₀
    exact Eventually.of_forall fun z => by rw [norm_mul, norm_chirp, mul_one]
  · exact Eventually.of_forall fun z => by unfold chirp; fun_prop

/-! ### The centre average of a general `L¹` weight -/

/-- The **centre average** `E_a φ (z) = ∫ φ(z₀) e^{2π i a (x - x₀)(y - y₀)} dz₀`. For a product
`φ₁ ⊗ φ₂` it is R1's `chirpAvg` (`centreAvg_tensor`). -/
def centreAvg (a : ℝ) (φ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ z₀, φ z₀ * chirp a (z.1 - z₀.1) (z.2 - z₀.2)

/-- `L¹ → L^∞` bound for the centre average. -/
theorem norm_centreAvg_le (a : ℝ) (φ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ‖centreAvg a φ z‖ ≤ ∫ z₀, ‖φ z₀‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext z₀; rw [norm_mul, norm_chirp, mul_one]

theorem centreAvg_tensor {φ₁ φ₂ : ℝ → ℂ} (hi₁ : Integrable φ₁) (hi₂ : Integrable φ₂) (a : ℝ)
    (z : ℝ × ℝ) :
    centreAvg a (fun z₀ => φ₁ z₀.1 * φ₂ z₀.2) z = chirpAvg a φ₁ φ₂ z.1 z.2 := by
  have hψ : Integrable (fun z₀ : ℝ × ℝ => φ₁ z₀.1 * φ₂ z₀.2) (volume.prod volume) :=
    hi₁.mul_prod hi₂
  have hc : Continuous fun z₀ : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
    unfold chirp; fun_prop
  have hz : Integrable (fun z₀ : ℝ × ℝ => φ₁ z₀.1 * φ₂ z₀.2 * chirp a (z.1 - z₀.1) (z.2 - z₀.2))
      (volume.prod volume) :=
    (hψ.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  rw [centreAvg, Measure.volume_eq_prod, integral_prod _ hz, chirpAvg]

/-- **Fubini swap.** Averaging Bukhgeim moments against a weight `φ ∈ L¹(dz₀)` is pairing `q`
with the centre average of `φ`. -/
theorem integral_mul_bukhgeimMoment_eq {q φ : ℝ × ℝ → ℂ} (hq : Integrable q)
    (hφ : Integrable φ) (a : ℝ) :
    ∫ z₀, φ z₀ * bukhgeimMoment q a z₀ = ∫ z, q z * centreAvg a φ z := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ × ℝ → ℂ, F = fun z₀ z =>
      φ z₀ * (q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)) := ⟨_, rfl⟩
  have hjoint : Integrable (Function.uncurry F)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
    have hprod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => φ p.1 * q p.2)
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := hφ.mul_prod hq
    have h2 := hprod.bdd_mul (c := 1) (continuous_chirp_centred a).aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_chirp _ _ _).le)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    rcases p with ⟨z₀, z⟩
    rw [hF]; simp only [Function.uncurry_apply_pair]; ring
  have hL : ∀ z₀ : ℝ × ℝ, φ z₀ * bukhgeimMoment q a z₀ = ∫ z, F z₀ z := by
    intro z₀; rw [hF, bukhgeimMoment, integral_const_mul]
  have hR : ∀ z : ℝ × ℝ, q z * centreAvg a φ z = ∫ z₀, F z₀ z := by
    intro z
    rw [centreAvg, ← integral_const_mul, hF]
    congr 1; ext z₀; ring
  simp_rw [hL, hR]
  exact integral_integral_swap hjoint

/-! ### Averaged uniqueness interfaces -/

/-- **Averaged Bukhgeim interface.** If the scaled averages `a ∫ φ₁(x₀) φ₂(y₀) M_a(z₀) dz₀` of
the Bukhgeim moments tend to zero for every pair of test functions, then `q = 0` a.e. No
pointwise control of `M_a(z₀)` is needed. -/
theorem ae_eq_zero_of_integral_mul_bukhgeimMoment_tendsto {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    (h : ∀ φ₁ φ₂ : ℝ → ℝ, IsTest φ₁ → IsTest φ₂ →
      Tendsto (fun a : ℝ => (a : ℂ) *
        ∫ z₀ : ℝ × ℝ, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀) atTop (𝓝 0)) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_tensor_eq_zero hq fun φ₁ φ₂ t₁ t₂ => ?_
  set Φ₁ : ℝ → ℂ := fun x => (φ₁ x : ℂ)
  set Φ₂ : ℝ → ℂ := fun x => (φ₂ x : ℂ)
  have hc₁ : Continuous Φ₁ := Complex.continuous_ofReal.comp t₁.1.continuous
  have hc₂ : Continuous Φ₂ := Complex.continuous_ofReal.comp t₂.1.continuous
  obtain ⟨B₁, hB₁⟩ := t₁.bound
  set Iav : ℝ → ℂ := fun a => ∫ z₀ : ℝ × ℝ, Φ₁ z₀.1 * Φ₂ z₀.2 * bukhgeimMoment q a z₀
  have hA : Tendsto (fun a : ℝ => (a : ℂ) * Iav a) atTop (𝓝 0) := h φ₁ φ₂ t₁ t₂
  have hB : Tendsto (fun a : ℝ => (a : ℂ) * Iav a) atTop
      (𝓝 (∫ z : ℝ × ℝ, q z * (Φ₁ z.1 * Φ₂ z.2))) := by
    have heq : ∀ a : ℝ, (a : ℂ) * Iav a = ∫ z, q z * ((a : ℂ) * chirpAvg a Φ₁ Φ₂ z.1 z.2) := by
      intro a
      simp only [Iav]
      rw [integral_mul_bukhgeimMoment hq t₁.integrable_ofReal t₂.integrable_ofReal a,
        ← integral_const_mul]
      congr 1; ext z; ring
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖q z‖ * (B₁ * ∫ t, ‖𝓕 Φ₂ t‖)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact hq.aestronglyMeasurable.mul
        (continuous_chirpAvg_uncurry ha hc₁ hB₁ t₂.integrable_fourier).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with a ha
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_chirpAvg_le ha hB₁ t₂.integrable_fourier z.1 z.2) (norm_nonneg _)
    · exact hq.norm.mul_const _
    · refine Eventually.of_forall fun z => ?_
      exact (tendsto_chirpAvg hc₁ hB₁ hc₂ t₂.integrable_ofReal t₂.integrable_fourier
        z.1 z.2).const_mul (q z)
  have := tendsto_nhds_unique hB hA
  rw [← this]
  congr 1; ext z; ring

/-- Continuous real functions are integrable on closed balls of `ℝ²`. -/
theorem integrableOn_closedBall_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Metric.closedBall (0 : ℝ × ℝ) R) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Product test functions vanish off a closed ball. -/
theorem tensor_eq_zero_of_notMem_closedBall {φ₁ φ₂ : ℝ → ℝ} {R₁ R₂ : ℝ}
    (hR₁ : ∀ x, R₁ < ‖x‖ → φ₁ x = 0) (hR₂ : ∀ x, R₂ < ‖x‖ → φ₂ x = 0) {z₀ : ℝ × ℝ}
    (hz : z₀ ∉ Metric.closedBall (0 : ℝ × ℝ) (max R₁ R₂)) :
    (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def, lt_max_iff,
    max_lt_iff, max_lt_iff] at hz
  rcases hz with h | h
  · rw [hR₁ _ (by linarith [h.1, le_max_left R₁ R₂]), Complex.ofReal_zero, zero_mul]
  · rw [hR₂ _ (by linarith [h.2, le_max_right R₁ R₂]), Complex.ofReal_zero, mul_zero]

/-- **`L¹(dz₀)` interface.** If on every ball the `L¹(dz₀)` norm of the Bukhgeim moments is
`o(1/a)`, then `q = 0` a.e. -/
theorem ae_eq_zero_of_setIntegral_norm_bukhgeimMoment_isLittleO {q : ℝ × ℝ → ℂ}
    (hq : Integrable q)
    (h : ∀ R : ℝ, ∃ ε : ℝ → ℝ, Tendsto (fun a => a * ε a) atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, ∫ z₀ in Metric.closedBall (0 : ℝ × ℝ) R, ‖bukhgeimMoment q a z₀‖ ≤ ε a) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_mul_bukhgeimMoment_tendsto hq fun φ₁ φ₂ t₁ t₂ => ?_
  obtain ⟨B₁, hB₁⟩ := t₁.bound
  obtain ⟨B₂, hB₂⟩ := t₂.bound
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  obtain ⟨R₁, hR₁⟩ := t₁.exists_support_bound
  obtain ⟨R₂, hR₂⟩ := t₂.exists_support_bound
  set R := max R₁ R₂
  set S := Metric.closedBall (0 : ℝ × ℝ) R
  obtain ⟨ε, hε, hεb⟩ := h R
  have hbound : ∀ᶠ a : ℝ in atTop, ‖(a : ℂ) *
      ∫ z₀ : ℝ × ℝ, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀‖ ≤
        B₁ * B₂ * (a * ε a) := by
    filter_upwards [hεb, eventually_gt_atTop 0] with a ha hapos
    have hcM := continuous_bukhgeimMoment hq a
    have hS : ∫ z₀ : ℝ × ℝ, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀ =
        ∫ z₀ in S, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z₀ hz => ?_).symm
      rw [tensor_eq_zero_of_notMem_closedBall hR₁ hR₂ hz, zero_mul]
    have hI : ‖∫ z₀ in S, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀‖ ≤
        B₁ * B₂ * ε a := by
      have hint : IntegrableOn (fun z₀ => B₁ * B₂ * ‖bukhgeimMoment q a z₀‖) S :=
        integrableOn_closedBall_of_continuous (by fun_prop) _
      refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun z₀ => ?_)).trans ?_
      · rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) hB₁0)
          (norm_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ha (mul_nonneg hB₁0 hB₂0)
    rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg hapos.le]
    calc a * ‖∫ z₀ in S, (φ₁ z₀.1 : ℂ) * (φ₂ z₀.2 : ℂ) * bukhgeimMoment q a z₀‖
        ≤ a * (B₁ * B₂ * ε a) := mul_le_mul_of_nonneg_left hI hapos.le
      _ = B₁ * B₂ * (a * ε a) := by ring
  refine squeeze_zero_norm' hbound ?_
  simpa using hε.const_mul (B₁ * B₂)

/-- Elementary AM-GM step: `r ≤ r² / (2t) + t / 2` for `t > 0`. -/
theorem le_sq_div_add_half {r t : ℝ} (ht : 0 < t) : r ≤ r ^ 2 / (2 * t) + t / 2 := by
  have h := sq_nonneg (r - t)
  rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
  nlinarith

/-- **`L²(dz₀)` interface.** If on every ball the `L²(dz₀)` norm of the Bukhgeim moments is
`o(1/a)` (stated as `∫_{B_R} ‖M_a‖² ≤ ε(a)²` with `a ε(a) → 0`), then `q = 0` a.e. This is the
form of Blåsten–Imanuvilov–Yamamoto's remainder estimates. -/
theorem ae_eq_zero_of_setIntegral_sq_bukhgeimMoment_isLittleO {q : ℝ × ℝ → ℂ}
    (hq : Integrable q)
    (h : ∀ R : ℝ, ∃ ε : ℝ → ℝ, Tendsto (fun a => a * ε a) atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, ∫ z₀ in Metric.closedBall (0 : ℝ × ℝ) R, ‖bukhgeimMoment q a z₀‖ ^ 2 ≤
        ε a ^ 2) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_setIntegral_norm_bukhgeimMoment_isLittleO hq fun R => ?_
  obtain ⟨ε, hε, hεb⟩ := h R
  set S := Metric.closedBall (0 : ℝ × ℝ) R
  set V : ℝ := volume.real S
  have hV : 0 ≤ V := measureReal_nonneg
  set t : ℝ → ℝ := fun a => |ε a| + 1 / a ^ 2
  -- the `L¹` bound `ε a ^ 2 / (2 t) + t V / 2 ≤ |ε a| / 2 + t V / 2`
  refine ⟨fun a => |ε a| / 2 + t a * V / 2, ?_, ?_⟩
  · have h1 : Tendsto (fun a : ℝ => a * |ε a|) atTop (𝓝 0) := by
      have : Tendsto (fun a : ℝ => |a * ε a|) atTop (𝓝 0) := by
        simpa using hε.abs
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      rw [abs_mul, abs_of_pos ha]
    have h2 : Tendsto (fun a : ℝ => 1 / a) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h3 : Tendsto (fun a : ℝ => a * |ε a| / 2 + (a * |ε a| + 1 / a) * V / 2) atTop
        (𝓝 (0 / 2 + (0 + 0) * V / 2)) :=
      (h1.div_const 2).add (((h1.add h2).mul_const V).div_const 2)
    simp only [zero_div, add_zero, zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [t]
    field_simp
  · filter_upwards [hεb, eventually_gt_atTop 0] with a ha hapos
    have htpos : 0 < t a := by simp only [t]; positivity
    have hcM := continuous_bukhgeimMoment hq a
    have hint1 : IntegrableOn (fun z₀ => ‖bukhgeimMoment q a z₀‖) S :=
      integrableOn_closedBall_of_continuous (by fun_prop) _
    have hint2 : IntegrableOn (fun z₀ => ‖bukhgeimMoment q a z₀‖ ^ 2 / (2 * t a) + t a / 2) S :=
      integrableOn_closedBall_of_continuous (by fun_prop) _
    have hint3 : IntegrableOn (fun z₀ => ‖bukhgeimMoment q a z₀‖ ^ 2) S :=
      integrableOn_closedBall_of_continuous (by fun_prop) _
    have hmono : ∫ z₀ in S, ‖bukhgeimMoment q a z₀‖ ≤
        ∫ z₀ in S, (‖bukhgeimMoment q a z₀‖ ^ 2 / (2 * t a) + t a / 2) :=
      setIntegral_mono hint1 hint2 fun z₀ => le_sq_div_add_half htpos
    have hsplit : ∫ z₀ in S, (‖bukhgeimMoment q a z₀‖ ^ 2 / (2 * t a) + t a / 2) =
        (∫ z₀ in S, ‖bukhgeimMoment q a z₀‖ ^ 2) / (2 * t a) + V * (t a / 2) := by
      rw [integral_add (hint3.div_const _) (integrableOn_const (by
        exact measure_closedBall_lt_top.ne)), integral_div, setIntegral_const, smul_eq_mul]
    have hq2 : ε a ^ 2 / (2 * t a) ≤ |ε a| / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos, ← sq_abs]
      have : |ε a| ≤ t a := by simp only [t]; linarith [show 0 < 1 / a ^ 2 by positivity]
      nlinarith [abs_nonneg (ε a)]
    calc ∫ z₀ in S, ‖bukhgeimMoment q a z₀‖ ≤ _ := hmono
      _ = _ := hsplit
      _ ≤ ε a ^ 2 / (2 * t a) + V * (t a / 2) := by
          gcongr
      _ ≤ |ε a| / 2 + t a * V / 2 := by linarith

/-- **Remainder form of the `L²(dz₀)` interface.** Suppose `q` is orthogonal to every
perturbed Bukhgeim product `chirp_{a,z₀} · (1 + ρ_{a,z₀})` (the shape of a product of two CGO
solutions), and the remainder pairings `∫ q chirp_{a,z₀} ρ_{a,z₀}` are `o(1/a)` in `L²(dz₀)` on
every ball. Then `q = 0` a.e. -/
theorem ae_eq_zero_of_remainder_sq_isLittleO {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    {ρ : ℝ → ℝ × ℝ → ℝ × ℝ → ℂ}
    (hρ : ∀ᶠ a in atTop, ∀ z₀ : ℝ × ℝ,
      Integrable (fun z => q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * ρ a z₀ z))
    (horth : ∀ᶠ a in atTop, ∀ z₀ : ℝ × ℝ,
      ∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * (1 + ρ a z₀ z) = 0)
    (h : ∀ R : ℝ, ∃ ε : ℝ → ℝ, Tendsto (fun a => a * ε a) atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, ∫ z₀ in Metric.closedBall (0 : ℝ × ℝ) R,
        ‖∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * ρ a z₀ z‖ ^ 2 ≤ ε a ^ 2) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_setIntegral_sq_bukhgeimMoment_isLittleO hq fun R => ?_
  obtain ⟨ε, hε, hεb⟩ := h R
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hεb, hρ, horth] with a ha haρ hao
  refine le_of_eq_of_le ?_ ha
  refine integral_congr_ae (Eventually.of_forall fun z₀ => ?_)
  simp only
  rw [bukhgeimMoment_eq_neg_remainder hq a z₀ (haρ z₀) (hao z₀), norm_neg]

end MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
