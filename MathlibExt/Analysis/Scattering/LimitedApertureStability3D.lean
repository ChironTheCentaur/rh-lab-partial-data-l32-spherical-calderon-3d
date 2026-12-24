/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
public import MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

/-!
# A stability rate from limited-aperture far-field data (3D, passive media)

`LimitedApertureReconstruction3D` reconstructs a passive contrast from far-field data
`A(ω; θ)` known only for `ω` in an open cap `C₁ = B(p₁, ε₁) ∩ S²` and `θ` in an open cap
`C₂ = B(p₂, ε₂) ∩ S²`, for exact data. This file makes the cap-to-sphere step **quantitative**
and composes it with the explicit full-aperture log rate of `ExplicitNoisyStabilityThreshold3D`.

## The cap-to-sphere step

Along a great circle `t ↦ cos t • p + sin t • w`, a continuous linear functional `Λ` of the plane
wave is the restriction of the entire `2π`-periodic function `circleFun` with density the Riesz
representative of `Λ`. Its `L¹(X)` norm is at most `|X|^{1/2} ‖Λ‖`
(`integral_norm_le_of_L2X`), so on the strip `|Im z| ≤ 1` it is at most
`|X|^{1/2} ‖Λ‖ e^{|k| 2R e}` (`stripConst`). The Hadamard tool of main
(`hadamard_periodic_patch_to_real_line`, through `norm_circleFun_le_of_arc` of #812) then turns a
bound `δ` on the arc `t ∈ [0, ε/2]` (which lies in the cap, `dist_circlePt_le`) into
`holderStep κ C δ = δ^κ C^{1-κ}` on the whole circle, `κ = capExponent ε = 2^{-N}`,
`N = patchStepCount 0 (ε/2) 1` (`norm_clm_circle_le`; the side condition `δ ≤ C` of the tool is
removed by a case split).

Done first in `ω` (for `θ ∈ C₂`), then in `θ`, this gives (`norm_le_of_caps`, abstract form)

`|F(ω, θ)| ≤ holderStep κ₂ C (holderStep κ₁ C δ) = δ^{κ₁κ₂} C^{1-κ₁κ₂}` on `S² × S²`

whenever `|F| ≤ δ` on `C₁ × C₂` and `F` is, in each variable, a functional of norm `≤ K` of the
plane wave (`C = |X|^{1/2} K e^{|k| 2R e}`).

## Far-field differences

For passive `η₁, η₂` with `‖ηⱼ‖_∞ ≤ M`, both functionals of `A_η` have norm at most
`farFieldFunctionalBound k hR M = (k²/4π) M |B_R|^{1/2} T`, with
`T = totalOpBound k hR M = 1 + |B_R|^{1/2} Λ(k,R,M) k² √(R/2π) M` a bound for the total-field
operator `U₀` (`norm_physTotalCLM_le`), `Λ(k,R,M) = explicitResolventBound` of E3. Hence
(`norm_farFieldData_sub_le_capRate`) cap closeness `δ` gives closeness
`capRate k hR M ε₁ ε₂ δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}` (`capRate_eq`) on all of `S² × S²`, with
`C = capConst k hR M`, a closed form in `k, R, M`.

## Main results

* `norm_farFieldData_sub_le_capRate`: the Hölder-type cap-to-sphere bound for far-field
  differences of passive `L^∞` contrasts, all constants explicit.
* `norm_sub_le_rate_of_caps`: **limited-aperture log stability.** With the `H^α` bound `S_H` of
  the full-aperture rate, if `0 < δ < capNoiseThreshold k hR hRL M α γ ε₁ ε₂` and the far fields
  of `η₁, η₂` differ by at most `δ` on `C₁ × C₂`, then
  `‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst · (log (k² / (4π · capRate δ)))^{-rateExponent α γ}`,
  where `capRate δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}`; so `log (1/capRate δ) = κ₁κ₂ log(1/δ) - O(1)` and
  the rate is logarithmic in `δ`, with the same exponent as the full-aperture rate.
  `capNoiseThreshold = (δ₀ / C^{1-κ₁κ₂})^{1/(κ₁κ₂)}` with `δ₀ = explicitNoiseThreshold`.

## Scope

Known mathematics (analytic continuation of the far field with a three-lines bound; Colton–Kress,
Isaev–Novikov for the full-aperture log rate); no novelty is claimed. Conditional stability: both
data are exact far fields of passive contrasts in the a-priori class (`‖ηⱼ‖_∞ ≤ M`, `H^α` bound);
a measured `A` within `δ` of the far field of `η` on the caps reduces to this by the triangle
inequality. The constants are explicit but very poor: `κ = 2^{-N}` with `N = ⌈16π/ε⌉` for
`ε ≤ 1`, and `C` inherits the doubly exponential `Λ(k, R, M)`. The rate is for the inverse
problem, not for the map `capReconstruction` itself (Taylor continuation from a point is not
stable). No instability witness (optimality of the logarithm) is proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedApertureStability3D

open MeasureTheory Filter Topology Metric Set FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

/-! ### Section 1: one Hadamard step `δ ↦ δ^κ M^{1-κ}` -/

section HolderStep

/-- One Hadamard step: `δ ↦ δ^κ M^{1-κ}`. -/
def holderStep (κ M δ : ℝ) : ℝ := δ ^ κ * M ^ (1 - κ)

theorem holderStep_nonneg {κ M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) : 0 ≤ holderStep κ M δ := by
  unfold holderStep
  exact mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _)

theorem holderStep_mono {κ M M' δ δ' : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hM : 0 ≤ M)
    (hMM : M ≤ M') (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') : holderStep κ M δ ≤ holderStep κ M' δ' := by
  unfold holderStep
  exact mul_le_mul (Real.rpow_le_rpow hδ hδδ hκ0) (Real.rpow_le_rpow hM hMM (by linarith))
    (Real.rpow_nonneg hM _) (Real.rpow_nonneg (hδ.trans hδδ) _)

/-- If `x ≤ δ` and `x ≤ M` then `x ≤ δ^κ M^{1-κ}`. -/
theorem le_holderStep {κ M x δ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hx : 0 ≤ x) (hxδ : x ≤ δ)
    (hxM : x ≤ M) : x ≤ holderStep κ M δ := by
  have hxx : holderStep κ x x = x := by
    unfold holderStep
    rw [← Real.rpow_add' hx (by simp), add_sub_cancel, Real.rpow_one]
  calc x = holderStep κ x x := hxx.symm
    _ ≤ holderStep κ M δ := holderStep_mono hκ0 hκ1 hx hxM hx hxδ

/-- Two steps compose: `(δ^{κ₁} M^{1-κ₁})^{κ₂} M^{1-κ₂} = δ^{κ₁κ₂} M^{1-κ₁κ₂}`. -/
theorem holderStep_holderStep {κ₁ κ₂ M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) :
    holderStep κ₂ M (holderStep κ₁ M δ) = holderStep (κ₁ * κ₂) M δ := by
  unfold holderStep
  rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hδ,
    ← Real.rpow_mul hM.le, mul_assoc, ← Real.rpow_add hM,
    show (1 - κ₁) * κ₂ + (1 - κ₂) = 1 - κ₁ * κ₂ by ring]

end HolderStep

/-! ### Section 2: one quantitative continuation step for a functional of the plane wave -/

section CircleStep

variable {X : Set R3}

/-- **`‖φ‖_{L¹(X)} ≤ |X|^{1/2} ‖φ‖_{L²(X)}`** (for the conjugate, which is what `circleFun`
integrates). -/
theorem integral_norm_le_of_L2X {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (φ : L2X X) :
    ∫ y, ‖conj (φ y)‖ ∂((volume : Measure R3).restrict X) ≤
      (volume X).toReal ^ (1 / 2 : ℝ) * ‖φ‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hm : AEStronglyMeasurable (fun y => φ y) ((volume : Measure R3).restrict X) :=
    Lp.aestronglyMeasurable φ
  have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure R3).restrict X)
    (p := 1) (q := 2) (by norm_num) hm
  rw [Measure.restrict_apply_univ] at hc
  have hfin2 : eLpNorm (fun y => φ y) 2 ((volume : Measure R3).restrict X) ≠ ⊤ :=
    Lp.eLpNorm_ne_top φ
  have hint : ∫ y, ‖conj (φ y)‖ ∂((volume : Measure R3).restrict X) =
      (eLpNorm (fun y => φ y) 1 ((volume : Measure R3).restrict X)).toReal := by
    simp only [RCLike.norm_conj]
    rw [integral_norm_eq_lintegral_eNorm hm, eLpNorm_one_eq_lintegral_eNorm]
    exact hm
  rw [hint, Lp.norm_def]
  norm_num at hc
  calc (eLpNorm (fun y => φ y) 1 ((volume : Measure R3).restrict X)).toReal
      ≤ (eLpNorm (fun y => φ y) 2 ((volume : Measure R3).restrict X) *
          volume X ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hXfin)) (hc.trans (by norm_num))
    _ = (volume X).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm (fun y => φ y) 2 ((volume : Measure R3).restrict X)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]

/-- The strip constant at height `1`: `exp(|k| · 2R · e)`. -/
def stripConst (k R : ℝ) : ℝ := Real.exp (|k| * ((R + R) * Real.exp 1))

theorem stripConst_pos (k R : ℝ) : 0 < stripConst k R := Real.exp_pos _

/-- **One quantitative continuation step along a great circle** for a continuous linear
functional `Λ` of the plane wave: a bound `δ` on an arc `[a, b]` gives
`δ^κ (|X|^{1/2} ‖Λ‖ e^{|k| 2R e})^{1-κ}` on the whole circle, `κ = 2^{-patchStepCount a b 1}`. -/
theorem norm_clm_circle_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Λ : L2X X →L[ℂ] ℂ) (k : ℝ) {p w : R3}
    (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) {δ a b : ℝ} (hδ : 0 ≤ δ) (hab : a < b)
    (harc : ∀ t ∈ Icc a b, ‖Λ (planeWaveL2 k (circlePt p w t) hXsub)‖ ≤ δ) (t : ℝ) :
    ‖Λ (planeWaveL2 k (circlePt p w t) hXsub)‖ ≤
      holderStep ((1 / (2 : ℝ)) ^ patchStepCount a b 1)
        ((volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R) δ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : L2X X, φ = (InnerProductSpace.toDual ℂ (L2X X)).symm Λ := ⟨_, rfl⟩
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := by
    rw [isFiniteMeasure_restrict]
    exact ne_of_lt ((measure_mono hXsub).trans_lt measure_closedBall_lt_top)
  have hg : Integrable (fun y => conj (φ y)) ((volume : Measure R3).restrict X) :=
    (Lp.memLp φ).star.integrable (by norm_num)
  have hsupp : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖y‖ ≤ R := by
    filter_upwards [ae_restrict_mem hX] with y hy
    simpa using hXsub hy
  have hΦ : ∀ s : ℝ, circleFun ((volume : Measure R3).restrict X) (fun y => conj (φ y)) k p w
      (s : ℂ) = Λ (planeWaveL2 k (circlePt p w s) hXsub) := by
    intro s
    rw [circleFun_ofReal, clm_planeWaveL2_eq_integral hXsub Λ k, hφ]
    rfl
  have hκ0 : 0 ≤ (1 / (2 : ℝ)) ^ patchStepCount a b 1 := by positivity
  have hκ1 : (1 / (2 : ℝ)) ^ patchStepCount a b 1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL1 := integral_norm_le_of_L2X hXsub φ
  have hn : ‖φ‖ = ‖Λ‖ := by rw [hφ]; exact LinearIsometryEquiv.norm_map _ Λ
  rw [hn] at hL1
  have hM₀ : (∫ y, ‖conj (φ y)‖ ∂((volume : Measure R3).restrict X)) *
      Real.exp (|k| * ((R + R) * Real.exp 1)) ≤
      (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R :=
    mul_le_mul_of_nonneg_right hL1 (Real.exp_pos _).le
  have hM₀0 : 0 ≤ (∫ y, ‖conj (φ y)‖ ∂((volume : Measure R3).restrict X)) *
      Real.exp (|k| * ((R + R) * Real.exp 1)) :=
    mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le
  rw [← hΦ]
  by_cases hδM : δ ≤ (∫ y, ‖conj (φ y)‖ ∂((volume : Measure R3).restrict X)) *
      Real.exp (|k| * ((R + R) * Real.exp 1))
  · have harc' : ∀ s ∈ Icc a b, ‖circleFun ((volume : Measure R3).restrict X)
        (fun y => conj (φ y)) k p w (s : ℂ)‖ ≤ δ := fun s hs => by
      rw [hΦ]; exact harc s hs
    exact (norm_circleFun_le_of_arc hg hR hsupp k hp hw one_pos hδ hδM hab harc' t).trans
      (holderStep_mono hκ0 hκ1 hM₀0 hM₀ hδ le_rfl)
  · replace hδM := lt_of_not_ge hδM
    have hst := norm_circleFun_le_strip hg hsupp k hp hw (H := 1) (z := (t : ℂ)) (by simp)
    exact le_holderStep hκ0 hκ1 (norm_nonneg _) (hst.trans hδM.le) (hst.trans hM₀)

end CircleStep

/-! ### Section 3: the arc `[0, ε/2]` lies in the cap -/

section Arc

/-- **The great circle leaves `p` at most at unit speed:** `dist (circlePt p w t) p ≤ |t|`. -/
theorem dist_circlePt_le {p w : R3} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0)
    (t : ℝ) : dist (circlePt p w t) p ≤ |t| := by
  have he : circlePt p w t - p = (Real.cos t - 1) • p + Real.sin t • w := by
    simp only [circlePt, sub_smul, one_smul]
    abel
  have hsq : ‖circlePt p w t - p‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [he, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpw, hp,
      hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial, mul_zero, one_pow, mul_one, add_zero]
    linear_combination Real.cos_sq_add_sin_sq t
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [dist_eq_norm]
  have h0 := norm_nonneg (circlePt p w t - p)
  have h2 : ‖circlePt p w t - p‖ ^ 2 ≤ |t| ^ 2 := by rw [hsq, sq_abs]; linarith
  nlinarith [abs_nonneg t]

/-- Every point of the arc `t ∈ [0, ε/2]` is a unit vector in the open cap `B(p, ε)`. -/
theorem circlePt_mem_cap {p w : R3} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 (ε / 2)) :
    ‖circlePt p w t‖ = 1 ∧ dist (circlePt p w t) p < ε :=
  ⟨norm_cos_smul_add_sin_smul hp hw hpw t, (dist_circlePt_le hp hw hpw t).trans_lt (by
    rw [abs_of_nonneg ht.1]; linarith [ht.2])⟩

/-- The Hölder exponent of one cap step: `κ(ε) = 2^{-patchStepCount 0 (ε/2) 1}`. -/
def capExponent (ε : ℝ) : ℝ := (1 / (2 : ℝ)) ^ patchStepCount 0 (ε / 2) 1

theorem capExponent_pos (ε : ℝ) : 0 < capExponent ε := by
  unfold capExponent; positivity

theorem capExponent_le_one (ε : ℝ) : capExponent ε ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

end Arc

/-! ### Section 4: cap-to-sphere bound, abstract form -/

section Abstract

variable {X : Set R3}

/-- **Quantitative cap-to-sphere continuation (abstract form).** If `F` is, in each variable, a
continuous linear functional of norm `≤ K` of the plane wave in that variable (through `-ω` in
the first), and `|F| ≤ δ` on `C₁ × C₂`, then on `S² × S²`
`|F(ω, θ)| ≤ holderStep κ₂ C (holderStep κ₁ C δ)`, `C = |X|^{1/2} K e^{|k| 2R e}`,
`κᵢ = capExponent εᵢ`. -/
theorem norm_le_of_caps (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (F : R3 → R3 → ℂ) {K : ℝ}
    (hobs : ∀ θ : R3, ‖θ‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧
      ∀ v : R3, F (-v) θ = Λ (planeWaveL2 k v hXsub))
    (hinc : ∀ ω : R3, ‖ω‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧
      ∀ v : R3, F ω v = Λ (planeWaveL2 k v hXsub))
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → ‖F ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖F ω θ‖ ≤ holderStep (capExponent ε₂)
      ((volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R)
      (holderStep (capExponent ε₁) ((volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R) δ) := by
  have hV0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hK0 : 0 ≤ K := by
    obtain ⟨Λ, hΛK, -⟩ := hinc ω hω
    exact (norm_nonneg Λ).trans hΛK
  have hC0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R :=
    mul_nonneg (mul_nonneg hV0 hK0) (stripConst_pos k R).le
  have hmono : ∀ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K →
      (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R ≤
        (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R := fun Λ hΛK =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛK hV0) (stripConst_pos k R).le
  have hΛ0 : ∀ Λ : L2X X →L[ℂ] ℂ,
      0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R := fun Λ =>
    mul_nonneg (mul_nonneg hV0 (norm_nonneg Λ)) (stripConst_pos k R).le
  -- step 1: in `ω`, for `θ'` in the cap `C₂`
  have hstep1 : ∀ ω' θ' : R3, ‖ω'‖ = 1 → ‖θ'‖ = 1 → dist θ' p₂ < ε₂ →
      ‖F ω' θ'‖ ≤ holderStep (capExponent ε₁)
        ((volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R) δ := by
    intro ω' θ' hω' hθ' hθ'c
    obtain ⟨hw, hpw, hωeq⟩ := gc_spec hp₁ hω'
    obtain ⟨Λ, hΛK, hΛ⟩ := hobs θ' hθ'
    have hval : ∀ t : ℝ, F (circlePt p₁ (gcVec p₁ ω') t) θ' =
        Λ (planeWaveL2 k (circlePt (-p₁) (-gcVec p₁ ω') t) hXsub) := by
      intro t
      rw [← hΛ, ← neg_circlePt, neg_neg]
    have hp' : ‖-p₁‖ ≤ 1 := by rw [norm_neg, hp₁]
    have hw' : ‖-gcVec p₁ ω'‖ ≤ 1 := by rw [norm_neg, hw]
    have harc : ∀ t ∈ Icc (0 : ℝ) (ε₁ / 2),
        ‖Λ (planeWaveL2 k (circlePt (-p₁) (-gcVec p₁ ω') t) hXsub)‖ ≤ δ := by
      intro t ht
      obtain ⟨h1, h2⟩ := circlePt_mem_cap hp₁ hw hpw hε₁ ht
      rw [← hval]
      exact hcap _ _ h1 hθ' h2 hθ'c
    have h := norm_clm_circle_le hX hR hXsub Λ k hp' hw' hδ (by linarith) harc (gcAngle p₁ ω')
    rw [← hval, ← hωeq] at h
    exact h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) (hΛ0 Λ)
      (hmono Λ hΛK) hδ le_rfl)
  -- step 2: in `θ`, for every unit `ω`
  obtain ⟨hw, hpw, hθeq⟩ := gc_spec hp₂ hθ
  obtain ⟨Λ, hΛK, hΛ⟩ := hinc ω hω
  have hval : ∀ t : ℝ, F ω (circlePt p₂ (gcVec p₂ θ) t) =
      Λ (planeWaveL2 k (circlePt p₂ (gcVec p₂ θ) t) hXsub) := fun t => hΛ _
  have hδ₁ := holderStep_nonneg (κ := capExponent ε₁) hC0 hδ
  have harc : ∀ t ∈ Icc (0 : ℝ) (ε₂ / 2),
      ‖Λ (planeWaveL2 k (circlePt p₂ (gcVec p₂ θ) t) hXsub)‖ ≤
        holderStep (capExponent ε₁) ((volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R) δ := by
    intro t ht
    obtain ⟨h1, h2⟩ := circlePt_mem_cap hp₂ hw hpw hε₂ ht
    rw [← hval]
    exact hstep1 _ _ hω h1 h2
  have h := norm_clm_circle_le hX hR hXsub Λ k hp₂.le hw.le hδ₁ (by linarith) harc
    (gcAngle p₂ θ)
  rw [← hval, ← hθeq] at h
  exact h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) (hΛ0 Λ)
    (hmono Λ hΛK) hδ₁ le_rfl)

end Abstract

/-! ### Section 5: explicit functional bounds for the far field of a passive contrast -/

section Bounds

variable {X : Set R3}

theorem measureUniv_rpow_le_ballVol {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) :
    ((measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ) ≤
      ballVol R ^ (1 / 2 : ℝ) := by
  rw [NNReal.coe_rpow, measureUnivNNReal, Measure.restrict_apply_univ,
    ENNReal.coe_toNNReal_eq_toReal, show (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 by norm_num]
  exact rpow_half_volume_le_ballVol hR hXsub

/-- **`‖e^{ik⟨·,v⟩}‖_{L²(X)} ≤ |B_R|^{1/2}`.** -/
theorem norm_planeWaveL2_le {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ)
    (v : R3) : ‖planeWaveL2 k v hXsub‖ ≤ ballVol R ^ (1 / 2 : ℝ) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(planeWaveL2 k v hXsub : R3 → ℂ) y‖ ≤ 1 := by
    unfold planeWaveL2
    filter_upwards [(memLp_two_of_lInf hXsub (incidentPlaneWave k v X)).coeFn_toLp,
      ae_norm_le_LInfR3_norm (incidentPlaneWave k v X)] with y h1 h2
    rw [h1]
    exact h2.trans (norm_incidentPlaneWave_le_one k v X)
  refine (Lp.norm_le_of_ae_bound zero_le_one hb).trans ?_
  rw [mul_one]
  exact measureUniv_rpow_le_ballVol hR hXsub

/-- The bound `T = 1 + |B_R|^{1/2} Λ(k,R,M) k² √(R/2π) M` for the total-field operator `U₀`. -/
def totalOpBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  1 + ballVol R ^ (1 / 2 : ℝ) *
    (explicitResolventBound k hR M * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M))

theorem totalOpBound_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 < totalOpBound k hR M := by
  have h1 := explicitResolventBound_pos hk hR hM
  have h2 := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  unfold totalOpBound
  positivity

/-- **`‖U₀‖ ≤ T(k, R, M)`** for passive `‖η‖_∞ ≤ M`. -/
theorem norm_physTotalCLM_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) :
    ‖physTotalCLM k hX hR hXsub η (isUnit_of_passive hk hX hR hXsub η hp)‖ ≤
      totalOpBound k hR M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (totalOpBound_pos hk hR hM).le fun V => ?_
  refine (norm_physTotalL2_le k hX hR hXsub η V).trans ?_
  have hm := measureUniv_rpow_le_ballVol hR hXsub
  have hΛ := norm_lsResolvent_le_explicit hX hR hXsub hk hM η hp hηM
  have hG := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have h1 : ‖oneX X‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
  have ha : ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M := by
    calc ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M * 1 := by gcongr
      _ = _ := mul_one _
  have hb := mul_le_mul hΛ ha (by positivity) (explicitResolventBound_pos hk hR hM).le
  have hc := mul_le_mul hm hb (by positivity) (Real.rpow_nonneg (ballVol_nonneg hR.le) _)
  unfold totalOpBound
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg V)

/-- The bound `(k²/4π) M |B_R|^{1/2} T(k, R, M)` for the far-field functionals of one contrast. -/
def farFieldFunctionalBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * (ballVol R ^ (1 / 2 : ℝ) * totalOpBound k hR M)

theorem norm_pairCLM_le (η : LInfR3 X) : ‖pairCLM η‖ ≤ ‖η‖ := by
  unfold pairCLM
  exact LinearMap.mkContinuous₂_norm_le _ (norm_nonneg η) _

/-- **In `ω`, `A_η(·; θ)` is a functional of norm `≤ farFieldFunctionalBound` of the plane
wave** (through `-ω`). -/
theorem exists_obsFunctional_bound (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (θ : R3) :
    ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ farFieldFunctionalBound k hR M ∧
      ∀ v : R3, farFieldData k hX hR hXsub η (-v) θ = Λ (planeWaveL2 k v hXsub) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η).flip (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)),
    ?_, fun v => ?_⟩
  · have hc : ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)‖ = k ^ 2 / (4 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hU := (physTotalCLM k hX hR hXsub η hunit).le_opNorm (planeWaveL2 k θ hXsub)
    have hU' : ‖physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)‖ ≤
        ballVol R ^ (1 / 2 : ℝ) * totalOpBound k hR M := by
      refine hU.trans ?_
      rw [mul_comm]
      exact mul_le_mul (norm_planeWaveL2_le hR hXsub k θ)
        (norm_physTotalCLM_le hX hR hXsub hk hM η hp hηM) (norm_nonneg _)
        (Real.rpow_nonneg (ballVol_nonneg hR.le) _)
    have hf := ContinuousLinearMap.le_opNorm ((pairCLM η).flip)
      (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub))
    rw [ContinuousLinearMap.opNorm_flip] at hf
    rw [norm_smul, hc, farFieldFunctionalBound, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hf.trans ?_) (by positivity)
    exact mul_le_mul ((norm_pairCLM_le η).trans hηM) hU' (norm_nonneg _) hM
  · rw [farFieldData_eq_obsFunctional k hX hR hXsub η hunit, neg_neg]
    rfl

/-- **In `θ`, `A_η(ω; ·)` is a functional of norm `≤ farFieldFunctionalBound` of the plane
wave.** -/
theorem exists_incFunctional_bound (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (ω : R3) :
    ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ farFieldFunctionalBound k hR M ∧
      ∀ v : R3, farFieldData k hX hR hXsub η ω v = Λ (planeWaveL2 k v hXsub) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η hunit),
    ?_, fun v => ?_⟩
  · have hc : ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)‖ = k ^ 2 / (4 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hP := (pairCLM η).le_opNorm (planeWaveL2 k (-ω) hXsub)
    have hP' : ‖pairCLM η (planeWaveL2 k (-ω) hXsub)‖ ≤ M * ballVol R ^ (1 / 2 : ℝ) :=
      hP.trans (mul_le_mul ((norm_pairCLM_le η).trans hηM) (norm_planeWaveL2_le hR hXsub k (-ω))
        (norm_nonneg _) hM)
    rw [norm_smul, hc, farFieldFunctionalBound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul hP' (norm_physTotalCLM_le hX hR hXsub hk hM η hp hηM) (norm_nonneg _)
      (mul_nonneg hM (Real.rpow_nonneg (ballVol_nonneg hR.le) _))
  · rw [farFieldData_eq_incFunctional k hX hR hXsub η hunit]
    rfl

end Bounds

/-! ### Section 6: the cap-to-sphere bound for far-field differences -/

section FarField

variable {X : Set R3}

/-- The constant `C = |B_R|^{1/2} · 2 farFieldFunctionalBound · e^{|k| 2R e}` of the cap steps. -/
def capConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  ballVol R ^ (1 / 2 : ℝ) * (2 * farFieldFunctionalBound k hR M) * stripConst k R

theorem capConst_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M) :
    0 < capConst k hR M := by
  have hB : 0 < ballVol R := by unfold ballVol; positivity
  have h1 := Real.rpow_pos_of_pos hB (1 / 2 : ℝ)
  have h2 := totalOpBound_pos hk hR hM.le
  have h3 := stripConst_pos k R
  unfold capConst farFieldFunctionalBound
  positivity

/-- **The cap-to-sphere rate:** `holderStep κ₂ C (holderStep κ₁ C δ)`, `C = capConst`,
`κᵢ = capExponent εᵢ`. Closed form `δ^{κ₁κ₂} C^{1-κ₁κ₂}` in `capRate_eq`. -/
def capRate (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ :=
  holderStep (capExponent ε₂) (capConst k hR M) (holderStep (capExponent ε₁) (capConst k hR M) δ)

theorem capRate_eq {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    capRate k hR M ε₁ ε₂ δ =
      δ ^ (capExponent ε₁ * capExponent ε₂) *
        capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂) :=
  holderStep_holderStep (capConst_pos hk hR hM) hδ

/-- **Quantitative limited-aperture continuation of far-field differences** (3D, passive media).
For passive `η₁, η₂ ∈ L^∞(X)`, `‖ηⱼ‖_∞ ≤ M`, `X ⊆ B̄(0, R)`: if the far fields differ by at
most `δ` for `ω` in the cap `B(p₁, ε₁) ∩ S²` and `θ` in the cap `B(p₂, ε₂) ∩ S²`, then they
differ by at most `capRate k hR M ε₁ ε₂ δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}` on all of `S² × S²`. -/
theorem norm_farFieldData_sub_le_capRate {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂) (hM₁ : ‖η₁‖ ≤ M)
    (hM₂ : ‖η₂‖ ≤ M) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤
      capRate k hR M ε₁ ε₂ δ := by
  set K := 2 * farFieldFunctionalBound k hR M
  have hobs : ∀ θ' : R3, ‖θ'‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧ ∀ v : R3,
      farFieldData k hX hR hXsub η₁ (-v) θ' - farFieldData k hX hR hXsub η₂ (-v) θ' =
        Λ (planeWaveL2 k v hXsub) := by
    intro θ' _
    obtain ⟨Λ₁, h₁, e₁⟩ := exists_obsFunctional_bound hX hR hXsub hk hM η₁ hp₁ hM₁ θ'
    obtain ⟨Λ₂, h₂, e₂⟩ := exists_obsFunctional_bound hX hR hXsub hk hM η₂ hp₂ hM₂ θ'
    refine ⟨Λ₁ - Λ₂, (norm_sub_le _ _).trans (by linarith), fun v => ?_⟩
    rw [e₁, e₂, sub_apply]
  have hinc : ∀ ω' : R3, ‖ω'‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧ ∀ v : R3,
      farFieldData k hX hR hXsub η₁ ω' v - farFieldData k hX hR hXsub η₂ ω' v =
        Λ (planeWaveL2 k v hXsub) := by
    intro ω' _
    obtain ⟨Λ₁, h₁, e₁⟩ := exists_incFunctional_bound hX hR hXsub hk hM η₁ hp₁ hM₁ ω'
    obtain ⟨Λ₂, h₂, e₂⟩ := exists_incFunctional_bound hX hR hXsub hk hM η₂ hp₂ hM₂ ω'
    refine ⟨Λ₁ - Λ₂, (norm_sub_le _ _).trans (by linarith), fun v => ?_⟩
    rw [e₁, e₂, sub_apply]
  have h := norm_le_of_caps hX hR.le hXsub k
    (fun ω' θ' => farFieldData k hX hR hXsub η₁ ω' θ' - farFieldData k hX hR hXsub η₂ ω' θ')
    hobs hinc hq₁ hq₂ hε₁ hε₂ hδ hcap ω θ hω hθ
  have hK0 : 0 ≤ K := by
    obtain ⟨Λ, hΛ, -⟩ := hinc ω hω
    exact (norm_nonneg Λ).trans hΛ
  have hV0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hC0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R :=
    mul_nonneg (mul_nonneg hV0 hK0) (stripConst_pos k R).le
  have hCC : (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R ≤ capConst k hR M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rpow_half_volume_le_ballVol hR hXsub)
      hK0) (stripConst_pos k R).le
  refine h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC
    (holderStep_nonneg hC0 hδ) ?_)
  exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC hδ le_rfl

end FarField

/-! ### Section 7: limited-aperture log stability -/

section Stability

variable {X : Set R3}

/-- **The data threshold for cap data:** `(δ₀ / C^{1-κ})^{1/κ}`, `κ = κ₁κ₂`, `C = capConst`,
`δ₀ = explicitNoiseThreshold`. Below it, `capRate δ < δ₀`. -/
def capNoiseThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M α γ ε₁ ε₂ : ℝ) :
    ℝ :=
  (explicitNoiseThreshold k hR hRL M α γ /
      capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂)) ^
    (1 / (capExponent ε₁ * capExponent ε₂))

theorem capNoiseThreshold_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) {M : ℝ} (hM : 0 < M) (α γ ε₁ ε₂ : ℝ) :
    0 < capNoiseThreshold k hR hRL M α γ ε₁ ε₂ := by
  have h1 := explicitNoiseThreshold_pos hk hR hRL M α γ
  have h2 := Real.rpow_pos_of_pos (capConst_pos hk hR hM) (1 - capExponent ε₁ * capExponent ε₂)
  unfold capNoiseThreshold
  exact Real.rpow_pos_of_pos (div_pos h1 h2) _

theorem capRate_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < capRate k hR M ε₁ ε₂ δ := by
  rw [capRate_eq hk hR hM ε₁ ε₂ hδ.le]
  exact mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos (capConst_pos hk hR hM) _)

/-- **Below `capNoiseThreshold`, the cap rate is below the full-aperture threshold.** -/
theorem capRate_lt_explicitNoiseThreshold {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) {M : ℝ} (hM : 0 < M) (α γ ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδt : δ < capNoiseThreshold k hR hRL M α γ ε₁ ε₂) :
    capRate k hR M ε₁ ε₂ δ < explicitNoiseThreshold k hR hRL M α γ := by
  have hκ : 0 < capExponent ε₁ * capExponent ε₂ :=
    mul_pos (capExponent_pos ε₁) (capExponent_pos ε₂)
  have hCκ := Real.rpow_pos_of_pos (capConst_pos hk hR hM) (1 - capExponent ε₁ * capExponent ε₂)
  have hq : 0 ≤ explicitNoiseThreshold k hR hRL M α γ /
      capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂) :=
    (div_pos (explicitNoiseThreshold_pos hk hR hRL M α γ) hCκ).le
  have h1 := Real.rpow_lt_rpow hδ hδt hκ
  rw [capNoiseThreshold, ← Real.rpow_mul hq, one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  rw [capRate_eq hk hR hM ε₁ ε₂ hδ]
  exact (lt_div_iff₀ hCκ).mp h1

/-- **Limited-aperture log stability** (3D, passive media, explicit constants). For passive
`η₁, η₂ ∈ L^∞(X)` with `‖ηⱼ‖_∞ ≤ M` (`M > 0`) and the `H^α` bound `S_H` on `η₁ - η₂`: if
`0 < δ < capNoiseThreshold k hR hRL M α γ ε₁ ε₂` and the far fields at one `k > 0` differ by at
most `δ` for `ω` in the cap `B(p₁, ε₁) ∩ S²` and `θ` in the cap `B(p₂, ε₂) ∩ S²`, then
`‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst k R L M S_H α γ · (log (k²/(4π · capRate δ)))^{-rateExponent α γ}`
with `capRate δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}` (`capRate_eq`). -/
theorem norm_sub_le_rate_of_caps {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M α S_H γ : ℝ} (hM : 0 < M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂) (hM₁ : ‖η₁‖ ≤ M)
    (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hHα : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδt : δ < capNoiseThreshold k hR hRL M α γ ε₁ ε₂)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * capRate k hR M ε₁ ε₂ δ)) ^ (-rateExponent α γ) :=
  norm_sub_le_rate_of_noisy_farField_explicitThreshold hk hX hR hXsub hRL hM.le hα hSH hγ η₁ η₂
    hp₁ hp₂ hM₁ hM₂ hint hHα (capRate k hR M ε₁ ε₂ δ) (capRate_pos hk hR hM ε₁ ε₂ hδ)
    (capRate_lt_explicitNoiseThreshold hk hR hRL hM α γ ε₁ ε₂ hδ.le hδt)
    fun θ ω hθ hω => norm_farFieldData_sub_le_capRate hk hX hR hXsub hM.le η₁ η₂ hp₁ hp₂ hM₁ hM₂
      hq₁ hq₂ hε₁ hε₂ hδ.le hcap ω θ hω hθ

end Stability

end MathlibExt.Analysis.Scattering.LimitedApertureStability3D
