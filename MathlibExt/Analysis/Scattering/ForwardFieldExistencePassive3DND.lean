/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
public import MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
public import MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/-!
# Forward Field Existence at Real `k`: the Glue (Link 1 closed for bounded passive contrasts)

Seventeen `Scattering` files on main assume the non-resonance hypothesis
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` on `L^∞(X)`. The four rungs of link 1 are:

* R1 (`ForwardFieldFredholmReduction3DND`): `IsUnit (1 - V_k(η)) ↔` uniqueness for `V_k(η) u = u`;
* R2 (`HomogeneousFarFieldVanishing3DND`): a homogeneous solution in a passive medium
  (`Im η ≥ 0`) has zero far field;
* R3 (`RellichVolumePotential3DND`): zero far field ⇒ the volume potential vanishes outside the
  ball containing the scatterer (Rellich);
* R4 (`BoundedContrastUniqueContinuationND`): a compactly supported very weak `L²` solution of
  `Δw + k²(1 + η)w = 0` with `η ∈ L^∞` is zero.

This file glues them.

## Main results

* `helmholtz_volumeRaw_distributional_of_compactSupport`: main's distributional equation
  `helmholtz_volumeRaw_distributional`, restated for smooth compactly supported test functions
  (the test class of R4).
* `norm_helmholtzVolumeRaw_le_of_norm_le`, `aestronglyMeasurable_helmholtzVolumeRaw_volume`:
  the volume potential is measurable on `ℝ³` and bounded on `closedBall 0 R` (main proves the
  bound only on `X`).
* `memLp_helmholtzVolumeRaw_of_farField_eq_zero`: with zero far field the potential is in every
  `L^p(ℝ³)` (bounded, and supported in the ball by R3).
* `helmholtzVolumeRaw_weak_of_homogeneous`: for a homogeneous solution `V_k(η) u = u`, the
  whole-space field `w = V_k(η) u` solves `Δw + k²(1 + 1_X η) w = 0` against every
  `φ ∈ C_c^∞(ℝ³)`.
* **`eq_zero_of_homogeneous_of_farField_eq_zero`**: `k > 0`, `η` essentially bounded on `X`
  (any complex values), `V_k(η) u = u` and zero far field on `S²` ⇒ `u = 0`.
* **`isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded`**: for EVERY `k > 0` and EVERY
  contrast `η ∈ SupportedL2 X hX` with `0 ≤ Im η` and `‖η‖ ≤ B` a.e. on `X`, the non-resonance
  hypothesis holds. Also `isUnit_one_sub_helmholtz3DSystem_G_of_passive_of_bounded` (the exact form
  the downstream files carry) and `existsUnique_lippmannSchwinger_of_passive_of_bounded`
  (unique forward field `u = u₀ + V_k(η) u` for every incident `u₀ ∈ L^∞(X)`).

## Honest scope

Contrasts are restricted to `L^∞`: main's class is `L²` (`SupportedL2`), and unique continuation
for `L²` potentials (Jerison–Kenig type) is not attacked. Passivity `Im η ≥ 0` is needed (R1
shows invertibility fails for some complex `η`). `k > 0`; `k ≤ 0` is not covered.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set Metric InnerProductSpace Laplacian
open scoped ENNReal SchwartzMap

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

namespace MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

/-! ## Section 1: the distributional equation with `C_c^∞` test functions -/

/-- **Main's distributional Helmholtz equation for the volume potential, with compactly supported
smooth test functions:** for every smooth compactly supported `φ`,
`∫ V_k(η)u · (Δφ + k²φ) = -k² ∫_X η u φ`. -/
theorem helmholtz_volumeRaw_distributional_of_compactSupport (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ x : R3, helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ y in X, ((η : L2R 3) y * u y) * φ y := by
  have h := helmholtz_volumeRaw_distributional k hR hXsub η u (hφc.toSchwartzMap hφ)
  simp only [SchwartzMap.laplacian_apply] at h
  exact h

/-! ## Section 2: the volume potential on the whole space -/

section WholeSpace

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-- Main's `L²` bound on the Green kernel over `X`, for every `x` with `‖x‖ ≤ R` (main states it
for `x ∈ X`). -/
theorem lintegral_eNorm_sq_helmholtzGreen3D_sub_le_of_norm_le (k : ℝ) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {x : R3} (hxR : ‖x‖ ≤ R) :
    ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (R / (2 * Real.pi)) := by
  calc ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2
      = ∫⁻ y : R3, X.indicator (fun y => ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2) y :=
        (lintegral_indicator hX _).symm
    _ ≤ ∫⁻ y : R3, (closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) (x - y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ X
        · have hyR : ‖y‖ ≤ R := by
            simpa [mem_closedBall, dist_zero_right] using hXsub hy
          have hxy : x - y ∈ closedBall (0 : R3) (2 * R) := by
            rw [mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := add_le_add hxR hyR
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = ∫⁻ z : R3, (closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) z :=
        ((volume : Measure R3).measurePreserving_sub_left x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding _
    _ = ∫⁻ z in closedBall (0 : R3) (2 * R), ‖helmholtzGreen3D k z‖ₑ ^ 2 :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal ((2 * R) / (4 * Real.pi)) :=
        lintegral_eNorm_sq_helmholtzGreen3D_closedBall k (by positivity)
    _ = ENNReal.ofReal (R / (2 * Real.pi)) := by congr 1; ring

/-- The volume potential is bounded on `closedBall 0 R`, with main's constant. -/
theorem norm_helmholtzVolumeRaw_le_of_norm_le (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3}
    (hxR : ‖x‖ ≤ R) :
    ‖helmholtzVolumeRaw k η u x‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hHolder : ∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) *
        (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le_of_norm_le k hX hR hXsub hxR)
              (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
          (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  have hint_le : ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
    calc ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ :=
          norm_integral_le_integral_norm _
      _ = (∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
          integral_norm_eq_lintegral_eNorm hprod_mble
      _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
      _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
          ENNReal.toReal_ofReal (by positivity)
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  calc k ^ 2 * ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg k)
    _ = k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by ring

/-- The volume potential is a.e.-strongly measurable on all of `ℝ³`. -/
theorem aestronglyMeasurable_helmholtzVolumeRaw_volume (k : ℝ) (η : SupportedL2 X hX)
    (u : LInfR3 X) : AEStronglyMeasurable (helmholtzVolumeRaw k η u) (volume : Measure R3) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      ((volume : Measure R3).prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y) ∂μX) volume :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

/-- **Zero far field ⇒ the volume potential is in every `L^p(ℝ³)`** (bounded on the ball,
zero outside it by Rellich, R3). -/
theorem memLp_helmholtzVolumeRaw_of_farField_eq_zero {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) (p : ℝ≥0∞) :
    MemLp (helmholtzVolumeRaw k η u) p volume := by
  have hw : (closedBall (0 : R3) R).indicator (helmholtzVolumeRaw k η u) =
      helmholtzVolumeRaw k η u := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hxR : R < ‖x‖ := by
        simpa [mem_closedBall, dist_zero_right, not_le] using hx
      exact (helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le hXsub η u hff hxR).symm
  rw [← hw, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure ((volume : Measure R3).restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  refine MemLp.of_bound (aestronglyMeasurable_helmholtzVolumeRaw_volume k η u).restrict
    (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact norm_helmholtzVolumeRaw_le_of_norm_le k hR hXsub η u
    (by simpa [mem_closedBall, dist_zero_right] using hx)

end WholeSpace

/-! ## Section 3: homogeneous solutions solve the very weak equation on `ℝ³` -/

section Homogeneous

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ}

/-- A homogeneous solution agrees on `X` with its volume potential. -/
theorem ae_helmholtzVolumeRaw_eq_of_homogeneous (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), helmholtzVolumeRaw k η u y = u y := by
  have h := helmholtzVolumeOp_coeFn k hX hR hXsub η u
  have hu' : helmholtzVolumeOp k hX hR hXsub η u = u := hu
  rw [hu'] at h
  filter_upwards [h] with y hy
  exact hy.symm

/-- **The whole-space very weak equation:** if `V_k(η) u = u` and the potential
`w = V_k(η) u` is integrable on `ℝ³`, then
`∫ w (Δφ + k²(1 + 1_X η) φ) = 0` for every smooth compactly supported `φ`. -/
theorem helmholtzVolumeRaw_weak_of_homogeneous (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u)
    (hw1 : Integrable (helmholtzVolumeRaw k η u) volume) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x : R3, helmholtzVolumeRaw k η u x *
        (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0 := by
  have hwu := ae_helmholtzVolumeRaw_eq_of_homogeneous hX k hR hXsub η hu
  set w := helmholtzVolumeRaw k η u with hw_def
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set Φ : 𝓢(R3, ℂ) := hφc.toSchwartzMap hφ
  set ψ : 𝓢(R3, ℂ) := Δ Φ + ((k : ℂ) ^ 2) • Φ
  have hψ : ∀ x, ψ x = Δ φ x + (k : ℂ) ^ 2 * φ x := fun x => by
    simp [ψ, Φ, SchwartzMap.laplacian_apply, smul_eq_mul]
    rfl
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hφbdd : MemLp φ ⊤ μX := (Φ.memLp ⊤ (volume : Measure R3)).restrict X
  -- the two pieces
  have hI1 : Integrable (fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) volume := by
    have h := hw1.mul_of_top_left (ψ.memLp ⊤ (volume : Measure R3))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, hψ]
  have hηuφ : Integrable (fun y => (η : L2R 3) y * u y * φ y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1.mul_of_top_left hφbdd
  have hηwφ : Integrable (fun y => (η : L2R 3) y * w y * φ y) μX := by
    refine hηuφ.congr ?_
    filter_upwards [hwu] with y hy
    rw [hy]
  have hI2 : Integrable (fun x => (k : ℂ) ^ 2 *
      X.indicator (fun y => (η : L2R 3) y * w y * φ y) x) volume :=
    ((integrable_indicator_iff hX).mpr hηwφ).const_mul _
  have hsplit : (fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x)) =
      fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        (k : ℂ) ^ 2 * X.indicator (fun y => (η : L2R 3) y * w y * φ y) x := by
    funext x
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
  rw [hsplit, integral_add hI1 hI2, integral_const_mul, integral_indicator hX,
    helmholtz_volumeRaw_distributional_of_compactSupport k hR hXsub η u hφ hφc]
  have hcongr : ∫ y in X, (η : L2R 3) y * w y * φ y = ∫ y in X, (η : L2R 3) y * u y * φ y := by
    refine integral_congr_ae ?_
    filter_upwards [hwu] with y hy
    rw [hy]
  rw [hcongr]
  ring

/-- **Uniqueness from zero far field for bounded contrasts (R3 + R4):** for `k > 0` and a
contrast `η` with `‖η‖ ≤ B` a.e. on `X` (any complex values), every homogeneous solution
`V_k(η) u = u` whose far field vanishes on `S²` is zero. -/
theorem eq_zero_of_homogeneous_of_farField_eq_zero {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) : u = 0 := by
  have hwu := ae_helmholtzVolumeRaw_eq_of_homogeneous hX k hR hXsub η hu
  set w := helmholtzVolumeRaw k η u with hw_def
  have hw2 : MemLp w 2 volume := memLp_helmholtzVolumeRaw_of_farField_eq_zero hk hR hXsub η u hff 2
  have hw1 : Integrable w volume := memLp_one_iff_integrable.mp
    (memLp_helmholtzVolumeRaw_of_farField_eq_zero hk hR hXsub η u hff 1)
  have hsupp : ∀ᵐ x ∂(volume : Measure R3), x ∉ closedBall (0 : R3) R → w x = 0 :=
    Eventually.of_forall fun x hx => helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le
      hXsub η u hff (by simpa [mem_closedBall, dist_zero_right, not_le] using hx)
  have hηm : AEStronglyMeasurable (X.indicator ((η : L2R 3) : R3 → ℂ)) volume :=
    (Lp.aestronglyMeasurable (η : L2R 3)).indicator hX
  have hηB : ∀ᵐ x ∂(volume : Measure R3), ‖X.indicator ((η : L2R 3) : R3 → ℂ) x‖ ≤ max B 0 := by
    have h := (ae_restrict_iff' hX).mp hη
    filter_upwards [h] with x hx
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX]; exact (hx hxX).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hxX, norm_zero]; exact le_max_right _ _
  have hw0 : w =ᵐ[volume] 0 :=
    helmholtz_unique_continuation_3D (k := k) hw2 hsupp hηm hηB
      (fun φ hφ hφc => helmholtzVolumeRaw_weak_of_homogeneous hX k hR hXsub η hu hw1 hφ hφc)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hwu, ae_restrict_of_ae hw0] with y h1 h2
  rw [← h1, h2, Pi.zero_apply]

/-- **Uniqueness for passive bounded contrasts (R2 + R3 + R4):** for `k > 0` and `η` with
`0 ≤ Im η` and `‖η‖ ≤ B` a.e. on `X`, the homogeneous Lippmann–Schwinger equation has only
`u = 0`. -/
theorem eq_zero_of_homogeneous_of_passive_of_bounded {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) : u = 0 :=
  eq_zero_of_homogeneous_of_farField_eq_zero hX hk hR hXsub η hη hu
    (farFieldAmplitude3D_eq_zero_of_homogeneous hX hk hR hXsub η hpassive hu).2.2

/-- **FORWARD FIELD EXISTENCE AT REAL `k` (link 1):** for EVERY `k > 0` and EVERY contrast
`η ∈ SupportedL2 X hX` with `0 ≤ Im η` and `‖η‖ ≤ B` a.e. on `X`, the outgoing 3D Helmholtz
Lippmann–Schwinger operator is non-resonant: `IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`.
No smallness, no hypothesis beyond passivity and boundedness. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded {k : ℝ} (hk : 0 < k)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
  (isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_passive_of_bounded hX hk hR hXsub η hpassive hη hu

/-- **The downstream hypothesis, discharged:** for main's concrete 3D outgoing Helmholtz system
(any direction `θ`, any mask `Y`), `IsUnit (1 - S.G η)` for every `k > 0` and every passive
bounded contrast. -/
theorem isUnit_one_sub_helmholtz3DSystem_G_of_passive_of_bounded {k : ℝ} (hk : 0 < k)
    (θ : R3) {Y : Set R3} (hY : MeasurableSet Y) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) :
    IsUnit (1 - (helmholtz3DSystem k θ hX hY hR hXsub).G η) :=
  (isUnit_one_sub_helmholtz3DSystem_G_iff hX k hR hXsub θ hY η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_passive_of_bounded hX hk hR hXsub η hpassive hη hu

/-- **Unique forward field:** for every `k > 0`, every passive bounded contrast and every incident
field `u₀ ∈ L^∞(X)`, the Lippmann–Schwinger equation `u = u₀ + V_k(η) u` has exactly one solution
in `L^∞(X)`. -/
theorem existsUnique_lippmannSchwinger_of_passive_of_bounded {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) (u₀ : LInfR3 X) :
    ∃! u : LInfR3 X, u = u₀ + helmholtzVolumeBilin k hX hR hXsub η u := by
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded hX hk hR hXsub η hpassive hη)
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique u₀
  refine ⟨u, ?_, fun v hv => huniq v ?_⟩
  · have h : u - helmholtzVolumeBilin k hX hR hXsub η u = u₀ := by simpa using hu
    exact sub_eq_iff_eq_add.mp h
  · have h : v - helmholtzVolumeBilin k hX hR hXsub η v = u₀ := sub_eq_iff_eq_add.mpr hv
    simpa using h

end Homogeneous

end MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
