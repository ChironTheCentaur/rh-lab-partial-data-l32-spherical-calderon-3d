/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Constructive Super-Ewald Porous Witnesses & General `d`-Dimensional Riesz Layer-Cake Integrals

Bridge 4, Rung 5A: proves **explicit, positive-measure non-vacuity** of the closed-form
super-resolved 3D nonlinear Helmholtz diffraction tomography theorem (`HelmholtzVolumeScattering`)
strictly beyond the Ewald diffraction sphere, extends the single-ball porosity construction to
**arbitrary finite multi-particle spherical scatterer ensembles**, and generalizes the 3D Helmholtz
layer-cake `L²` integral to **all dimensions `d ≥ 1` and all subcritical Riesz kernels
`‖z‖^{-α}` (`0 < α < d / 2`)**.

## Main results

1. **Constructive Porosity of Balls and Finite Multi-Particle Ensembles in `ℝᵈ` (`d ≥ 1`):**
   - `porousOnLines_closedBall` & `porousOnBalls_closedBall`: any closed ball `closedBall c r` with
     `r ≤ α₀ / 8` is `(1 / 4)`-porous on lines and balls across `(α₀, α₁)`.
   - `porousOnLines_biUnion_closedBall` & `porousOnBalls_biUnion_closedBall`: by pigeonhole along
     every segment `[y₁, y₂]` of length `R ∈ (α₀, α₁)`, ANY finite union of `N` closed balls
     `⋃ i ∈ s, closedBall (c i) r` with `r ≤ α₀ / (8 * (N + 1))` is constructively
     `(1 / (4 * (N + 1)))`-porous on lines and balls across `(α₀, α₁)`.
2. **Exact `d`-Dimensional Riesz-Kernel Layer-Cake `L²` Identity (`d ≥ 1`, `0 < α < d / 2`):**
   - `lintegral_inv_norm_rpow_ball_Rd`: proves the exact closed-form integral
     $$\int^-_{B_d(0, R)} \|z\|^{-2\alpha}\,dz =
       \mathrm{ofReal}\!\left(\frac{\pi^{d/2}}{\Gamma(d/2 + 1)} \cdot
         \frac{d}{d - 2\alpha} \cdot R^{d - 2\alpha}\right)$$
     and its translation-invariant scatterer-domain bound `lintegral_inv_norm_rpow_sub_le_Rd`,
     recovering the 3D Helmholtz identity (`d = 3, α = 1`) as a special case.
3. **Nonzero Concrete `SupportedL2` Contrasts & Non-Vacuous 3D Super-Ewald Helmholtz Recovery:**
   - `supportedIndicator`, `norm_supportedIndicator`, `supportedIndicator_ne_zero`: constructs
     explicit nonzero `L²`-supported contrasts `1_X ∈ SupportedL2 X hX` with exact norm
     `√(volume X).toReal`.
   - `superEwaldMask3D`: explicit positive-volume 3D frequency ball `closedBall ζ₀ (1/8)` centered
     at `ζ₀ = (|k| / π + 2) • e₀`, proved **100% disjoint from the Ewald diffraction sphere
     `closedBall 0 (|k| / π)`** (`∀ ζ ∈ Y, |k| / π < ‖ζ‖`).
   - `exists_nonvacuous_superEwald_helmholtz3D_recovery`: for EVERY wavenumber `k : ℝ` and EVERY
     illumination direction `θ : ℝ³`, constructs explicit positive-volume `(X, Y)` with `Y`
     strictly outside the Ewald ball and an explicit **strictly nonzero** scatterer contrast
     `η₀ ∈ SupportedL2 X hX` (`η₀ ≠ 0`) satisfying the literal 3D outgoing Helmholtz
     Lippmann–Schwinger PDE and recovered identically by the `O(n²)` closed-form FUP-preconditioned
     Inverse Born Series.
   - `exists_nonvacuous_multiParticle_helmholtz3D_recovery`: extends the constructive non-vacuous
     super-Ewald 3D Helmholtz recovery witness to ANY finite ensemble of `N ≥ 1` spherical
     nanoparticle scatterers inside `[-1/2, 1/2]³`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: Constructive porosity of balls and finite multi-particle ensembles in `ℝᵈ` -/

section ConstructivePorosity

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- **Constructive Line-Porosity of a Single Closed Ball:**
For any `0 ≤ α₀`, any center `c : ℝᵈ`, and any radius `r ≤ α₀ / 8`, `closedBall c r` is
`(1 / 4)`-porous on lines across scales `(α₀, α₁)`. -/
theorem porousOnLines_closedBall {α₀ α₁ r : ℝ} (hα₀ : 0 ≤ α₀) (hr : r ≤ α₀ / 8) (c : ℝᵈ) :
    PorousOnLines (1 / 4) α₀ α₁ (Metric.closedBall c r) := by
  intro R hR y₁ y₂ hdist
  have hR_pos : 0 < R := lt_of_le_of_lt hα₀ hR.1
  have htri : R ≤ dist y₁ c + dist y₂ c := by
    calc R = dist y₁ y₂ := hdist.symm
      _ ≤ dist y₁ c + dist c y₂ := dist_triangle y₁ c y₂
      _ = dist y₁ c + dist y₂ c := by rw [dist_comm c y₂]
  have hex : ∃ x ∈ segment ℝ y₁ y₂, R / 2 ≤ dist x c := by
    by_cases h1 : R / 2 ≤ dist y₁ c
    · exact ⟨y₁, left_mem_segment ℝ y₁ y₂, h1⟩
    · exact ⟨y₂, right_mem_segment ℝ y₁ y₂, by linarith⟩
  obtain ⟨x, hx_seg, hx_dist⟩ := hex
  refine ⟨x, hx_seg, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzx, hzc⟩
  rw [Metric.mem_closedBall] at hzx hzc
  have hle : dist x c ≤ dist z x + dist z c := by
    calc dist x c ≤ dist x z + dist z c := dist_triangle x z c
      _ = dist z x + dist z c := by rw [dist_comm x z]
  linarith [hR.1]

/-- **Constructive Ball-Porosity of a Single Closed Ball (`d ≥ 1`):**
Any closed ball `closedBall c r` with `r ≤ α₀ / 8` is `(1 / 4)`-porous on balls across
`(α₀, α₁)`. -/
theorem porousOnBalls_closedBall (hd : 1 ≤ d) {α₀ α₁ r : ℝ} (hα₀ : 0 ≤ α₀) (hr : r ≤ α₀ / 8)
    (c : ℝᵈ) : PorousOnBalls (1 / 4) α₀ α₁ (Metric.closedBall c r) :=
  porousOnBalls_of_porousOnLines hd hα₀ (porousOnLines_closedBall hα₀ hr c)

/-- **Constructive Line-Porosity of Any Finite Multi-Particle Ensemble of `N` Spheres:**
For any finite family `s` of `N = s.card` centers `c : ι → ℝᵈ` and any radius
`r ≤ α₀ / (8 * (N + 1))` (`0 ≤ α₀`), the union `⋃ i ∈ s, closedBall (c i) r` is constructively
`(1 / (4 * (N + 1)))`-porous on lines across scales `(α₀, α₁)`. -/
theorem porousOnLines_biUnion_closedBall {ι : Type*} (s : Finset ι) (c : ι → ℝᵈ)
    {α₀ α₁ r : ℝ} (hα₀ : 0 ≤ α₀) (hr : r ≤ α₀ / (8 * (s.card + 1 : ℝ))) :
    PorousOnLines (1 / (4 * (s.card + 1 : ℝ))) α₀ α₁ (⋃ i ∈ s, Metric.closedBall (c i) r) := by
  intro R hR y₁ y₂ hdist
  have hR_pos : 0 < R := lt_of_le_of_lt hα₀ hR.1
  by_cases hs : s = ∅
  · refine ⟨y₁, left_mem_segment ℝ y₁ y₂, ?_⟩
    simp [hs]
  have hN_pos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  set N : ℕ := s.card
  set ν : ℝ := 1 / (4 * (N + 1 : ℝ))
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let p : Fin (N + 1) → ℝᵈ := fun j =>
    (1 - (j.1 : ℝ) / (N : ℝ)) • y₁ + ((j.1 : ℝ) / (N : ℝ)) • y₂
  have hp_seg : ∀ j : Fin (N + 1), p j ∈ segment ℝ y₁ y₂ := fun j => by
    have hj_le : (j.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have ht_nn : 0 ≤ (j.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNR_pos.le
    have ht_le1 : (j.1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr hj_le
    exact ⟨1 - (j.1 : ℝ) / (N : ℝ), (j.1 : ℝ) / (N : ℝ), sub_nonneg.mpr ht_le1, ht_nn,
      sub_add_cancel _ _, rfl⟩
  have hp_dist : ∀ j k : Fin (N + 1), j ≠ k → R / (N : ℝ) ≤ dist (p j) (p k) := by
    intro j k hjk
    have hsub : p j - p k = (((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ)) • (y₂ - y₁) := by
      simp only [p]
      have h1 : (1 - (j.1 : ℝ) / (N : ℝ)) - (1 - (k.1 : ℝ) / (N : ℝ)) =
          -(((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ)) := by ring
      have h2 : (j.1 : ℝ) / (N : ℝ) - (k.1 : ℝ) / (N : ℝ) =
          ((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ) := by ring
      calc (1 - (j.1 : ℝ) / (N : ℝ)) • y₁ + ((j.1 : ℝ) / (N : ℝ)) • y₂ -
            ((1 - (k.1 : ℝ) / (N : ℝ)) • y₁ + ((k.1 : ℝ) / (N : ℝ)) • y₂)
          = ((1 - (j.1 : ℝ) / (N : ℝ)) - (1 - (k.1 : ℝ) / (N : ℝ))) • y₁ +
            ((j.1 : ℝ) / (N : ℝ) - (k.1 : ℝ) / (N : ℝ)) • y₂ := by module
        _ = (-(((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ))) • y₁ +
            (((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ)) • y₂ := by rw [h1, h2]
        _ = (((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ)) • (y₂ - y₁) := by module
    have hdiff_ge1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
      have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hnorm_y : ‖y₂ - y₁‖ = R := by
      rw [← dist_eq_norm, dist_comm, hdist]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hNR_pos, hnorm_y]
    calc R / (N : ℝ) = (1 / (N : ℝ)) * R := by ring
      _ ≤ (|(j.1 : ℝ) - (k.1 : ℝ)| / (N : ℝ)) * R := by
          gcongr
  by_contra hnone
  push Not at hnone
  have hhit : ∀ j : Fin (N + 1), ∃ i : s, dist (p j) (c i.1) ≤ ν * R + r := by
    intro j
    obtain ⟨z, hzp, hzu⟩ := hnone (p j) (hp_seg j)
    rw [Set.mem_iUnion₂] at hzu
    obtain ⟨i, his, hzc⟩ := hzu
    rw [Metric.mem_closedBall] at hzp hzc
    refine ⟨⟨i, his⟩, ?_⟩
    calc dist (p j) (c i) ≤ dist (p j) z + dist z (c i) := dist_triangle (p j) z (c i)
      _ = dist z (p j) + dist z (c i) := by rw [dist_comm]
      _ ≤ ν * R + r := add_le_add hzp hzc
  choose f hf using hhit
  have hcard : Fintype.card {i // i ∈ s} < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_self N
  obtain ⟨j, k, hjk, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hle : R / (N : ℝ) ≤ 2 * (ν * R + r) := by
    calc R / (N : ℝ) ≤ dist (p j) (p k) := hp_dist j k hjk
      _ ≤ dist (p j) (c (f j).1) + dist (c (f j).1) (p k) := dist_triangle _ _ _
      _ = dist (p j) (c (f j).1) + dist (p k) (c (f k).1) := by
          rw [dist_comm (c (f j).1) (p k), hfeq]
      _ ≤ (ν * R + r) + (ν * R + r) := add_le_add (hf j) (hf k)
      _ = 2 * (ν * R + r) := by ring
  have hr_lt : r < R / (8 * (N + 1 : ℝ)) := by
    calc r ≤ α₀ / (8 * (N + 1 : ℝ)) := hr
      _ < R / (8 * (N + 1 : ℝ)) := by gcongr; exact hR.1
  have h2_lt : 2 * (ν * R + r) < R / (N : ℝ) := by
    have h2ν : 2 * (ν * R) = R / (2 * (N + 1 : ℝ)) := by
      dsimp only [ν]; field_simp [hN1_pos.ne']; ring
    have h2r : 2 * r < R / (4 * (N + 1 : ℝ)) := by
      calc 2 * r < 2 * (R / (8 * (N + 1 : ℝ))) := by linarith
        _ = R / (4 * (N + 1 : ℝ)) := by field_simp [hN1_pos.ne']; ring
    have hsum : R / (2 * (N + 1 : ℝ)) + R / (4 * (N + 1 : ℝ)) =
        3 * R / (4 * (N + 1 : ℝ)) := by
      field_simp [hN1_pos.ne']; ring
    have h34 : 3 * R / (4 * (N + 1 : ℝ)) < R / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N + 1 : ℝ)) hNR_pos]
      nlinarith
    linarith
  linarith

/-- **Constructive Ball-Porosity of Any Finite Multi-Particle Ensemble (`d ≥ 1`):**
Any finite union of `N = s.card` closed balls of radius `r ≤ α₀ / (8 * (N + 1))` is
`(1 / (4 * (N + 1)))`-porous on balls across `(α₀, α₁)`. -/
theorem porousOnBalls_biUnion_closedBall (hd : 1 ≤ d) {ι : Type*} (s : Finset ι) (c : ι → ℝᵈ)
    {α₀ α₁ r : ℝ} (hα₀ : 0 ≤ α₀) (hr : r ≤ α₀ / (8 * (s.card + 1 : ℝ))) :
    PorousOnBalls (1 / (4 * (s.card + 1 : ℝ))) α₀ α₁ (⋃ i ∈ s, Metric.closedBall (c i) r) :=
  porousOnBalls_of_porousOnLines hd hα₀ (porousOnLines_biUnion_closedBall s c hα₀ hr)

end ConstructivePorosity

/-! ### Section 2: General `d`-dimensional Riesz-kernel (`‖z‖^{-α}`, `0 < α < d / 2`) layer-cake -/

section RieszLayerCakeRd

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Unit-ball volume constant `ω_d = (√π)^d / Γ(d/2 + 1)` in `ℝᵈ`. -/
def unitBallVolConst (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallVolConst_pos (d : ℕ) : 0 < unitBallVolConst d := by
  unfold unitBallVolConst
  have h1 : 0 < Real.sqrt Real.pi ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos h1 h2

theorem volume_ball_Rd (hd : 1 ≤ d) (x : ℝᵈ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (unitBallVolConst d * r ^ d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, unitBallVolConst, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]

/-- **Exact `d`-Dimensional Riesz-Kernel Layer-Cake `L²` Identity (`d ≥ 1`, `0 < α < d / 2`):**
$$\int^-_{z \in B_d(0, R)} \mathrm{ofReal}\!\big((\|z\|^{2\alpha})^{-1}\big) =
  \mathrm{ofReal}\!\left(\omega_d \cdot \frac{d}{d - 2\alpha} \cdot R^{d - 2\alpha}\right).$$
Specializes at `(d = 3, α = 1)` to the 3D outgoing Helmholtz identity `4π R`. -/
theorem lintegral_inv_norm_rpow_ball_Rd (hd : 1 ≤ d) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : ℝᵈ) R, ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹) =
      ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
        R ^ ((d : ℝ) - 2 * α)) := by
  set μB : Measure ℝᵈ := (volume : Measure ℝᵈ).restrict (Metric.ball (0 : ℝᵈ) R)
  set f : ℝᵈ → ℝ := fun z => (‖z‖ ^ (2 * α))⁻¹
  have h2α : 0 < 2 * α := by positivity
  have hd_sub : 0 < (d : ℝ) - 2 * α := sub_pos.mpr hαd
  have hω_pos : 0 < unitBallVolConst d := unitBallVolConst_pos d
  have hf_nn : 0 ≤ᵐ[μB] f := Eventually.of_forall fun z => by
    dsimp only [f]; exact inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg z) _)
  have hf_mble : AEMeasurable f μB :=
    ((continuous_norm.measurable.pow_const (2 * α)).inv).aemeasurable
  rw [lintegral_eq_lintegral_meas_lt μB hf_nn hf_mble]
  have hlevel : ∀ t : ℝ, 0 < t →
      μB {z : ℝᵈ | t < f z} =
        ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d) := by
    intro t ht
    have hset_eq : {z : ℝᵈ | t < f z} ∩ Metric.ball (0 : ℝᵈ) R =
        Metric.ball (0 : ℝᵈ) (min R (t ^ (-(2 * α)⁻¹))) \ {(0 : ℝᵈ)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        Set.mem_sdiff, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨hzf, hzR⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          simp only [norm_zero, Real.zero_rpow h2α.ne', inv_zero] at hzf
          linarith
        have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hpow_lt : ‖z‖ ^ (2 * α) < t⁻¹ :=
          (lt_inv_comm₀ (Real.rpow_pos_of_pos hnz_pos _) ht).mpr hzf
        have hlt_rpow : ‖z‖ < t ^ (-(2 * α)⁻¹) := by
          have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hnz_pos.le _) hpow_lt (inv_pos.mpr h2α)
          rw [← Real.rpow_mul hnz_pos.le, mul_inv_cancel₀ h2α.ne', Real.rpow_one,
            Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
          exact h1
        exact ⟨lt_min hzR hlt_rpow, hz0⟩
      · rintro ⟨hzmin, hz0⟩
        have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hzR : ‖z‖ < R := lt_of_lt_of_le hzmin (min_le_left _ _)
        have hzr : ‖z‖ < t ^ (-(2 * α)⁻¹) := lt_of_lt_of_le hzmin (min_le_right _ _)
        have hpow_lt : ‖z‖ ^ (2 * α) < t⁻¹ := by
          have h1 := Real.rpow_lt_rpow hnz_pos.le hzr h2α
          rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ h2α.ne', Real.rpow_neg_one] at h1
          exact h1
        have hzf : t < (‖z‖ ^ (2 * α))⁻¹ :=
          (lt_inv_comm₀ ht (Real.rpow_pos_of_pos hnz_pos _)).mpr hpow_lt
        exact ⟨hzf, hzR⟩
    have hmeas_lt : MeasurableSet {z : ℝᵈ | t < f z} :=
      measurableSet_lt measurable_const ((continuous_norm.measurable.pow_const (2 * α)).inv)
    have hsing : volume ({(0 : ℝᵈ)} : Set ℝᵈ) = 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact measure_singleton (0 : ℝᵈ)
    rw [Measure.restrict_apply hmeas_lt, hset_eq, measure_sdiff_null hsing]
    exact volume_ball_Rd hd 0 (le_min hR.le (Real.rpow_nonneg ht.le _))
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), μB {z : ℝᵈ | t < f z}) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => hlevel t ht
  rw [hcongr]
  set c : ℝ := (R ^ (2 * α))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c ∪ Set.Ioi c :=
    (Set.Ioc_union_Ioi_eq_Ioi hc.le).symm
  rw [hunion, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 : (∫⁻ t in Set.Ioc (0 : ℝ) c,
      ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d)) =
      ENNReal.ofReal (unitBallVolConst d * R ^ ((d : ℝ) - 2 * α)) := by
    have heq1 : (∫⁻ t in Set.Ioc (0 : ℝ) c,
        ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d)) =
        ∫⁻ _ in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (unitBallVolConst d * R ^ d) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hR_le : R ≤ t ^ (-(2 * α)⁻¹) := by
        have hpow : R ^ (2 * α) ≤ t⁻¹ :=
          (le_inv_comm₀ ht.1 (Real.rpow_pos_of_pos hR _)).mp ht.2
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hR.le _) hpow (inv_nonneg.mpr h2α.le)
        rw [← Real.rpow_mul hR.le, mul_inv_cancel₀ h2α.ne', Real.rpow_one,
          Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le] at h1
        exact h1
      rw [min_eq_left hR_le]
    rw [heq1, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ unitBallVolConst d * R ^ d)]
    congr 1
    dsimp only [c]
    rw [mul_assoc, ← Real.rpow_natCast R d, Real.rpow_sub hR, div_eq_mul_inv]
  have hpart2 : (∫⁻ t in Set.Ioi c,
      ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d)) =
      ENNReal.ofReal (unitBallVolConst d * ((2 * α) / ((d : ℝ) - 2 * α)) *
        R ^ ((d : ℝ) - 2 * α)) := by
    have heq2 : (∫⁻ t in Set.Ioi c,
        ENNReal.ofReal (unitBallVolConst d * (min R (t ^ (-(2 * α)⁻¹))) ^ d)) =
        ∫⁻ t in Set.Ioi c,
          ENNReal.ofReal (unitBallVolConst d) *
            ENNReal.ofReal (t ^ (-((d : ℝ) / (2 * α)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := hc.trans ht
      have hlt_R : t ^ (-(2 * α)⁻¹) < R := by
        have hpow : t⁻¹ < R ^ (2 * α) :=
          (inv_lt_comm₀ ht_pos (Real.rpow_pos_of_pos hR _)).mpr ht
        have h1 := Real.rpow_lt_rpow (inv_nonneg.mpr ht_pos.le) hpow (inv_pos.mpr h2α)
        rw [← Real.rpow_mul hR.le, mul_inv_cancel₀ h2α.ne', Real.rpow_one,
          Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le] at h1
        exact h1
      rw [min_eq_right hlt_R.le, ENNReal.ofReal_mul hω_pos.le]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      ring
    rw [heq2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hexp_lt : -((d : ℝ) / (2 * α)) < -1 := by
      have : 1 < (d : ℝ) / (2 * α) := (one_lt_div h2α).mpr hαd
      linarith
    have hint : IntegrableOn (fun t : ℝ => t ^ (-((d : ℝ) / (2 * α)))) (Set.Ioi c) volume :=
      integrableOn_Ioi_rpow_of_lt hexp_lt hc
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi c)]
        (fun t : ℝ => t ^ (-((d : ℝ) / (2 * α)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hc.trans ht).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt hexp_lt hc]
    have hpow : c ^ (-((d : ℝ) / (2 * α)) + 1) = R ^ ((d : ℝ) - 2 * α) := by
      dsimp only [c]
      rw [Real.inv_rpow (Real.rpow_nonneg hR.le _), ← Real.rpow_neg (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul hR.le]
      congr 1
      field_simp [h2α.ne']
      ring
    rw [hpow, ← ENNReal.ofReal_mul hω_pos.le]
    congr 1
    have hdenom : -((d : ℝ) / (2 * α)) + 1 = -(((d : ℝ) - 2 * α) / (2 * α)) := by
      field_simp [h2α.ne']
      ring
    rw [hdenom]
    field_simp [h2α.ne', hd_sub.ne']
  rw [hpart1, hpart2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hd_sub.ne']
  ring

/-- **Translation-Invariant `d`-Dimensional Riesz-Kernel `L²` Bound on Bounded Scatterers:**
For any `d ≥ 1`, `0 < α < d / 2`, measurable `X ⊆ closedBall (0 : ℝᵈ) R` (`R > 0`), and every
`x ∈ X`:
$$\int^-_{y \in X} \mathrm{ofReal}\!\big((\|x - y\|^{2\alpha})^{-1}\big) \le
  \mathrm{ofReal}\!\left(\omega_d \cdot \frac{d}{d - 2\alpha} \cdot (2 R)^{d - 2\alpha}\right).$$ -/
theorem lintegral_inv_norm_rpow_sub_le_Rd (hd : 1 ≤ d) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R)
    {X : Set ℝᵈ} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : ℝᵈ) R)
    {x : ℝᵈ} (hx : x ∈ X) :
    ∫⁻ y in X, ENNReal.ofReal ((‖x - y‖ ^ (2 * α))⁻¹) ≤
      ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
        (2 * R) ^ ((d : ℝ) - 2 * α)) := by
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
  have hball_ae : (Metric.closedBall (0 : ℝᵈ) (2 * R) : Set ℝᵈ) =ᵐ[volume]
      Metric.ball (0 : ℝᵈ) (2 * R) := by
    have : Nontrivial ℝᵈ := ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, by
      intro h
      have h0 := congrArg (fun v : ℝᵈ => v ⟨0, hd⟩) h
      simp at h0⟩⟩
    have hdiff :
        volume (Metric.closedBall (0 : ℝᵈ) (2 * R) \ Metric.ball (0 : ℝᵈ) (2 * R)) = 0 := by
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
    rw [ae_eq_set]
    exact ⟨hdiff, by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]⟩
  calc ∫⁻ y in X, ENNReal.ofReal ((‖x - y‖ ^ (2 * α))⁻¹)
      = ∫⁻ y : ℝᵈ, X.indicator (fun y => ENNReal.ofReal ((‖x - y‖ ^ (2 * α))⁻¹)) y :=
        (lintegral_indicator hX _).symm
    _ ≤ ∫⁻ y : ℝᵈ, (Metric.closedBall (0 : ℝᵈ) (2 * R)).indicator
          (fun z => ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹)) (x - y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ X
        · have hyR : ‖y‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
          have hxy : x - y ∈ Metric.closedBall (0 : ℝᵈ) (2 * R) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := add_le_add hxR hyR
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = ∫⁻ z : ℝᵈ, (Metric.closedBall (0 : ℝᵈ) (2 * R)).indicator
          (fun z => ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹)) z :=
        ((volume : Measure ℝᵈ).measurePreserving_sub_left x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding _
    _ = ∫⁻ z in Metric.closedBall (0 : ℝᵈ) (2 * R), ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹) :=
        lintegral_indicator measurableSet_closedBall _
    _ = ∫⁻ z in Metric.ball (0 : ℝᵈ) (2 * R), ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹) := by
        rw [Measure.restrict_congr_set hball_ae]
    _ = ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
          (2 * R) ^ ((d : ℝ) - 2 * α)) :=
        lintegral_inv_norm_rpow_ball_Rd hd hα0 hαd (by positivity)

end RieszLayerCakeRd

/-! ### Section 3: Nonzero `SupportedL2` contrasts & 3D super-Ewald Helmholtz recovery -/

section NonVacuousSuperEwald3D

/-- Concrete `L²`-supported indicator contrast `1_X ∈ SupportedL2 X hX` for any measurable finite-
measure set `X ⊆ ℝᵈ`. -/
def supportedIndicator {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) : SupportedL2 X hX :=
  ⟨(memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).toLp
      (X.indicator fun _ => (1 : ℂ)), by
    rw [mem_supportedL2_iff]
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX
        ((memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).toLp
          (X.indicator fun _ => (1 : ℂ))),
      (memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).coeFn_toLp]
      with x hx1 hx2
    rw [hx1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx, hx2]
    · rw [Set.indicator_of_notMem hx, hx2, Set.indicator_of_notMem hx]⟩

theorem norm_supportedIndicator {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) :
    ‖supportedIndicator X hX hXfin‖ = Real.sqrt (volume X).toReal := by
  change ‖(memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).toLp
    (X.indicator fun _ => (1 : ℂ))‖ = _
  rw [Lp.norm_toLp, eLpNorm_indicator_const hX.nullMeasurableSet (by norm_num) (by norm_num)]
  simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]

theorem norm_supportedIndicator_pos {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hX : MeasurableSet X) (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤) :
    0 < ‖supportedIndicator X hX hXfin‖ := by
  rw [norm_supportedIndicator]
  exact Real.sqrt_pos.mpr (ENNReal.toReal_pos hXpos.ne' hXfin)

theorem supportedIndicator_ne_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hX : MeasurableSet X) (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤) :
    supportedIndicator X hX hXfin ≠ 0 :=
  norm_pos_iff.mp (norm_supportedIndicator_pos X hX hXpos hXfin)

/-- Explicit 3D super-Ewald unobserved frequency ball `closedBall ζ₀ (1/8)` centered at
`ζ₀ = (|k| / π + 2) • e₀`, lying **strictly outside the entire Ewald diffraction sphere
`closedBall 0 (|k| / π)`**. -/
def superEwaldMask3D (k : ℝ) : Set R3 :=
  Metric.closedBall ((|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 8)

theorem measurableSet_superEwaldMask3D (k : ℝ) : MeasurableSet (superEwaldMask3D k) :=
  measurableSet_closedBall

theorem volume_superEwaldMask3D_pos (k : ℝ) : 0 < volume (superEwaldMask3D k) := by
  unfold superEwaldMask3D
  rw [volume_closedBall_R3 _ (by norm_num)]
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Every frequency `ζ ∈ superEwaldMask3D k` satisfies `|k| / π < ‖ζ‖`, i.e., `superEwaldMask3D k`
is **100% disjoint from the Ewald diffraction sphere `closedBall 0 (|k| / π)`**. -/
theorem superEwaldMask3D_outside_ewaldBall (k : ℝ) {ζ : R3} (hζ : ζ ∈ superEwaldMask3D k) :
    |k| / Real.pi < ‖ζ‖ := by
  set ζ₀ : R3 := (|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hζ₀ : ‖ζ₀‖ = |k| / Real.pi + 2 := by
    have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    dsimp only [ζ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he, mul_one]
  have hd : ‖ζ - ζ₀‖ ≤ 1 / 8 := by
    simpa [superEwaldMask3D, Metric.mem_closedBall, dist_eq_norm, ζ₀] using hζ
  have htri : ‖ζ₀‖ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := by
    calc ‖ζ₀‖ = ‖ζ - (ζ - ζ₀)‖ := by abel_nf
      _ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := norm_sub_le _ _
  linarith

theorem superEwaldMask3D_subset_cube (k : ℝ) {h : ℝ} (hh : 0 < h)
    (hhk : h < (|k| / Real.pi + 3)⁻¹) :
    superEwaldMask3D k ⊆ cube (-h⁻¹) h⁻¹ := by
  intro ζ hζ
  set ζ₀ : R3 := (|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hζ₀ : ‖ζ₀‖ = |k| / Real.pi + 2 := by
    have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    dsimp only [ζ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he, mul_one]
  have hd : ‖ζ - ζ₀‖ ≤ 1 / 8 := by
    simpa [superEwaldMask3D, Metric.mem_closedBall, dist_eq_norm, ζ₀] using hζ
  have hnorm_le : ‖ζ‖ ≤ |k| / Real.pi + 3 := by
    calc ‖ζ‖ = ‖ζ₀ + (ζ - ζ₀)‖ := by abel_nf
      _ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := norm_add_le _ _
      _ ≤ (|k| / Real.pi + 2) + 1 / 8 := add_le_add hζ₀.le hd
      _ ≤ |k| / Real.pi + 3 := by linarith
  have hinv : |k| / Real.pi + 3 < h⁻¹ :=
    (lt_inv_comm₀ (by positivity : 0 < |k| / Real.pi + 3) hh).mpr hhk
  intro i _
  have hi : |ζ i| ≤ ‖ζ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
  have hbi : |ζ i| ≤ h⁻¹ := hi.trans (hnorm_le.trans hinv.le)
  exact abs_le.mp hbi

theorem porousOnLines_superEwaldMask3D (k : ℝ) (h : ℝ) :
    PorousOnLines (1 / 4) 1 h⁻¹ (superEwaldMask3D k) :=
  porousOnLines_closedBall zero_le_one (by norm_num) _

theorem closedBall_zero_subset_cube {d : ℕ} {r : ℝ} (hr : r ≤ 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ cube (-1) 1 := by
  intro x hx i _
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hi : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.mp (hi.trans (hx.trans hr))

/-- Helper: given any nonzero `η₁ ∈ SupportedL2 X hX` and any positive threshold `T > 0`, there
exists a positive scalar multiple `η₀ = c • η₁` (`η₀ ≠ 0`, `0 < ‖η₀‖`) satisfying `M * ‖η₀‖ < T`. -/
theorem exists_nonzero_scaled_below {X : Set R3} {hX : MeasurableSet X}
    (η₁ : SupportedL2 X hX) (hη₁ : 0 < ‖η₁‖) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T) :
    ∃ η₀ : SupportedL2 X hX, η₀ ≠ 0 ∧ 0 < ‖η₀‖ ∧ M * ‖η₀‖ < T := by
  set c : ℝ := T / (2 * (M + 1) * ‖η₁‖)
  have hc_pos : 0 < c := by positivity
  refine ⟨(c : ℂ) • η₁, ?_, ?_, ?_⟩
  · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') (norm_pos_iff.mp hη₁)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_pos hc_pos hη₁
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hEq : c * ‖η₁‖ = T / (2 * (M + 1)) := by
      dsimp only [c]
      field_simp [hη₁.ne', (by linarith : M + 1 ≠ 0)]
    rw [hEq]
    have hM1 : M / (2 * (M + 1)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    calc M * (T / (2 * (M + 1))) = (M / (2 * (M + 1))) * T := by ring
      _ < 1 * T := mul_lt_mul_of_pos_right hM1 hT
      _ = T := one_mul T

/-- Predicate certifying the existence of a **strictly nonzero** scatterer contrast
`η₀ ∈ SupportedL2 X hX` and a closed-form Papoulis–Gerchberg left inverse `K_SR` for the concrete
3D outgoing Helmholtz system `helmholtz3DSystem k θ hX hY ...` such that `S.totalField η₀` solves
the literal 3D outgoing Helmholtz Lippmann–Schwinger PDE a.e. on `X` AND the `O(n²)` closed-form
Inverse Born Series recovers `η₀` identically from `S.forwardMap η₀`. -/
def NonzeroHelmholtz3DClosedFormWitness (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXcube : X ⊆ cube (-1) 1) : Prop :=
  let S := helmholtz3DSystem k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
    (cube_subset_closedBall_sqrt3 hXcube)
  ∃ (η₀ : SupportedL2 X hX) (K_SR : L2R 3 →L[ℂ] SupportedL2 X hX),
    η₀ ≠ 0 ∧ 0 < ‖η₀‖ ∧
    (∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η) ∧
    ((S.totalField η₀ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => planeWaveFun k θ x +
        ((k ^ 2 : ℝ) : ℂ) *
          ∫ y in X, helmholtzGreen3D k (x - y) *
            ((η₀ : L2R 3) y * (S.totalField η₀) y)) ∧
    HasSum (S.invBornTerm K_SR (S.forwardMap η₀)) η₀

theorem nonzeroHelmholtz3DClosedFormWitness_of_contraction (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXcube : X ⊆ cube (-1) 1)
    (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1) :
    NonzeroHelmholtz3DClosedFormWitness k θ hX hY hXcube := by
  unfold NonzeroHelmholtz3DClosedFormWitness
  dsimp only
  obtain ⟨K_SR, _, hK_left, hK_rec⟩ :=
    helmholtz3D_closedForm_of_contraction k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
      (cube_subset_closedBall_sqrt3 hXcube) hnorm hα
  have hrad_pos : 0 < sharpDataRadius ((1 - α)⁻¹) / 2 :=
    half_pos (sharpDataRadius_pos (inv_nonneg.mpr (sub_pos.mpr hα).le))
  obtain ⟨η₀, hη₀_ne, hη₀_pos, hη₀_bd⟩ := exists_nonzero_scaled_below
    (supportedIndicator X hX hXfin) (norm_supportedIndicator_pos X hX hXpos hXfin)
    (by positivity : 0 ≤ k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi))) hrad_pos
  obtain ⟨hPDE, hSum⟩ := hK_rec η₀ hη₀_bd
  exact ⟨η₀, K_SR, hη₀_ne, hη₀_pos, hK_left, hPDE, hSum⟩

/-- **Constructive Non-Vacuous 3D Super-Ewald Closed-Form Nonlinear Helmholtz Recovery Witness:**
For **EVERY** wavenumber `k : ℝ` and **EVERY** illumination direction `θ : ℝ³`, there explicitly
exist a positive-volume measurable 3D scatterer `X ⊆ [-1, 1]³` (`0 < volume X`), a positive-volume
measurable unobserved frequency mask `Y` (`0 < volume Y`) **strictly outside the entire Ewald
diffraction sphere (`∀ ζ ∈ Y, |k| / π < ‖ζ‖`)**, and a `NonzeroHelmholtz3DClosedFormWitness`:
a **strictly nonzero** scatterer contrast `η₀ ∈ SupportedL2 X hX` solving the literal 3D outgoing
Helmholtz Lippmann–Schwinger PDE and recovered identically in closed form by the `O(n²)`
FUP-preconditioned Inverse Born Series from ONLY its frequency-masked 3D scattering data! -/
theorem exists_nonvacuous_superEwald_helmholtz3D_recovery (k : ℝ) (θ : R3) :
    ∃ (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (hXcube : X ⊆ cube (-1) 1),
      0 < volume X ∧ 0 < volume Y ∧
      (∀ ζ ∈ Y, |k| / Real.pi < ‖ζ‖) ∧
      NonzeroHelmholtz3DClosedFormWitness k θ hX hY hXcube := by
  obtain ⟨β, C, h₀, _, _, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) (1 / 4) (by norm_num)
  set h : ℝ := min (h₀ / 2) ((|k| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|k| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  have hh_le1 : h / 8 ≤ 1 := by linarith [hh_lt_h₀, hh₀_le]
  set X : Set R3 := Metric.closedBall (0 : R3) (h / 8)
  set Y : Set R3 := superEwaldMask3D k
  have hX : MeasurableSet X := measurableSet_closedBall
  have hY : MeasurableSet Y := measurableSet_superEwaldMask3D k
  have hXcube : X ⊆ cube (-1) 1 := closedBall_zero_subset_cube hh_le1
  have hXpos : 0 < volume X := by
    rw [volume_closedBall_R3 _ (by positivity)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hXfin : volume X ≠ ⊤ := measure_closedBall_lt_top.ne
  have hXpor : PorousOnBalls (1 / 4) h 1 X :=
    porousOnBalls_closedBall (by norm_num) hh_pos.le le_rfl (0 : R3)
  have hYcube : Y ⊆ cube (-h⁻¹) h⁻¹ := superEwaldMask3D_subset_cube k hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ Y := porousOnLines_superEwaldMask3D k h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X Y hX hY ⟨hh_pos, hh_lt_h₀⟩ hXcube hXpor hYcube hYpor
  refine ⟨X, Y, hX, hY, hXcube, hXpos, volume_superEwaldMask3D_pos k,
    fun ζ hζ => superEwaldMask3D_outside_ewaldBall k hζ, ?_⟩
  exact nonzeroHelmholtz3DClosedFormWitness_of_contraction k θ hX hY hXcube hXpos hXfin hnorm hCh_lt

/-- **Constructive Non-Vacuous Multi-Particle (`N` Spherical Scatterers) 3D Super-Ewald Helmholtz
Recovery Witness:**
For **EVERY** nonempty finite ensemble `s` of `N = s.card` nanoparticle centers `c : ι → ℝ³`
inside `[-1/2, 1/2]³`, **EVERY** wavenumber `k : ℝ`, and **EVERY** illumination direction
`θ : ℝ³`, there exists a positive sphere radius `r > 0` such that the `N`-sphere 3D scatterer
`X = ⋃ i ∈ s, closedBall (c i) r ⊆ [-1, 1]³` (`0 < volume X`) together with the positive-volume
super-Ewald frequency mask `Y = superEwaldMask3D k` (`∀ ζ ∈ Y, |k| / π < ‖ζ‖`) admits a
`NonzeroHelmholtz3DClosedFormWitness`: a **strictly nonzero** multi-particle contrast `η₀`
solving the literal 3D outgoing Helmholtz Lippmann–Schwinger PDE and recovered identically in
closed form by the `O(n²)` FUP-preconditioned Inverse Born Series! -/
theorem exists_nonvacuous_multiParticle_helmholtz3D_recovery {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (c : ι → R3)
    (hc : ∀ i ∈ s, c i ∈ cube (-(1 / 2 : ℝ)) (1 / 2)) (k : ℝ) (θ : R3) :
    ∃ (r : ℝ) (_ : 0 < r)
      (hX : MeasurableSet (⋃ i ∈ s, Metric.closedBall (c i) r))
      (hY : MeasurableSet (superEwaldMask3D k))
      (hXcube : (⋃ i ∈ s, Metric.closedBall (c i) r) ⊆ cube (-1) 1),
      0 < volume (⋃ i ∈ s, Metric.closedBall (c i) r) ∧
      0 < volume (superEwaldMask3D k) ∧
      (∀ ζ ∈ superEwaldMask3D k, |k| / Real.pi < ‖ζ‖) ∧
      NonzeroHelmholtz3DClosedFormWitness k θ hX hY hXcube := by
  set ν : ℝ := 1 / (4 * (s.card + 1 : ℝ))
  have hν_pos : 0 < ν := by positivity
  have hν_le : ν ≤ 1 / 4 := by
    dsimp only [ν]
    have h1 : (1 : ℝ) ≤ (s.card + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
    have h4 : (4 : ℝ) ≤ 4 * (s.card + 1 : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  obtain ⟨β, C, h₀, _, _, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν_pos
  set h : ℝ := min (h₀ / 2) ((|k| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|k| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  set r : ℝ := h / (8 * (s.card + 1 : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ 1 / 2 := by
    have h8 : (8 : ℝ) ≤ 8 * (s.card + 1 : ℝ) := by
      have : (1 : ℝ) ≤ (s.card + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
      linarith
    calc r = h / (8 * (s.card + 1 : ℝ)) := rfl
      _ ≤ h / 8 := div_le_div_of_nonneg_left hh_pos.le (by norm_num) h8
      _ ≤ 1 / 2 := by linarith [hh_lt_h₀, hh₀_le]
  set X : Set R3 := ⋃ i ∈ s, Metric.closedBall (c i) r
  set Y : Set R3 := superEwaldMask3D k
  have hX : MeasurableSet X :=
    MeasurableSet.biUnion s.countable_toSet fun _ _ => measurableSet_closedBall
  have hY : MeasurableSet Y := measurableSet_superEwaldMask3D k
  have hXcube : X ⊆ cube (-1) 1 := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨i, his, hxi⟩ := hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hxi
    intro j _
    have hcj : c i j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := hc i his j (Set.mem_univ j)
    have hdiff : |x j - c i j| ≤ r := by
      have h1 : |(x - c i) j| ≤ ‖x - c i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c i) j
      exact h1.trans hxi
    have hbd := abs_le.mp hdiff
    change x j ∈ Set.Icc (-1) 1
    exact ⟨by linarith [hcj.1, hbd.1, hr_le_half], by linarith [hcj.2, hbd.2, hr_le_half]⟩
  have hXpos : 0 < volume X := by
    obtain ⟨i₀, hi₀⟩ := hs
    have hsub : Metric.closedBall (c i₀) r ⊆ X := fun z hz => Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hz⟩
    have hball_pos : 0 < volume (Metric.closedBall (c i₀) r) := by
      rw [volume_closedBall_R3 _ hr_pos.le]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact lt_of_lt_of_le hball_pos (measure_mono hsub)
  have hXfin : volume X ≠ ⊤ := by
    have hsub : X ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3) := cube_subset_closedBall_sqrt3 hXcube
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hXpor : PorousOnBalls ν h 1 X :=
    porousOnBalls_biUnion_closedBall (by norm_num) s c hh_pos.le le_rfl
  have hYcube : Y ⊆ cube (-h⁻¹) h⁻¹ := superEwaldMask3D_subset_cube k hh_pos hh_lt_k
  have hYpor : PorousOnLines ν 1 h⁻¹ Y := by
    intro R hR y₁ y₂ hdist
    obtain ⟨x, hx_seg, hx_disj⟩ := porousOnLines_superEwaldMask3D k h R hR y₁ y₂ hdist
    refine ⟨x, hx_seg, Set.eq_empty_of_subset_empty ?_⟩
    rw [← hx_disj]
    have hR_pos : 0 < R := lt_trans zero_lt_one hR.1
    exact Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hν_le hR_pos.le))
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X Y hX hY ⟨hh_pos, hh_lt_h₀⟩ hXcube hXpor hYcube hYpor
  refine ⟨r, hr_pos, hX, hY, hXcube, hXpos, volume_superEwaldMask3D_pos k,
    fun ζ hζ => superEwaldMask3D_outside_ewaldBall k hζ, ?_⟩
  exact nonzeroHelmholtz3DClosedFormWitness_of_contraction k θ hX hY hXcube hXpos hXfin hnorm hCh_lt

end NonVacuousSuperEwald3D

end MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
