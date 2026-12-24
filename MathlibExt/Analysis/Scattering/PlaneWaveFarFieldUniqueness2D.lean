/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeDensity2D
public import MathlibExt.Analysis.Scattering.PassiveNonResonance2D
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
public import MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/-!
# Equal 2D plane-wave far fields determine a passive `C¹_c` contrast (DT link 5, T5b)

The 2D far-field theorem of diffraction tomography: for `k > 0` and complex contrasts
`η₁, η₂ ∈ C¹_c(D_ρ)` with `Im ηⱼ ≥ 0`, if the far fields of the plane-wave total fields agree,
`A₁(θ', θ) = A₂(θ', θ)` for all `θ, θ' ∈ S¹` at that single `k`, then `η₁ = η₂`.

## Route

1. Two-contrast identity (`RungeDensity2D.integral_sub_mul_totalField_eq_zero`):
   `∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d) = 0` for all unit `θ, d`.
2. Dual Runge density (`RungeDensity2D.dualRunge2D`) twice, once per contrast, moves this
   orthogonality from plane-wave total fields to **all** `L²` distributional solutions of
   `(Δ + k²(1 + ηⱼ)) v = 0` on the disc `D_{ρ+1}`: the dual potential `w` vanishes off
   `closedBall 0 ρ` and solves `(Δ + k²(1 + η)) w = -g`, and the mollifier pairing
   (`integral_mul_eq_zero_of_veryWeak`, the argument of rung 4 with a general right-hand side)
   gives `∫ v g = 0`.
3. Bukhgeim's theorem (`bukhgeim_uniqueness`, rung 3b) for the cut-off potentials
   `χ k² (1 + ηⱼ) ∈ C¹_c(D_{ρ+3})`.

Forward invertibility `IsUnit (1 - V_k ηⱼ)` is discharged for passive contrasts by
`PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive` (rung R5e-4); the theorem is also stated
with invertibility as a hypothesis (`planeWave_farField_uniqueness2D_of_isUnit`), which covers
non-passive contrasts at non-resonant `k`.

The scattering layer lives on `ℝ² = EuclideanSpace ℝ (Fin 2)` and Bukhgeim's on `ℂ`; they are
joined by the linear isometry `ℂ ≃ ℝ²` of the basis `(1, i)` (`toR2`), which preserves Lebesgue
measure and the Laplacian (`laplacian_comp_linearIsometryEquiv`).

## Main results

* `integral_mul_eq_zero_of_veryWeak` (on `ℂ`): `w ∈ L²` vanishing off a compact `K ⊆ D_ρ` with
  `(Δ + q) w = -g` very weakly is orthogonal-making: `∫_{D_ρ} v g = 0` for every weak solution `v`
  of `(Δ + q) v = 0`.
* `laplacian_comp_linearIsometryEquiv`: `Δ (φ ∘ L) = (Δ φ) ∘ L`.
* `integral_mul_weakSol_eq_zero`: dual Runge on `ℂ`: orthogonality to all plane-wave total fields
  implies orthogonality to all weak solutions on `D_{ρ+1}`.
* **`planeWave_farField_uniqueness2D_of_isUnit`**, **`planeWave_farField_uniqueness2D`**.
* **`planeWave_farField_uniqueness2D_of_isBddc`** (rung R6b): the same for bounded measurable
  passive contrasts vanishing outside `D_ρ` (`IsBddc`), conclusion `η₁ = η₂` a.e., via the
  bounded-potential uniqueness of `BukhgeimBoundedUniqueness2D` in place of Bukhgeim's theorem.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter Topology Set Laplacian
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

namespace MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D

/-! ### The mollifier pairing with a general right-hand side (on `ℂ`) -/

section Pairing

variable {ρ : ℝ} {q u w G : ℂ → ℂ} {K : Set ℂ}

/-- One mollification scale: `∫ u (φ_ε ⋆ G) = -∫ u q (φ_ε ⋆ w)` when `Δ w = G` weakly in `D_ρ`,
`w, G` vanish off `K`, and `(Δ + q) u = 0` weakly. (Rung 4's `integral_mul_mollify_alessG_eq`
with `G` general.) -/
theorem integral_mul_mollify_weak_eq (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hw0 : ∀ z, z ∉ K → w z = 0) (hG0 : ∀ z, z ∉ K → G z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ)
    {ε : ℝ} (hε : 0 < ε) (hεK : Metric.cthickening (2 * ε) K ⊆ disc ρ) :
    ∫ x, u x * (∫ y, moll ε hε (x - y) * G y ∂μD ρ) ∂μD ρ =
      -∫ x, (u x * q x) * (∫ y, moll ε hε (x - y) * w y ∂μD ρ) ∂μD ρ := by
  set L := Δ (moll ε hε) with hLdef
  obtain ⟨CL, hCL⟩ := exists_bound_laplacian_moll hε
  obtain ⟨Cm, hCm⟩ := exists_bound_moll hε
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hwi : Integrable w (μD ρ) := hw.integrable one_le_two
  have hu₂i : Integrable u (μD ρ) := hu.1.integrable one_le_two
  have hεs : ∀ a ∈ Metric.cthickening ε K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    ((Metric.closedBall_subset_cthickening ha ε).trans
      (Metric.cthickening_cthickening_subset hε.le hε.le K)).trans
      ((Metric.cthickening_mono (by linarith) K).trans hεK)
  have hKs : ∀ a ∈ K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    hεs a (Metric.self_subset_cthickening K ha)
  have hF : Integrable (Function.uncurry fun x y => L (x - y) * (u x * w y))
      ((μD ρ).prod (μD ρ)) :=
    (hu₂i.mul_prod hwi).bdd_mul
      ((continuous_laplacian_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCL _)
  have hx : ∀ x, ∫ y, L (x - y) * (u x * w y) ∂μD ρ =
      u x * ∫ y, moll ε hε (x - y) * G y ∂μD ρ := fun x => by
    have e : ∫ y, L (x - y) * (u x * w y) ∂μD ρ = u x * ∫ y, L (x - y) * w y ∂μD ρ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e]
    congr 1
    by_cases hxK : x ∈ Metric.cthickening ε K
    · have hψ := isTest_moll_sub hε x (hεs x hxK)
      have hW' := hW (fun z => moll ε hε (z - x))
        ((contDiff_moll_top hε).comp (contDiff_id.sub contDiff_const))
        hψ.hasCompactSupport hψ.tsupport_subset
      have e1 : ∀ y, Δ (fun z => moll ε hε (z - x)) y = L (x - y) := fun y => by
        rw [laplacian_comp_sub, ← laplacian_moll_neg hε, neg_sub]
      simp_rw [e1] at hW'
      rw [show (∫ y, L (x - y) * w y ∂μD ρ) = ∫ y, w y * L (x - y) ∂μD ρ from
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _), hW']
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [moll_sub_comm hε x y]; ring)
    · have hfar : ∀ y ∈ K, ε < ‖x - y‖ := fun y hy => by
        by_contra h
        exact hxK (Metric.mem_cthickening_of_dist_le x y ε K hy (by rw [dist_eq_norm]; linarith))
      rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae]
      all_goals
        refine Eventually.of_forall fun y => ?_
        by_cases hyK : y ∈ K
        · simp [hLdef, moll_eq_zero hε (hfar y hyK), laplacian_moll_eq_zero hε (hfar y hyK)]
        · simp [hG0 y hyK, hw0 y hyK]
  have hy : ∀ y, ∫ x, L (x - y) * (u x * w y) ∂μD ρ =
      -∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ := by
    intro y
    by_cases hyK : y ∈ K
    · have hψ := isTest_moll_sub hε y (hKs y hyK)
      have h0 := hu.2 _ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset
      simp_rw [laplacian_comp_sub] at h0
      have i1 : Integrable (fun x => u x * L (x - y)) (μD ρ) :=
        integrable_mul_of_bound hu.1
          ((continuous_laplacian_moll hε).comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable
          (fun x => hCL _)
      have i2 : Integrable (fun x => u x * (q x * moll ε hε (x - y))) (μD ρ) :=
        integrable_mul_of_bound hu.1
          (hq.measurable.aestronglyMeasurable.mul
            ((continuous_moll hε).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
          (C := C₂ * Cm) fun x => by
            rw [norm_mul]
            exact mul_le_mul (hC₂ x) (hCm _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ x))
      have hsplit : ∫ x, u x * L (x - y) ∂μD ρ =
          -∫ x, u x * (q x * moll ε hε (x - y)) ∂μD ρ := by
        rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h0]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have ea : ∫ x, L (x - y) * (u x * w y) ∂μD ρ = w y * ∫ x, u x * L (x - y) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have eb : ∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ =
          w y * ∫ x, u x * (q x * moll ε hε (x - y)) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [ea, eb, hsplit, mul_neg]
    · simp [hw0 y hyK]
  have hF2 : Integrable (Function.uncurry fun x y => moll ε hε (x - y) * ((u x * q x) * w y))
      ((μD ρ).prod (μD ρ)) := by
    have hq' : Integrable (fun x => u x * q x) (μD ρ) :=
      integrable_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂
    exact (hq'.mul_prod hwi).bdd_mul
      ((continuous_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCm _)
  have hsw1 := integral_integral_swap hF
  have hsw2 := integral_integral_swap hF2
  calc ∫ x, u x * (∫ y, moll ε hε (x - y) * G y ∂μD ρ) ∂μD ρ
      = ∫ x, ∫ y, L (x - y) * (u x * w y) ∂μD ρ ∂μD ρ :=
        integral_congr_ae (Eventually.of_forall fun x => (hx x).symm)
    _ = ∫ y, ∫ x, L (x - y) * (u x * w y) ∂μD ρ ∂μD ρ := hsw1
    _ = ∫ y, -∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ :=
        integral_congr_ae (Eventually.of_forall hy)
    _ = -∫ y, ∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ := integral_neg _
    _ = -∫ x, ∫ y, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ := by rw [hsw2]
    _ = -∫ x, (u x * q x) * (∫ y, moll ε hε (x - y) * w y ∂μD ρ) ∂μD ρ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Limit `ε → 0`: `∫ u G = -∫ u q w`. -/
theorem integral_mul_weak_eq (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hG : MemLp G 2 (μD ρ)) (hK : IsCompact K) (hKs : K ⊆ disc ρ)
    (hw0 : ∀ z, z ∉ K → w z = 0) (hG0 : ∀ z, z ∉ K → G z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ) :
    ∫ z, u z * G z ∂μD ρ = -∫ z, (u z * q z) * w z ∂μD ρ := by
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKs
  set ε : ℕ → ℝ := fun n => δ / 2 * (1 / ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
    rw [mul_zero] at h
    exact h
  have hεK : ∀ n, Metric.cthickening (2 * ε n) K ⊆ disc ρ := fun n => by
    refine (Metric.cthickening_mono ?_ K).trans hδs
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 2 * ε n = δ * (1 / ((n : ℝ) + 1)) := by rw [hεdef]; ring
    rw [this]
    nlinarith
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hq' : MemLp (fun x => u x * q x) 2 (μD ρ) :=
    memLp_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂
  have hL := tendsto_integral_mul_mollifyD hu.1 hG hε hlim
  have hR := (tendsto_integral_mul_mollifyD hq' hw hε hlim).neg
  have hstep : ∀ n, _ = _ := fun n =>
    integral_mul_mollify_weak_eq hq hu hw hw0 hG0 hW (hε n) (hεK n)
  simp_rw [hstep] at hL
  exact tendsto_nhds_unique hL hR

/-- **Pairing with a very weak solution.** Let `q` be bounded measurable, `K ⊆ D_ρ` compact, and
`w, g ∈ L²(D_ρ)` vanish off `K` with `∫ w (Δψ + qψ) = -∫ g ψ` for every smooth `ψ` compactly
supported in `D_ρ`. Then `∫_{D_ρ} v g = 0` for every `L²` weak solution of `(Δ + q) v = 0`. -/
theorem integral_mul_eq_zero_of_veryWeak {g : ℂ → ℂ} (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hg : MemLp g 2 (μD ρ)) (hK : IsCompact K) (hKs : K ⊆ disc ρ)
    (hw0 : ∀ z, z ∉ K → w z = 0) (hg0 : ∀ z, z ∉ K → g z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * (Δ ψ z + q z * ψ z) ∂μD ρ = -∫ z, g z * ψ z ∂μD ρ) :
    ∫ z, u z * g z ∂μD ρ = 0 := by
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hqw : MemLp (fun z => w z * q z) 2 (μD ρ) :=
    memLp_mul_of_bound hw hq.measurable.aestronglyMeasurable hC₂
  set G : ℂ → ℂ := fun z => -g z - q z * w z with hGdef
  have hG : MemLp G 2 (μD ρ) := by
    have := hg.neg.sub hqw
    refine this.congr_norm ?_ (Eventually.of_forall fun z => ?_)
    · exact hg.aestronglyMeasurable.neg.sub (hq.measurable.aestronglyMeasurable.mul
        hw.aestronglyMeasurable)
    · simp only [hGdef, Pi.sub_apply, Pi.neg_apply, mul_comm (q z)]
  have hG0 : ∀ z, z ∉ K → G z = 0 := fun z hz => by simp [hGdef, hg0 z hz, hw0 z hz]
  have hW' : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ := by
    intro ψ hψ hψc hψs
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hψm : AEStronglyMeasurable ψ (μD ρ) := hψ.continuous.aestronglyMeasurable
    have i1 : Integrable (fun z => w z * (Δ ψ z + q z * ψ z)) (μD ρ) := by
      obtain ⟨CΔ, hCΔ⟩ := (continuous_laplacian_of_contDiff hψ).bounded_above_of_compact_support
        (hψc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset ψ)))
      refine integrable_mul_of_bound hw ((continuous_laplacian_of_contDiff
        hψ).aestronglyMeasurable.add (hq.measurable.aestronglyMeasurable.mul hψm))
        (C := CΔ + C₂ * Cψ) fun z => ?_
      refine (norm_add_le _ _).trans (add_le_add (hCΔ z) ?_)
      rw [norm_mul]
      exact mul_le_mul (hC₂ z) (hCψ z) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ z))
    have i2 : Integrable (fun z => (w z * q z) * ψ z) (μD ρ) :=
      integrable_mul_of_bound hqw hψm hCψ
    have i3 : Integrable (fun z => g z * ψ z) (μD ρ) := integrable_mul_of_bound hg hψm hCψ
    have h := hW ψ hψ hψc hψs
    calc ∫ z, w z * Δ ψ z ∂μD ρ
        = ∫ z, w z * (Δ ψ z + q z * ψ z) - (w z * q z) * ψ z ∂μD ρ :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = -∫ z, g z * ψ z ∂μD ρ - ∫ z, (w z * q z) * ψ z ∂μD ρ := by
          rw [integral_sub i1 i2, h]
      _ = ∫ z, G z * ψ z ∂μD ρ := by
          rw [← integral_neg]
          refine (integral_sub (f := fun z => -(g z * ψ z)) i3.neg i2).symm.trans ?_
          exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hGdef]; ring)
  have h := integral_mul_weak_eq hq hu hw hG hK hKs hw0 hG0 hW'
  have i1 : Integrable (fun z => u z * g z) (μD ρ) := hu.1.integrable_mul hg
  have i2 : Integrable (fun z => (u z * q z) * w z) (μD ρ) :=
    (memLp_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂).integrable_mul hw
  have e : ∫ z, u z * G z ∂μD ρ = -∫ z, u z * g z ∂μD ρ - ∫ z, (u z * q z) * w z ∂μD ρ := by
    rw [← integral_neg]
    refine Eq.trans ?_ (integral_sub (f := fun z => -(u z * g z)) i1.neg i2)
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hGdef]; ring)
  rw [e] at h
  have : -∫ z, u z * g z ∂μD ρ = 0 := by linear_combination h
  exact neg_eq_zero.mp this

end Pairing

/-! ### `ℂ ≃ ℝ²` -/

section Bridge

/-- The linear isometry `ℂ ≃ ℝ²`, `x + iy ↦ (x, y)` (coordinates in the basis `(1, i)`). -/
def toR2 : ℂ ≃ₗᵢ[ℝ] R2 := Complex.orthonormalBasisOneI.repr

theorem measurePreserving_toR2 : MeasurePreserving toR2 := toR2.measurePreserving

theorem integral_comp_toR2 (f : R2 → ℂ) : ∫ z : ℂ, f (toR2 z) = ∫ x, f x :=
  measurePreserving_toR2.integral_comp toR2.toHomeomorph.measurableEmbedding f

theorem norm_toR2 (z : ℂ) : ‖toR2 z‖ = ‖z‖ := toR2.norm_map z

theorem norm_toR2_symm (x : R2) : ‖toR2.symm x‖ = ‖x‖ := toR2.symm.norm_map x

/-- **The Laplacian commutes with linear isometries:** `Δ (φ ∘ L) = (Δ φ) ∘ L`. -/
theorem laplacian_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E ≃ₗᵢ[ℝ] F) (φ : F → ℂ) (x : E) :
    Δ (φ ∘ L) x = Δ φ (L x) := by
  set b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ ∘ L) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (b.map L)]
  simp only [OrthonormalBasis.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right φ uniqueDiffOn_univ
    (mem_univ (L x)) 2
  simp only [iteratedFDerivWithin_univ, preimage_univ] at h
  have e : φ ∘ L = φ ∘ L.toContinuousLinearEquiv := rfl
  rw [e, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

end Bridge

/-! ### Contrasts on `ℂ` as `L²` contrasts on `ℝ²` -/

section Contrast

variable {ρ : ℝ}

/-- The scatterer `closedBall 0 ρ ⊆ ℝ²`. -/
abbrev ballX (ρ : ℝ) : Set R2 := Metric.closedBall (0 : R2) ρ

theorem measurableSet_ballX (ρ : ℝ) : MeasurableSet (ballX ρ) := measurableSet_closedBall

theorem ballX_subset (ρ : ℝ) : ballX ρ ⊆ Metric.closedBall (0 : R2) ρ := subset_rfl

/-- A contrast `η : ℂ → ℂ` as an element of `L²(closedBall 0 ρ)` in `ℝ²` (zero if not square
integrable, which never happens for `C¹_c` contrasts). -/
@[irreducible] def contrastLp (ρ : ℝ) (η : ℂ → ℂ) : Lp ℂ 2 (volX (ballX ρ)) :=
  open Classical in if h : MemLp (η ∘ toR2.symm) 2 (volX (ballX ρ)) then h.toLp _ else 0

theorem isLipc_exists_bound {η : ℂ → ℂ} (h : IsLipc ρ η) : ∃ B, ∀ z, ‖η z‖ ≤ B :=
  h.exists_bound

/-- A **bounded contrast** on `D_ρ`: measurable, bounded, and zero outside the open disc `D_ρ`
(rung R6b; no regularity). Lipschitz and `C¹_c` contrasts are bounded contrasts
(`isBddc_of_isLipc`). -/
structure IsBddc (ρ : ℝ) (η : ℂ → ℂ) : Prop where
  measurable : Measurable η
  bdd : ∃ B, ∀ z, ‖η z‖ ≤ B
  eq_zero : ∀ z ∉ disc ρ, η z = 0

theorem isBddc_memLp {η : ℂ → ℂ} (h : IsBddc ρ η) :
    MemLp (η ∘ toR2.symm) 2 (volX (ballX ρ)) := by
  have := isFiniteMeasure_volX (ballX_subset ρ)
  obtain ⟨B, hB⟩ := h.bdd
  exact MemLp.of_bound (h.measurable.comp toR2.symm.continuous.measurable).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB _)

theorem isBddc_mono {η : ℂ → ℂ} (h : IsBddc ρ η) {ρ' : ℝ} (hρ : ρ ≤ ρ') : IsBddc ρ' η :=
  ⟨h.measurable, h.bdd, fun z hz => h.eq_zero z fun h' => hz (Metric.ball_subset_ball hρ h')⟩

/-- Two bounded contrasts have a common bound in `ℝ≥0`. -/
theorem exists_nnreal_bound_isBddc {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) :
    ∃ M : ℝ≥0, (∀ z, ‖η₁ z‖ ≤ M) ∧ ∀ z, ‖η₂ z‖ ≤ M := by
  obtain ⟨B₁, hB₁⟩ := h₁.bdd
  obtain ⟨B₂, hB₂⟩ := h₂.bdd
  refine ⟨Real.toNNReal (max B₁ B₂), fun z => ?_, fun z => ?_⟩
  · exact (hB₁ z).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  · exact (hB₂ z).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))

theorem contrastLp_ae_eq_of_isBddc {η : ℂ → ℂ} (h : IsBddc ρ η) :
    (contrastLp ρ η : R2 → ℂ) =ᵐ[volX (ballX ρ)] η ∘ toR2.symm := by
  rw [contrastLp]
  split_ifs with h'
  · exact MemLp.coeFn_toLp _
  · exact absurd (isBddc_memLp h) h'

theorem contrastLp_bdd_of_isBddc {η : ℂ → ℂ} (h : IsBddc ρ η) {B : ℝ} (hB : ∀ z, ‖η z‖ ≤ B) :
    ∀ᵐ y ∂volX (ballX ρ), ‖(contrastLp ρ η : R2 → ℂ) y‖ ≤ B := by
  filter_upwards [contrastLp_ae_eq_of_isBddc h] with y hy
  rw [hy]; exact hB _

theorem contrastLp_passive_of_isBddc {η : ℂ → ℂ} (h : IsBddc ρ η) (hp : ∀ z, 0 ≤ (η z).im) :
    ∀ᵐ y ∂volX (ballX ρ), 0 ≤ ((contrastLp ρ η : R2 → ℂ) y).im := by
  filter_upwards [contrastLp_ae_eq_of_isBddc h] with y hy
  rw [hy]; exact hp _

/-- On all of `ℝ²`, `1_X η_{L²} = η ∘ toR2⁻¹` a.e. for a bounded contrast. -/
theorem indicator_contrastLp_ae_eq_of_isBddc {η : ℂ → ℂ} (h : IsBddc ρ η) :
    (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) =ᵐ[volume] η ∘ toR2.symm := by
  filter_upwards [(ae_restrict_iff' (measurableSet_ballX ρ)).1 (contrastLp_ae_eq_of_isBddc h)]
    with x hx
  by_cases hxX : x ∈ ballX ρ
  · rw [Set.indicator_of_mem hxX, hx hxX]
  · rw [Set.indicator_of_notMem hxX, Function.comp_apply, h.eq_zero]
    intro hd
    apply hxX
    have : ‖toR2.symm x‖ < ρ := by simpa using hd
    rw [norm_toR2_symm] at this
    simpa using this.le

theorem isBddPot_helmholtzPot_of_isBddc {k : ℝ} {η : ℂ → ℂ} (h : IsBddc ρ η) :
    IsBddPot (helmholtzPot k η) := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨(measurable_const.mul (measurable_const.add h.measurable)),
    ⟨‖(k : ℂ) ^ 2‖ * (1 + C), fun z => ?_⟩⟩
  simp only [helmholtzPot, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simpa using hC z)) (norm_nonneg _)

theorem isLipc_memLp {η : ℂ → ℂ} (h : IsLipc ρ η) : MemLp (η ∘ toR2.symm) 2 (volX (ballX ρ)) := by
  have := isFiniteMeasure_volX (ballX_subset ρ)
  obtain ⟨B, hB⟩ := isLipc_exists_bound h
  exact MemLp.of_bound (h.continuous.comp toR2.symm.continuous).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB _)

theorem isLipc_eq_zero {η : ℂ → ℂ} (h : IsLipc ρ η) {z : ℂ} (hz : z ∉ disc ρ) : η z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hz (h.tsupport_subset h')

/-- A Lipschitz contrast with compact support in `D_ρ` is a bounded contrast. -/
theorem isBddc_of_isLipc {η : ℂ → ℂ} (h : IsLipc ρ η) : IsBddc ρ η :=
  ⟨h.continuous.measurable, h.exists_bound, fun _ hz => isLipc_eq_zero h hz⟩

theorem contrastLp_ae_eq {η : ℂ → ℂ} (h : IsLipc ρ η) :
    (contrastLp ρ η : R2 → ℂ) =ᵐ[volX (ballX ρ)] η ∘ toR2.symm :=
  contrastLp_ae_eq_of_isBddc (isBddc_of_isLipc h)

theorem isLipc_mono {η : ℂ → ℂ} (h : IsLipc ρ η) {ρ' : ℝ} (hρ : ρ ≤ ρ') : IsLipc ρ' η :=
  h.mono hρ

theorem contrastLp_bdd {η : ℂ → ℂ} (h : IsLipc ρ η) {B : ℝ} (hB : ∀ z, ‖η z‖ ≤ B) :
    ∀ᵐ y ∂volX (ballX ρ), ‖(contrastLp ρ η : R2 → ℂ) y‖ ≤ B :=
  contrastLp_bdd_of_isBddc (isBddc_of_isLipc h) hB

theorem contrastLp_passive {η : ℂ → ℂ} (h : IsLipc ρ η) (hp : ∀ z, 0 ≤ (η z).im) :
    ∀ᵐ y ∂volX (ballX ρ), 0 ≤ ((contrastLp ρ η : R2 → ℂ) y).im :=
  contrastLp_passive_of_isBddc (isBddc_of_isLipc h) hp

/-- On all of `ℝ²`, `1_X η_{L²} = η ∘ toR2⁻¹` a.e. (`η` vanishes off `D_ρ`). -/
theorem indicator_contrastLp_ae_eq {η : ℂ → ℂ} (h : IsLipc ρ η) :
    (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) =ᵐ[volume] η ∘ toR2.symm :=
  indicator_contrastLp_ae_eq_of_isBddc (isBddc_of_isLipc h)

end Contrast

/-! ### Dual Runge on `ℂ`: from plane-wave total fields to all weak solutions -/

section Transfer

variable {k ρ : ℝ} (hk : 0 < k)

/-- Integrals of functions vanishing off `D_ρ` over `ℂ` and over `D_ρ` agree. -/
theorem integral_μD_eq_integral {f : ℂ → ℂ} (hf : ∀ z, z ∉ disc ρ → f z = 0) :
    ∫ z, f z ∂μD ρ = ∫ z, f z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hf

include hk in
/-- **Dual Runge density, `ℂ` form.** Let `η` be a bounded contrast on `D_ρ` with `1 - V_k η`
invertible on
`L²(closedBall 0 ρ)`. If `g ∈ L²(closedBall 0 ρ)` is orthogonal to every plane-wave total field,
then `∫_X g v = 0` for every `L²` distributional solution `v` of `(Δ + k²(1 + η)) v = 0` on the
larger disc `D_{ρ+1}` (read in `ℝ²` through `toR2`). -/
theorem integral_mul_weakSol_eq_zero_of_isBddc (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsBddc ρ η)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    (g : Lp ℂ 2 (volX (ballX ρ)))
    (horth : ∀ d : R2, ‖d‖ = 1 → ∫ x in ballX ρ, g x * totalField2D hk (measurableSet_ballX ρ)
      (ballX_subset ρ) (contrastLp ρ η) (incidentPlaneWave2D (ballX_subset ρ) k d) x = 0)
    {v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) (helmholtzPot k η) v) :
    ∫ x in ballX ρ, g x * v (toR2.symm x) = 0 := by
  obtain ⟨B, hB⟩ := hη.bdd
  obtain ⟨w, hw2, hw0, hweak⟩ := dualRunge2D hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ.le
    (contrastLp_bdd_of_isBddc hη hB)
    hU g horth
  set K : Set ℂ := Metric.closedBall 0 ρ
  have hK : IsCompact K := isCompact_closedBall 0 ρ
  have hKs : K ⊆ disc (ρ + 1) := Metric.closedBall_subset_ball (by linarith)
  set gR : R2 → ℂ := (ballX ρ).indicator (g : R2 → ℂ)
  have hgR : MemLp gR 2 :=
    (memLp_indicator_iff_restrict (measurableSet_ballX ρ).nullMeasurableSet).2 (Lp.memLp g)
  have hnotK : ∀ z, z ∉ K → toR2 z ∉ ballX ρ := fun z hz hzX => hz (by
    rw [ballX, Metric.mem_closedBall, dist_zero_right, norm_toR2] at hzX
    rwa [Metric.mem_closedBall, dist_zero_right])
  have hwC0 : ∀ z, z ∉ K → (w ∘ toR2) z = 0 := fun z hz => by
    refine hw0 _ ?_
    rw [norm_toR2]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hz
  have hgC0 : ∀ z, z ∉ K → (gR ∘ toR2) z = 0 := fun z hz => by
    simp [gR, Set.indicator_of_notMem (hnotK z hz)]
  have hwC : MemLp (w ∘ toR2) 2 (μD (ρ + 1)) :=
    (hw2.comp_measurePreserving measurePreserving_toR2).restrict _
  have hgC : MemLp (gR ∘ toR2) 2 (μD (ρ + 1)) :=
    (hgR.comp_measurePreserving measurePreserving_toR2).restrict _
  have hηae : (fun z => (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) (toR2 z)) =ᵐ[volume] η := by
    have h := measurePreserving_toR2.quasiMeasurePreserving.ae_eq_comp
      (indicator_contrastLp_ae_eq_of_isBddc hη)
    filter_upwards [h] with z hz
    simpa using hz
  have hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ disc (ρ + 1) →
      ∫ z, (w ∘ toR2) z * (Δ ψ z + helmholtzPot k η z * ψ z) ∂μD (ρ + 1) =
        -∫ z, (gR ∘ toR2) z * ψ z ∂μD (ρ + 1) := by
    intro ψ hψ hψc _
    set φ : R2 → ℂ := ψ ∘ toR2.symm
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.comp toR2.symm.contDiff
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph toR2.symm.toHomeomorph
    have h := hweak φ hφ hφc
    have hΔ : ∀ z, Δ φ (toR2 z) = Δ ψ z := fun z => by
      rw [laplacian_comp_linearIsometryEquiv toR2.symm ψ (toR2 z)]
      simp
    have hφz : ∀ z, φ (toR2 z) = ψ z := fun z => by simp [φ]
    rw [← integral_comp_toR2] at h
    rw [integral_μD_eq_integral fun z hz => by
          rw [hwC0 z fun h => hz (hKs h), zero_mul],
      integral_μD_eq_integral fun z hz => by
          rw [hgC0 z fun h => hz (hKs h), zero_mul]]
    have hR : ∫ x in ballX ρ, g x * φ x = ∫ z, (gR ∘ toR2) z * ψ z := by
      rw [← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : toR2 z ∈ ballX ρ
      · simp [gR, Set.indicator_of_mem hz, hφz]
      · simp [gR, Set.indicator_of_notMem hz]
    rw [hR] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hηae] with z hz
    simp only [Function.comp_apply, hΔ, hφz, hz, helmholtzPot]
  have h0 := integral_mul_eq_zero_of_veryWeak (isBddPot_helmholtzPot_of_isBddc hη) hv hwC hgC hK hKs
    hwC0 hgC0 hW
  rw [integral_μD_eq_integral fun z hz => by
      rw [hgC0 z fun h => hz (hKs h), mul_zero]] at h0
  rw [← h0, ← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : toR2 z ∈ ballX ρ
  · simp [gR, Set.indicator_of_mem hz, mul_comm]
  · simp [gR, Set.indicator_of_notMem hz]

include hk in
/-- **Dual Runge density, `ℂ` form.** Let `η ∈ C¹_c(D_ρ)` with `1 - V_k η` invertible on
`L²(closedBall 0 ρ)`. If `g ∈ L²(closedBall 0 ρ)` is orthogonal to every plane-wave total field,
then `∫_X g v = 0` for every `L²` distributional solution `v` of `(Δ + k²(1 + η)) v = 0` on the
larger disc `D_{ρ+1}` (read in `ℝ²` through `toR2`). -/
theorem integral_mul_weakSol_eq_zero (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsLipc ρ η)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    (g : Lp ℂ 2 (volX (ballX ρ)))
    (horth : ∀ d : R2, ‖d‖ = 1 → ∫ x in ballX ρ, g x * totalField2D hk (measurableSet_ballX ρ)
      (ballX_subset ρ) (contrastLp ρ η) (incidentPlaneWave2D (ballX_subset ρ) k d) x = 0)
    {v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) (helmholtzPot k η) v) :
    ∫ x in ballX ρ, g x * v (toR2.symm x) = 0 :=
  integral_mul_weakSol_eq_zero_of_isBddc hk hρ (isBddc_of_isLipc hη) hU g horth hv

end Transfer

/-! ### The 2D far-field uniqueness theorem -/

section Uniqueness

variable {k ρ : ℝ} (hk : 0 < k)

theorem memLp_bdd_mul {μ : Measure R2} {f a : R2 → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (ha : MemLp a 2 μ) : MemLp (fun x => f x * a x) 2 μ := by
  refine ha.of_le_mul (c := C) (hf.mul ha.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- A weak solution on `D_{ρ+1}`, read in `ℝ²`, is square integrable on `closedBall 0 ρ`. -/
theorem memLp_weakSol_comp {V v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) V v) :
    MemLp (v ∘ toR2.symm) 2 (volX (ballX ρ)) := by
  have hmp := (toR2.symm.measurePreserving).restrict_preimage
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ + 1)).measurableSet
  have h := hv.1.comp_measurePreserving hmp
  refine h.mono_measure (Measure.restrict_mono (fun x hx => ?_) le_rfl)
  have hx' : ‖x‖ ≤ ρ := by simpa [ballX] using hx
  change toR2.symm x ∈ Metric.ball (0 : ℂ) (ρ + 1)
  rw [Metric.mem_ball, dist_zero_right, norm_toR2_symm]
  linarith

include hk in
/-- **Orthogonality for all weak solutions.** Under the hypotheses of the far-field theorem,
`∫_{closedBall 0 ρ} (η₁ - η₂) v₁ v₂ = 0` for every pair of `L²` distributional solutions of
`(Δ + k²(1 + ηⱼ)) vⱼ = 0` on `D_{ρ+1}` (read in `ℝ²`). -/
theorem integral_sub_mul_weakSol_eq_zero_of_isBddc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁)
    (h₂ : IsBddc ρ η₂)
    (hU₁ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)))
    (hU₂ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂)))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ')
    {v₁ v₂ : ℂ → ℂ} (hv₁ : IsWeakSol (ρ + 1) (helmholtzPot k η₁) v₁)
    (hv₂ : IsWeakSol (ρ + 1) (helmholtzPot k η₂) v₂) :
    ∫ x in ballX ρ, (η₁ (toR2.symm x) - η₂ (toR2.symm x)) * v₁ (toR2.symm x) *
      v₂ (toR2.symm x) = 0 := by
  have hX := measurableSet_ballX ρ
  have hXsub := ballX_subset ρ
  set T₁ := totalField2D hk hX hXsub (contrastLp ρ η₁)
  set T₂ := totalField2D hk hX hXsub (contrastLp ρ η₂)
  set inc := incidentPlaneWave2D hXsub k
  obtain ⟨B₁, hB₁⟩ := h₁.bdd
  obtain ⟨B₂, hB₂⟩ := h₂.bdd
  set δ : R2 → ℂ := fun x => η₁ (toR2.symm x) - η₂ (toR2.symm x) with hδ_def
  have hδm : ∀ {μ : Measure R2}, AEStronglyMeasurable δ μ := fun {μ} =>
    ((h₁.measurable.comp toR2.symm.continuous.measurable).sub
      (h₂.measurable.comp toR2.symm.continuous.measurable)).aestronglyMeasurable
  have hδC : ∀ x, ‖δ x‖ ≤ B₁ + B₂ := fun x => (norm_sub_le _ _).trans (add_le_add (hB₁ _) (hB₂ _))
  have hδae : ∀ᵐ x ∂volX (ballX ρ),
      (contrastLp ρ η₁ : R2 → ℂ) x - (contrastLp ρ η₂ : R2 → ℂ) x = δ x := by
    filter_upwards [contrastLp_ae_eq_of_isBddc h₁, contrastLp_ae_eq_of_isBddc h₂] with x e1 e2
    rw [e1, e2]; rfl
  have hort := fun {θ d : R2} (hθ : ‖θ‖ = 1) (hd : ‖d‖ = 1) =>
    integral_sub_mul_totalField_eq_zero hk hX hXsub (contrastLp_bdd_of_isBddc h₁ hB₁)
      (contrastLp_bdd_of_isBddc h₂ hB₂) hU₁ hU₂ hff hθ hd
  -- step 1: orthogonality of `δ u₂(·, d)` to all `η₁`-solutions
  have stepA : ∀ d : R2, ‖d‖ = 1 → ∀ {v : ℂ → ℂ}, IsWeakSol (ρ + 1) (helmholtzPot k η₁) v →
      ∫ x in ballX ρ, δ x * T₂ (inc d) x * v (toR2.symm x) = 0 := by
    intro d hd v hv
    have hm := memLp_bdd_mul (μ := volX (ballX ρ)) hδm hδC (Lp.memLp (T₂ (inc d)))
    have horth : ∀ θ : R2, ‖θ‖ = 1 →
        ∫ x in ballX ρ, hm.toLp _ x * T₁ (inc θ) x = 0 := by
      intro θ hθ
      rw [← hort hθ hd]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp, hδae] with x e1 e2
      rw [e1, ← e2]; ring
    have h := integral_mul_weakSol_eq_zero_of_isBddc hk hρ h₁ hU₁ (hm.toLp _) horth hv
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x e1
    rw [e1]
  -- step 2: orthogonality of `δ v₁` to all `η₂`-solutions
  have hm := memLp_bdd_mul (μ := volX (ballX ρ)) hδm hδC (memLp_weakSol_comp hv₁)
  have horth : ∀ d : R2, ‖d‖ = 1 → ∫ x in ballX ρ, hm.toLp _ x * T₂ (inc d) x = 0 := by
    intro d hd
    rw [← stepA d hd hv₁]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x e1
    rw [e1]; simp only [Function.comp_apply]; ring
  have h := integral_mul_weakSol_eq_zero_of_isBddc hk hρ h₂ hU₂ (hm.toLp _) horth hv₂
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x e1
  rw [e1]; simp only [Function.comp_apply, hδ_def]

include hk in
/-- **Orthogonality for all weak solutions.** Under the hypotheses of the far-field theorem,
`∫_{closedBall 0 ρ} (η₁ - η₂) v₁ v₂ = 0` for every pair of `L²` distributional solutions of
`(Δ + k²(1 + ηⱼ)) vⱼ = 0` on `D_{ρ+1}` (read in `ℝ²`). -/
theorem integral_sub_mul_weakSol_eq_zero (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ} (h₁ : IsLipc ρ η₁)
    (h₂ : IsLipc ρ η₂)
    (hU₁ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)))
    (hU₂ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂)))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ')
    {v₁ v₂ : ℂ → ℂ} (hv₁ : IsWeakSol (ρ + 1) (helmholtzPot k η₁) v₁)
    (hv₂ : IsWeakSol (ρ + 1) (helmholtzPot k η₂) v₂) :
    ∫ x in ballX ρ, (η₁ (toR2.symm x) - η₂ (toR2.symm x)) * v₁ (toR2.symm x) *
      v₂ (toR2.symm x) = 0 :=
  integral_sub_mul_weakSol_eq_zero_of_isBddc hk hρ (isBddc_of_isLipc h₁) (isBddc_of_isLipc h₂)
    hU₁ hU₂ hff hv₁ hv₂



include hk in
/-- **2D diffraction-tomography uniqueness from plane-wave far fields (non-resonant form).** Let
`k > 0`, `ρ > 0`, and let `η₁, η₂` be Lipschitz contrasts with compact support in `D_ρ`, with
`1 - V_k ηⱼ` invertible on
`L²(closedBall 0 ρ)`. If the far fields of the plane-wave total fields agree,
`A₁(θ', θ) = A₂(θ', θ)` for all `θ, θ' ∈ S¹`, then `η₁ = η₂`. -/
theorem planeWave_farField_uniqueness2D_of_isUnit_of_isLipc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂)
    (hU₁ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)))
    (hU₂ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂)))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ = η₂ := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have h₁' := isLipc_mono h₁ (le_of_lt (lt_add_one ρ))
  have h₂' := isLipc_mono h₂ (le_of_lt (lt_add_one ρ))
  have hρR : ρ + 1 ≤ ρ + 1 + 2 := by linarith
  have hdiff : ∀ z, cutPot (ρ + 1) hρ1 k η₁ z - cutPot (ρ + 1) hρ1 k η₂ z =
      ((k : ℂ) ^ 2) * (η₁ z - η₂ z) := fun z => by
    by_cases hz : z ∈ disc (ρ + 1)
    · rw [cutPot_eq hρ1 k η₁ hz, cutPot_eq hρ1 k η₂ hz, helmholtzPot, helmholtzPot]; ring
    · have hz' : z ∉ disc ρ := fun h => hz (Metric.ball_subset_ball (by linarith) h)
      simp [cutPot, helmholtzPot, isLipc_eq_zero h₁ hz', isLipc_eq_zero h₂ hz']
  have hV := bukhgeim_uniqueness_of_isLipc (by linarith) (isLipc_cutPot hρ1 k h₁')
    (isLipc_cutPot hρ1 k h₂')
    fun u₁ u₂ hu₁ hu₂ => by
      have hu₁' := isWeakSol_restrict hρR hu₁ fun z hz => cutPot_eq hρ1 k η₁ hz
      have hu₂' := isWeakSol_restrict hρR hu₂ fun z hz => cutPot_eq hρ1 k η₂ hz
      have h0 := integral_sub_mul_weakSol_eq_zero hk hρ h₁ h₂ hU₁ hU₂ hff hu₁' hu₂'
      have hvan : ∀ z, z ∉ disc ρ → (cutPot (ρ + 1) hρ1 k η₁ z - cutPot (ρ + 1) hρ1 k η₂ z) *
          u₁ z * u₂ z = 0 := fun z hz => by
        rw [hdiff, isLipc_eq_zero h₁ hz, isLipc_eq_zero h₂ hz]; ring
      rw [integral_μD_eq_integral fun z hz => hvan z fun h =>
          hz (Metric.ball_subset_ball (by linarith) h)]
      simp_rw [hdiff]
      rw [← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2] at h0
      have e : ∫ z, (k : ℂ) ^ 2 * (η₁ z - η₂ z) * u₁ z * u₂ z =
          (k : ℂ) ^ 2 * ∫ z, (ballX ρ).indicator (fun x => (η₁ (toR2.symm x) - η₂ (toR2.symm x)) *
            u₁ (toR2.symm x) * u₂ (toR2.symm x)) (toR2 z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : toR2 z ∈ ballX ρ
        · simp only [Set.indicator_of_mem hz, LinearIsometryEquiv.symm_apply_apply]; ring
        · have hz' : z ∉ disc ρ := fun h => hz (by
            rw [Metric.mem_ball, dist_zero_right] at h
            rw [ballX, Metric.mem_closedBall, dist_zero_right, norm_toR2]
            exact h.le)
          simp [Set.indicator_of_notMem hz, isLipc_eq_zero h₁ hz', isLipc_eq_zero h₂ hz']
      rw [e, h0, mul_zero]
  funext z
  by_cases hz : z ∈ disc (ρ + 1)
  · have h := congrFun hV z
    rw [cutPot_eq hρ1 k η₁ hz, cutPot_eq hρ1 k η₂ hz, helmholtzPot, helmholtzPot] at h
    have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk.ne')
    exact add_left_cancel (mul_left_cancel₀ hk2 h)
  · rw [isLipc_eq_zero h₁' hz, isLipc_eq_zero h₂' hz]

include hk in
/-- **2D diffraction-tomography uniqueness from plane-wave far fields (DT link 5, T5b).** Let
`k > 0`, `ρ > 0`, and let `η₁, η₂` be passive Lipschitz contrasts with compact support in `D_ρ`
(`Im ηⱼ ≥ 0`). If the far
fields of the plane-wave total fields at the single wavenumber `k` agree,
`A₁(θ', θ) = A₂(θ', θ)` for all incident directions `θ ∈ S¹` and observation directions
`θ' ∈ S¹`, then `η₁ = η₂`. No other hypothesis: forward invertibility at every `k > 0` comes from
the passive energy identity (`isUnit_one_sub_lsOp2D_of_passive`). -/
theorem planeWave_farField_uniqueness2D_of_isLipc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ = η₂ := by
  obtain ⟨B₁, hB₁⟩ := isLipc_exists_bound h₁
  obtain ⟨B₂, hB₂⟩ := isLipc_exists_bound h₂
  exact planeWave_farField_uniqueness2D_of_isUnit_of_isLipc hk hρ h₁ h₂
    (PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk (measurableSet_ballX ρ)
      (ballX_subset ρ) hρ.le _ (contrastLp_bdd h₁ hB₁) (contrastLp_passive h₁ hp₁))
    (PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk (measurableSet_ballX ρ)
      (ballX_subset ρ) hρ.le _ (contrastLp_bdd h₂ hB₂) (contrastLp_passive h₂ hp₂)) hff


include hk in
/-- Non-resonant form for `C¹_c` contrasts (rung R5f); see
`planeWave_farField_uniqueness2D_of_isUnit_of_isLipc` for Lipschitz contrasts. -/
theorem planeWave_farField_uniqueness2D_of_isUnit (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsC1c ρ η₁) (h₂ : IsC1c ρ η₂)
    (hU₁ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)))
    (hU₂ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂)))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ = η₂ :=
  planeWave_farField_uniqueness2D_of_isUnit_of_isLipc hk hρ h₁.isLipc h₂.isLipc hU₁ hU₂ hff

include hk in
/-- **2D diffraction-tomography uniqueness from plane-wave far fields (DT link 5, T5b).** Let
`k > 0`, `ρ > 0`, and let `η₁, η₂ ∈ C¹_c(D_ρ)` be passive contrasts (`Im ηⱼ ≥ 0`). If the far
fields of the plane-wave total fields at the single wavenumber `k` agree,
`A₁(θ', θ) = A₂(θ', θ)` for all incident directions `θ ∈ S¹` and observation directions
`θ' ∈ S¹`, then `η₁ = η₂`. The Lipschitz form is `planeWave_farField_uniqueness2D_of_isLipc`. -/
theorem planeWave_farField_uniqueness2D (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsC1c ρ η₁) (h₂ : IsC1c ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ = η₂ :=
  planeWave_farField_uniqueness2D_of_isLipc hk hρ h₁.isLipc h₂.isLipc hp₁ hp₂ hff

include hk in
/-- **2D diffraction-tomography uniqueness from plane-wave far fields, bounded contrasts
(non-resonant form, rung R6b).** Let `k > 0`, `ρ > 0`, and let `η₁, η₂` be bounded measurable
contrasts vanishing outside `D_ρ`, with `1 - V_k ηⱼ` invertible on `L²(closedBall 0 ρ)`. If the
far fields of the plane-wave total fields agree, `A₁(θ', θ) = A₂(θ', θ)` for all `θ, θ' ∈ S¹`,
then `η₁ = η₂` almost everywhere. -/
theorem planeWave_farField_uniqueness2D_of_isUnit_of_isBddc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂)
    (hU₁ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)))
    (hU₂ : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂)))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ =ᵐ[volume] η₂ := by
  have hρ1 : 0 < ρ + 1 := by linarith
  obtain ⟨M, hM₁, hM₂⟩ := exists_nnreal_bound_isBddc h₁ h₂
  have hbd : ∀ {η : ℂ → ℂ}, (∀ z, ‖η z‖ ≤ M) → ∀ z,
      ‖helmholtzPot k η z‖ ≤ (‖(k : ℂ) ^ 2‖₊ * (1 + M) : ℝ≥0) := by
    intro η hη z
    simp only [helmholtzPot, norm_mul, NNReal.coe_mul, coe_nnNorm, NNReal.coe_add,
      NNReal.coe_one]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simpa using hη z))
      (norm_nonneg _)
  have hdiff : ∀ z, helmholtzPot k η₁ z - helmholtzPot k η₂ z = ((k : ℂ) ^ 2) * (η₁ z - η₂ z) :=
    fun z => by simp only [helmholtzPot]; ring
  have hout : ∀ z, z ∉ disc ρ → η₁ z - η₂ z = 0 := fun z hz => by
    rw [h₁.eq_zero z hz, h₂.eq_zero z hz, sub_zero]
  have hV := BukhgeimBoundedUniqueness2D.ae_eq_of_orthogonal_of_bounded hρ1
    (q₁ := helmholtzPot k η₁) (q₂ := helmholtzPot k η₂)
    (isBddPot_helmholtzPot_of_isBddc h₁).measurable
    (isBddPot_helmholtzPot_of_isBddc h₂).measurable (hbd hM₁) (hbd hM₂)
    (fun z hz => by
      have hz' : z ∉ disc ρ := fun h => hz (Metric.ball_subset_ball (by linarith) h)
      simp [helmholtzPot, h₁.eq_zero z hz', h₂.eq_zero z hz'])
    fun u₁ u₂ hu₁ hu₂ => by
      have h0 := integral_sub_mul_weakSol_eq_zero_of_isBddc hk hρ h₁ h₂ hU₁ hU₂ hff hu₁ hu₂
      have hvan : ∀ z, z ∉ disc (ρ + 1) →
          (helmholtzPot k η₁ z - helmholtzPot k η₂ z) * u₁ z * u₂ z = 0 := fun z hz => by
        rw [hdiff, hout z fun h => hz (Metric.ball_subset_ball (by linarith) h)]; ring
      rw [integral_μD_eq_integral hvan]
      simp_rw [hdiff]
      rw [← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2] at h0
      have e : ∫ z, (k : ℂ) ^ 2 * (η₁ z - η₂ z) * u₁ z * u₂ z =
          (k : ℂ) ^ 2 * ∫ z, (ballX ρ).indicator (fun x => (η₁ (toR2.symm x) - η₂ (toR2.symm x)) *
            u₁ (toR2.symm x) * u₂ (toR2.symm x)) (toR2 z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : toR2 z ∈ ballX ρ
        · simp only [Set.indicator_of_mem hz, LinearIsometryEquiv.symm_apply_apply]; ring
        · have hz' : z ∉ disc ρ := fun h => hz (by
            rw [Metric.mem_ball, dist_zero_right] at h
            rw [ballX, Metric.mem_closedBall, dist_zero_right, norm_toR2]
            exact h.le)
          simp [Set.indicator_of_notMem hz, hout z hz']
      rw [e, h0, mul_zero]
  refine hV.mono fun z hz => ?_
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk.ne')
  exact add_left_cancel (mul_left_cancel₀ hk2 hz)

include hk in
/-- **2D diffraction-tomography uniqueness from plane-wave far fields, bounded passive contrasts
(DT link 5, rung R6b).** Let `k > 0`, `ρ > 0`, and let `η₁, η₂` be bounded measurable contrasts
vanishing outside `D_ρ`, passive (`Im ηⱼ ≥ 0`). If the far fields of the plane-wave total fields
at the single wavenumber `k` agree, `A₁(θ', θ) = A₂(θ', θ)` for all `θ, θ' ∈ S¹`, then
`η₁ = η₂` almost everywhere. No other hypothesis. -/
theorem planeWave_farField_uniqueness2D_of_isBddc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ =ᵐ[volume] η₂ := by
  obtain ⟨B₁, hB₁⟩ := h₁.bdd
  obtain ⟨B₂, hB₂⟩ := h₂.bdd
  exact planeWave_farField_uniqueness2D_of_isUnit_of_isBddc hk hρ h₁ h₂
    (PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk (measurableSet_ballX ρ)
      (ballX_subset ρ) hρ.le _ (contrastLp_bdd_of_isBddc h₁ hB₁)
      (contrastLp_passive_of_isBddc h₁ hp₁))
    (PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk (measurableSet_ballX ρ)
      (ballX_subset ρ) hρ.le _ (contrastLp_bdd_of_isBddc h₂ hB₂)
      (contrastLp_passive_of_isBddc h₂ hp₂)) hff

end Uniqueness

end MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
