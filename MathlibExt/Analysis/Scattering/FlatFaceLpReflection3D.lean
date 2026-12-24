/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D

/-!
# Flat-face reflection for `L^{3/2}` potentials in 3D (AH102b, part 1)

The face is the plane `{x | ⟪x, e₀⟫ = -L/2}`, the accessible side the open half-space
`H L = {x | -L/2 < ⟪x, e₀⟫}`, and `refl L x = x - (2⟪x, e₀⟫ + L) e₀` the reflection in the face.

**Half-space solutions vanishing on the face** (`IsHalfSol L q u`): `u ∈ L⁶` on bounded parts of
`H L` and `∫_{H L} u (-Δφ + q φ) = 0` for every smooth compactly supported `φ` on `ℝ³` that is odd
under `refl L`. For smooth `u` this says `-Δu + qu = 0` in `H L` and `u = 0` on the face: an odd
test vanishes on the face but its normal derivative there is arbitrary, so the boundary term
`∫_face u ∂_ν φ` must vanish.

## Main results

* `isVWSol_oddExt`: the odd extension `oddExt L u` of a half-space solution for `q` (supported in
  `H L`) is a very weak solution on all of `ℝ³` (in the sense of `LpPotentialCalderon3D`) for the
  even extension `evenExt L q = q + q ∘ refl L`, which stays in `L^{3/2}`: no smoothness of `q`.
* `isHalfSol_of_odd`: conversely an odd very weak solution on `ℝ³` for `evenExt L q` restricts to a
  half-space solution for `q`.
* `IsVWSol.comp_refl`, `IsVWSol.sub`: reflected and subtracted solutions, so `c - c ∘ refl L` is an
  odd solution for every very weak solution `c`.
* `oddExt_ae_eq_off_ball`: agreement on `H L \ B_R` transfers to agreement of the odd extension off
  `B_{R+|L|}`.

The reflection lemmas `reflLin*` are adapted from `IsakovFlatFaceReflection3D` (AH102a branch),
which is not on this base; the Laplacian invariance is proved here from `laplacian_comp_isometry`
(AH97a) and translation invariance.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Laplacian InnerProductSpace
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
open MathlibExt.Analysis.Scattering.FaddeevCGOBall3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D

namespace MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D

/-! ### The face reflection -/

section Reflection

/-- The unit normal `e₀` of the face. -/
abbrev e0 : R3 := e3 0

theorem norm_e0 : ‖e0‖ = 1 := e3.orthonormal.1 0

theorem inner_e0_e0 : ⟪e0, e0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0, one_pow]

/-- Linear reflection `x ↦ x - 2⟪x, e₀⟫ e₀`. -/
def reflLinFun (x : R3) : R3 := x - (2 * ⟪x, e0⟫_ℝ) • e0

theorem reflLinFun_add (x y : R3) : reflLinFun (x + y) = reflLinFun x + reflLinFun y := by
  unfold reflLinFun
  rw [inner_add_left, mul_add, add_smul]
  abel

theorem reflLinFun_smul (c : ℝ) (x : R3) : reflLinFun (c • x) = c • reflLinFun x := by
  unfold reflLinFun
  rw [real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

theorem inner_reflLinFun (x : R3) : ⟪reflLinFun x, e0⟫_ℝ = -⟪x, e0⟫_ℝ := by
  unfold reflLinFun
  rw [inner_sub_left, real_inner_smul_left, inner_e0_e0]
  ring

theorem reflLinFun_involutive (x : R3) : reflLinFun (reflLinFun x) = x := by
  have h1 := inner_reflLinFun x
  unfold reflLinFun at h1 ⊢
  rw [h1, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem norm_reflLinFun (x : R3) : ‖reflLinFun x‖ = ‖x‖ := by
  have hsq : ‖reflLinFun x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold reflLinFun
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_e0, mul_one,
      real_inner_smul_right, sq_abs]
    ring
  nlinarith [norm_nonneg (reflLinFun x), norm_nonneg x]

/-- The linear reflection as a linear isometry equivalence. -/
def reflLin : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := reflLinFun
  invFun := reflLinFun
  map_add' := reflLinFun_add
  map_smul' := reflLinFun_smul
  left_inv := reflLinFun_involutive
  right_inv := reflLinFun_involutive
  norm_map' := norm_reflLinFun

theorem reflLin_apply (x : R3) : reflLin x = reflLinFun x := rfl

theorem reflLin_e0 : reflLin e0 = -e0 := by
  rw [reflLin_apply]; unfold reflLinFun
  rw [inner_e0_e0, mul_one, two_smul]; abel

/-- **The reflection in the face** `{⟪x, e₀⟫ = -L/2}`. -/
def refl (L : ℝ) (x : R3) : R3 := reflLin x + (-L) • e0

theorem refl_apply (L : ℝ) (x : R3) : refl L x = x - (2 * ⟪x, e0⟫_ℝ + L) • e0 := by
  rw [refl, reflLin_apply]; unfold reflLinFun
  rw [add_smul, neg_smul]; abel

theorem inner_refl_left (L : ℝ) (v x : R3) :
    ⟪v, refl L x⟫_ℝ = ⟪v, x⟫_ℝ - (2 * ⟪x, e0⟫_ℝ + L) * ⟪v, e0⟫_ℝ := by
  rw [refl_apply, inner_sub_right, real_inner_smul_right]

theorem inner_refl (L : ℝ) (x : R3) : ⟪refl L x, e0⟫_ℝ = -⟪x, e0⟫_ℝ - L := by
  rw [real_inner_comm, inner_refl_left, inner_e0_e0, real_inner_comm]; ring

theorem refl_refl (L : ℝ) (x : R3) : refl L (refl L x) = x := by
  have h : reflLin (reflLin x) = x := reflLinFun_involutive x
  rw [refl, refl, map_add, map_smul, h, reflLin_e0, smul_neg]
  exact neg_add_cancel_right x _

theorem continuous_refl (L : ℝ) : Continuous (refl L) :=
  reflLin.continuous.add continuous_const

theorem contDiff_refl (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (refl L) :=
  reflLin.contDiff.add contDiff_const

/-- The reflection as a homeomorphism (an involution). -/
def reflHomeo (L : ℝ) : R3 ≃ₜ R3 where
  toFun := refl L
  invFun := refl L
  left_inv := refl_refl L
  right_inv := refl_refl L
  continuous_toFun := continuous_refl L
  continuous_invFun := continuous_refl L

theorem measurePreserving_refl (L : ℝ) : MeasurePreserving (refl L) volume volume :=
  (measurePreserving_add_right volume ((-L) • e0)).comp reflLin.measurePreserving

theorem integral_comp_refl (L : ℝ) (G : R3 → ℂ) : ∫ x, G (refl L x) = ∫ x, G x :=
  (measurePreserving_refl L).integral_comp (reflHomeo L).measurableEmbedding G

theorem norm_refl_le (L : ℝ) (x : R3) : ‖refl L x‖ ≤ ‖x‖ + |L| := by
  rw [refl]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_neg]

theorem norm_le_norm_refl (L : ℝ) (x : R3) : ‖x‖ ≤ ‖refl L x‖ + |L| := by
  have h := norm_refl_le L (refl L x)
  rwa [refl_refl] at h

theorem laplacian_comp_add_right (f : R3 → ℂ) (c x : R3) :
    Δ (fun y => f (y + c)) x = Δ f (x + c) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  simp only [iteratedFDeriv_comp_add_right]

/-- `Δ` commutes with the face reflection. -/
theorem laplacian_comp_refl (L : ℝ) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Δ (fun y => φ (refl L y)) x = Δ φ (refl L x) := by
  have h1 : (fun y => φ (refl L y)) = (fun y => φ (y + (-L) • e0)) ∘ reflLin := rfl
  have h2 : ContDiff ℝ 2 (fun y => φ (y + (-L) • e0)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  rw [h1, laplacian_comp_isometry reflLin h2 x, laplacian_comp_add_right]
  rfl

theorem IsTest.comp_refl (L : ℝ) {φ : R3 → ℂ} (hφ : IsTest φ) :
    IsTest (fun y => φ (refl L y)) :=
  ⟨hφ.1.comp (contDiff_refl L), hφ.2.comp_homeomorph (reflHomeo L)⟩

theorem LocL6.comp_refl (L : ℝ) {u : R3 → ℂ} (hu : LocL6 u) : LocL6 (fun x => u (refl L x)) := by
  intro r
  have h := (measurePreserving_refl L).restrict_preimage
    (measurableSet_closedBall (x := (0 : R3)) (ε := r + |L|))
  have h2 := (hu (r + |L|)).comp_measurePreserving h
  refine h2.mono_measure (Measure.restrict_mono (fun x hx => ?_) le_rfl)
  simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage] at hx ⊢
  linarith [norm_refl_le L x]

theorem LocL6.sub {u v : R3 → ℂ} (hu : LocL6 u) (hv : LocL6 v) :
    LocL6 (fun x => u x - v x) := fun r => (hu r).sub (hv r)

/-- Very weak solutions for an even potential reflect to very weak solutions. -/
theorem IsVWSol.comp_refl (L : ℝ) {q u : R3 → ℂ} (h : IsVWSol q u)
    (hq : ∀ x, q (refl L x) = q x) : IsVWSol q (fun x => u (refl L x)) := by
  refine ⟨LocL6.comp_refl L h.1, fun φ hφ => ?_⟩
  have h2 := h.2 _ (IsTest.comp_refl L hφ)
  rw [← integral_comp_refl L]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h2
  simp only [refl_refl]
  rw [hq y, laplacian_comp_refl L (hφ.1.of_le (WithTop.coe_le_coe.2 le_top)) y]

theorem IsVWSol.sub {q a b : R3 → ℂ} (hq : MemLp q (3 / 2) volume) (ha : IsVWSol q a)
    (hb : IsVWSol q b) : IsVWSol q (fun x => a x - b x) := by
  refine ⟨LocL6.sub ha.1 hb.1, fun φ hφ => ?_⟩
  have h := integral_sub (IsTest.integrable_sol hq ha.1 hφ) (IsTest.integrable_sol hq hb.1 hφ)
  rw [ha.2 φ hφ, hb.2 φ hφ, sub_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

end Reflection

/-! ### Half-space solutions and the odd extension -/

section HalfSpace

variable (L : ℝ)

/-- The accessible open half-space `{x | -L/2 < ⟪x, e₀⟫}`. -/
def H : Set R3 := {x | -L / 2 < ⟪x, e0⟫_ℝ}

/-- The open half-space behind the face. -/
def Hneg : Set R3 := {x | ⟪x, e0⟫_ℝ < -L / 2}

theorem measurableSet_H : MeasurableSet (H L) :=
  measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable

theorem measurableSet_Hneg : MeasurableSet (Hneg L) :=
  measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const

theorem refl_mem_H_iff {x : R3} : refl L x ∈ H L ↔ x ∈ Hneg L := by
  simp only [H, Hneg, mem_ofPred_eq, inner_refl]
  constructor <;> intro h <;> linarith

theorem refl_mem_Hneg_iff {x : R3} : refl L x ∈ Hneg L ↔ x ∈ H L := by
  simp only [H, Hneg, mem_ofPred_eq, inner_refl]
  constructor <;> intro h <;> linarith

theorem refl_eq_self_of_notMem {x : R3} (h1 : x ∉ H L) (h2 : x ∉ Hneg L) : refl L x = x := by
  simp only [H, Hneg, mem_ofPred_eq, not_lt] at h1 h2
  have : 2 * ⟪x, e0⟫_ℝ + L = 0 := by linarith
  rw [refl_apply, this, zero_smul, sub_zero]

/-- Test functions odd under the face reflection (they vanish on the face). -/
def IsOddTest (φ : R3 → ℂ) : Prop := IsTest φ ∧ ∀ x, φ (refl L x) = -φ x

/-- **Very weak solutions in the half-space `H L`, vanishing on the face.** `u ∈ L⁶` on bounded
parts of `H L` and `∫_{H L} u (-Δφ + q φ) = 0` for every odd test `φ`. -/
def IsHalfSol (q u : R3 → ℂ) : Prop :=
  (∀ r : ℝ, MemLp u 6 (volume.restrict (H L ∩ Metric.closedBall (0 : R3) r))) ∧
    ∀ φ, IsOddTest L φ → ∫ x in H L, u x * (-Δ φ x + q x * φ x) = 0

/-- **Half-space data inclusion, face hidden.** Every half-space solution for `q₁` vanishing on the
face agrees a.e. on `H L \ closedBall 0 R` with a half-space solution for `q₂` vanishing on the
face. For potentials supported in `closedBall 0 R ∩ H L` this is the exterior form of the
inclusion of the Cauchy data of `q₁` in those of `q₂` on the accessible boundary (the spherical
part of `∂(B_R ∩ H L)`); nothing is measured on the face. -/
def HalfDataSubset (R : ℝ) (q₁ q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsHalfSol L q₁ u₁ → ∃ u₂, IsHalfSol L q₂ u₂ ∧
    ∀ᵐ x ∂volume, x ∈ H L → x ∉ Metric.closedBall (0 : R3) R → u₂ x = u₁ x

theorem halfDataSubset_self (R : ℝ) (q : R3 → ℂ) : HalfDataSubset L R q q :=
  fun u hu => ⟨u, hu, Eventually.of_forall fun _ _ _ => rfl⟩

/-- The even extension of a potential across the face. -/
def evenExt (q : R3 → ℂ) (x : R3) : ℂ := q x + q (refl L x)

theorem evenExt_refl (q : R3 → ℂ) (x : R3) : evenExt L q (refl L x) = evenExt L q x := by
  simp only [evenExt, refl_refl]; ring

theorem memLp_evenExt {q : R3 → ℂ} (hq : MemLp q (3 / 2) volume) :
    MemLp (evenExt L q) (3 / 2) volume :=
  hq.add (hq.comp_measurePreserving (measurePreserving_refl L))

/-- On the accessible side the even extension is the potential itself. -/
theorem evenExt_ae_eq_on_H {q : R3 → ℂ} (hqH : ∀ᵐ x ∂volume, x ∉ H L → q x = 0) :
    ∀ᵐ x ∂volume, x ∈ H L → evenExt L q x = q x := by
  have h := (measurePreserving_refl L).quasiMeasurePreserving.ae hqH
  filter_upwards [h] with x hx hxH
  have : refl L x ∉ H L := by
    rw [refl_mem_H_iff]; intro hn
    simp only [H, Hneg, mem_ofPred_eq] at hxH hn; linarith
  rw [evenExt, hx this, add_zero]

theorem evenExt_ae_vanish {q : R3 → ℂ} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (R + |L|) → evenExt L q x = 0 := by
  have h := (measurePreserving_refl L).quasiMeasurePreserving.ae hqB
  filter_upwards [hqB, h] with x h1 h2 hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx1 : x ∉ Metric.closedBall (0 : R3) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [abs_nonneg L]
  have hx2 : refl L x ∉ Metric.closedBall (0 : R3) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [norm_le_norm_refl L x]
  rw [evenExt, h1 hx1, h2 hx2, add_zero]

/-- The odd extension across the face of a function on `H L`. -/
def oddExt (u : R3 → ℂ) (x : R3) : ℂ := (H L).indicator u x - (H L).indicator u (refl L x)

theorem oddExt_refl (u : R3 → ℂ) (x : R3) : oddExt L u (refl L x) = -oddExt L u x := by
  simp only [oddExt, refl_refl]; ring

theorem oddExt_eq_of_mem_H {u : R3 → ℂ} {x : R3} (hx : x ∈ H L) : oddExt L u x = u x := by
  have : refl L x ∉ H L := by
    rw [refl_mem_H_iff]; intro hn
    simp only [H, Hneg, mem_ofPred_eq] at hx hn; linarith
  rw [oddExt, indicator_of_mem hx, indicator_of_notMem this, sub_zero]

theorem locL6_indicator_H {u : R3 → ℂ}
    (hu : ∀ r : ℝ, MemLp u 6 (volume.restrict (H L ∩ Metric.closedBall (0 : R3) r))) :
    LocL6 ((H L).indicator u) := by
  intro r
  rw [memLp_indicator_iff_restrict (measurableSet_H L).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_H L)]
  exact hu r

/-- **The odd extension of a half-space solution is a very weak solution on `ℝ³`** for the even
extension of the potential. -/
theorem isVWSol_oddExt {q u : R3 → ℂ} (hq : MemLp q (3 / 2) volume)
    (hqH : ∀ᵐ x ∂volume, x ∉ H L → q x = 0) (hu : IsHalfSol L q u) :
    IsVWSol (evenExt L q) (oddExt L u) := by
  have hI : LocL6 ((H L).indicator u) := locL6_indicator_H L hu.1
  have hIr : LocL6 (fun x => (H L).indicator u (refl L x)) := LocL6.comp_refl L hI
  have hqe : MemLp (evenExt L q) (3 / 2) volume := memLp_evenExt L hq
  refine ⟨LocL6.sub hI hIr, fun φ hφ => ?_⟩
  set ψ : R3 → ℂ := fun x => φ x - φ (refl L x) with hψdef
  have hφr : IsTest (fun y => φ (refl L y)) := IsTest.comp_refl L hφ
  have hψT : IsTest ψ := ⟨hφ.1.sub hφr.1, hφ.2.sub hφr.2⟩
  have hψodd : IsOddTest L ψ := ⟨hψT, fun x => by simp only [ψ, refl_refl]; ring⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hφr2 : ContDiff ℝ 2 (fun y => φ (refl L y)) := hφr.1.of_le (WithTop.coe_le_coe.2 le_top)
  -- the second half, after the change of variables `x = refl L y`
  have hchange : ∫ x, (H L).indicator u (refl L x) * (-Δ φ x + evenExt L q x * φ x) =
      ∫ x, (H L).indicator u x *
        (-Δ (fun y => φ (refl L y)) x + evenExt L q x * φ (refl L x)) := by
    rw [← integral_comp_refl L (fun x => (H L).indicator u x *
      (-Δ (fun y => φ (refl L y)) x + evenExt L q x * φ (refl L x)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [refl_refl]
    rw [laplacian_comp_refl L hφ2, refl_refl, evenExt_refl]
  have i1 := IsTest.integrable_sol hqe hI hφ
  have i2 := IsTest.integrable_sol hqe hIr hφ
  have i3 := IsTest.integrable_sol hqe hI hφr
  calc ∫ x, oddExt L u x * (-Δ φ x + evenExt L q x * φ x)
      = (∫ x, (H L).indicator u x * (-Δ φ x + evenExt L q x * φ x)) -
          ∫ x, (H L).indicator u (refl L x) * (-Δ φ x + evenExt L q x * φ x) := by
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [oddExt]; ring
    _ = ∫ x, (H L).indicator u x * (-Δ ψ x + evenExt L q x * ψ x) := by
        rw [hchange, ← integral_sub i1 i3]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hΔ : Δ ψ x = Δ φ x - Δ (fun y => φ (refl L y)) x :=
          ContDiffAt.laplacian_sub hφ2.contDiffAt hφr2.contDiffAt
        simp only [ψ] at hΔ ⊢
        rw [hΔ]; ring
    _ = ∫ x in H L, u x * (-Δ ψ x + q x * ψ x) := by
        rw [← integral_indicator (measurableSet_H L)]
        refine integral_congr_ae ?_
        filter_upwards [evenExt_ae_eq_on_H L hqH] with x hx
        by_cases hxH : x ∈ H L
        · rw [indicator_of_mem hxH, indicator_of_mem hxH, hx hxH]
        · rw [indicator_of_notMem hxH, indicator_of_notMem hxH, zero_mul]
    _ = 0 := hu.2 ψ hψodd

/-- **An odd very weak solution on `ℝ³` for the even extension restricts to a half-space
solution.** -/
theorem isHalfSol_of_odd {q w : R3 → ℂ} (hqH : ∀ᵐ x ∂volume, x ∉ H L → q x = 0)
    (hq : MemLp q (3 / 2) volume) (hw : IsVWSol (evenExt L q) w)
    (hodd : ∀ x, w (refl L x) = -w x) : IsHalfSol L q w := by
  refine ⟨fun r => (hw.1 r).mono_measure (Measure.restrict_mono inter_subset_right le_rfl),
    fun φ hφ => ?_⟩
  set g : R3 → ℂ := fun x => w x * (-Δ φ x + evenExt L q x * φ x) with hgdef
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hcomp : (fun y => φ (refl L y)) = -φ := funext fun y => by rw [hφ.2 y]; rfl
  have hT : ∀ x, -Δ φ (refl L x) + evenExt L q (refl L x) * φ (refl L x) =
      -(-Δ φ x + evenExt L q x * φ x) :=
    fun x => by
      rw [← laplacian_comp_refl L hφ2 x, hcomp, InnerProductSpace.laplacian_neg, evenExt_refl,
        hφ.2 x]
      simp only [Pi.neg_apply]; ring
  have hgr : ∀ x, g (refl L x) = g x := fun x => by
    simp only [g]; rw [hT x, hodd x]; ring
  have hg0 : ∀ x, x ∉ H L → x ∉ Hneg L → g x = 0 := fun x h1 h2 => by
    have h := hgr x
    rw [refl_eq_self_of_notMem L h1 h2] at h
    have h3 := hT x
    rw [refl_eq_self_of_notMem L h1 h2] at h3
    have h4 : -Δ φ x + evenExt L q x * φ x = 0 := by linear_combination h3 / 2
    simp only [g, h4, mul_zero]
  have hgi : Integrable g volume := IsTest.integrable_sol (memLp_evenExt L hq) hw.1 hφ.1
  have h0 : ∫ x, g x = 0 := hw.2 φ hφ.1
  -- the half behind the face equals the accessible half
  have hneg : ∫ x in (H L)ᶜ, g x = ∫ x in H L, g x := by
    rw [← integral_indicator (measurableSet_H L).compl, ← integral_indicator (measurableSet_H L)]
    have e1 : (H L)ᶜ.indicator g = (Hneg L).indicator g := funext fun x => by
      by_cases h1 : x ∈ H L
      · have h2 : x ∉ Hneg L := by
          simp only [H, Hneg, mem_ofPred_eq] at h1 ⊢; linarith
        rw [indicator_of_notMem (notMem_compl_iff.2 h1), indicator_of_notMem h2]
      · rw [indicator_of_mem (mem_compl h1)]
        by_cases h2 : x ∈ Hneg L
        · rw [indicator_of_mem h2]
        · rw [indicator_of_notMem h2, hg0 x h1 h2]
    rw [e1, ← integral_comp_refl L ((Hneg L).indicator g)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Hneg L).indicator g (refl L x) = (H L).indicator g x
    by_cases h1 : x ∈ H L
    · rw [indicator_of_mem ((refl_mem_Hneg_iff L).2 h1), indicator_of_mem h1, hgr]
    · rw [indicator_of_notMem (fun h => h1 ((refl_mem_Hneg_iff L).1 h)),
        indicator_of_notMem h1]
  have h2 : ∫ x in H L, g x = 0 := by
    have := integral_add_compl (measurableSet_H L) hgi
    rw [hneg, h0] at this
    linear_combination this / 2
  rw [← h2]
  refine setIntegral_congr_ae (measurableSet_H L) ?_
  filter_upwards [evenExt_ae_eq_on_H L hqH] with x hx hxH
  simp only [g]; rw [hx hxH]

/-- Agreement on `H L \ B_R` with an odd function transfers to the odd extension off
`B_{R + |L|}`. -/
theorem oddExt_ae_eq_off_ball {u w : R3 → ℂ} {R : ℝ} (hodd : ∀ x, w (refl L x) = -w x)
    (hag : ∀ᵐ x ∂volume, x ∈ H L → x ∉ Metric.closedBall (0 : R3) R → u x = w x) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (R + |L|) → oddExt L u x = w x := by
  have h := (measurePreserving_refl L).quasiMeasurePreserving.ae hag
  filter_upwards [hag, h] with x h1 h2 hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx1 : x ∉ Metric.closedBall (0 : R3) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [abs_nonneg L]
  have hx2 : refl L x ∉ Metric.closedBall (0 : R3) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [norm_le_norm_refl L x]
  by_cases hH : x ∈ H L
  · rw [oddExt_eq_of_mem_H L hH, h1 hH hx1]
  · by_cases hN : x ∈ Hneg L
    · have hr : refl L x ∈ H L := (refl_mem_H_iff L).2 hN
      rw [oddExt, indicator_of_notMem hH, indicator_of_mem hr, h2 hr hx2, hodd, zero_sub, neg_neg]
    · have hfix := refl_eq_self_of_notMem L hH hN
      have hw0 : w x = 0 := by
        have := hodd x
        rw [hfix] at this
        linear_combination this / 2
      rw [oddExt, hfix, sub_self, hw0]

end HalfSpace

end MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D

end
