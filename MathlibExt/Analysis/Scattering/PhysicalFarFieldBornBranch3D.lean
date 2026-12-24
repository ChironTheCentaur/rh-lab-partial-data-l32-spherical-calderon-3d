/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
public import MathlibExt.Analysis.Scattering.EwaldFarFieldStability

/-!
# Physical Born branch from the far fields on `S² × S²`

Clause 5 of `physical_diffraction_tomography_3D` (the stable Born branch) takes as data the
Ewald-masked spectra of the physical induced sources `η u^{θ_j}`. One plane wave only gives the
Fourier transform of the source on its Ewald sphere, a null set, so that data model is not what an
experiment records. `EwaldFarFieldStability` proves stability from the exact far fields
`A_η(ω; θ)` for all unit `ω, θ`, written through its own Lippmann–Schwinger system `farFieldSystem`.
This file glues that system to the physical total field of `PhysicalDiffractionTomography3D` and
restates clause 5 with the physical far fields.

## Main results

* `isUnit_one_sub_of_greenBound`: below the Born threshold `k² √(R/2π) ‖η‖ < 1`, `1 - V_k(η)` is
  a unit (Neumann series), with no passivity.
* `farField_eq_physical`: there, `farField` is the far-field pattern of the physical total field
  `totalField k hX hR hXsub η θ`.
* `norm_sub_le_of_physicalFarField`, `eq_of_physicalFarField_eq`: Lipschitz stability and
  uniqueness on the small ball of a class visible through the Ewald ball, from physical far fields.
* `voxel_norm_sub_le_of_physicalFarField`, `voxel_exists_physical_stability_radius`,
  `hat_exists_physical_stability_radius`: the voxel (margin `(2/π)³`) and hat (margin `(2/π)⁶`)
  forms.
* **`physical_diffraction_tomography_3D_farField`**: the statement of
  `physical_diffraction_tomography_3D` (clauses 1-5), together with clause 5′ (the Born branch with
  data the physical far fields on `S² × S²`, for every visible class, any `L²` contrast, passive
  or not) and clause 5″ (its voxel form with the explicit constant `2 (π/2)³ ewaldConst k`).

## Scope

Clause 5′ is a stability statement (Lipschitz from data to contrast on a small ball) and a
uniqueness statement; it gives no reconstruction algorithm from far fields. The radius is
existential in clause 5′ and explicit through `greenBound`, `measBound`, `ewaldConst` in
`norm_sub_le_of_physicalFarField`. Noise is measured in the sup norm on `S² × S²`. Standard facts;
no novelty claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D

open MeasureTheory Metric Set Real

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.HatVisibilityMargin
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability

variable {X : Set R3} {hX : MeasurableSet X}

/-! ### Section 1: The far-field system's total field is the physical one -/

section Glue

/-- The Green coupling of `η` is bounded by `greenBound k R · ‖η‖`. -/
theorem norm_helmholtzVolumeBilin_apply_le (k : ℝ) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    ‖helmholtzVolumeBilin k hX hR hXsub η‖ ≤ greenBound k R * ‖η‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_helmholtzVolumeBilin_le k hX hR hXsub) (norm_nonneg _))

/-- **Below the Born threshold the forward problem is uniquely solvable** for every `L²`
contrast, passive or not: `1 - V_k(η)` is a unit (Neumann series). -/
theorem isUnit_one_sub_of_greenBound (k : ℝ) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hη : greenBound k R * ‖η‖ < 1) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
  have h : ‖helmholtzVolumeBilin k hX hR hXsub η‖ < 1 :=
    (norm_helmholtzVolumeBilin_apply_le k hR hXsub η).trans_lt hη
  have hu := (Units.oneSub _ h).isUnit
  rwa [Units.val_oneSub] at hu

/-- **Glue:** below the Born threshold the total field of the far-field system for incidence `θ`
is the physical total field `u^θ`, for any measurement direction `ω`. -/
theorem farFieldSystem_totalField_eq_physical (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) (η : SupportedL2 X hX)
    (hη : greenBound k R * ‖η‖ < 1) :
    (farFieldSystem k hX hXfin hR hXsub ω θ).totalField η = totalField k hX hR hXsub η θ := by
  have hG : ‖(farFieldSystem k hX hXfin hR hXsub ω θ).G‖ * ‖η‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_helmholtzVolumeBilin_le k hX hR hXsub)
      (norm_nonneg _)) hη
  exact eq_totalField_of_isUnit k hX hR hXsub η (isUnit_one_sub_of_greenBound k hR hXsub η hη) θ
    ((farFieldSystem k hX hXfin hR hXsub ω θ).lippmannSchwinger_eq hG)

/-- **The far fields of `EwaldFarFieldStability` are the physical far fields:** below the Born
threshold, `farField k η ω θ = A_η(ω; θ)` computed from the physical total field `u^θ`. -/
theorem farField_eq_physical (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (ω θ : R3)
    (hη : greenBound k R * ‖η‖ < 1) :
    farField k hX hXfin hR hXsub η ω θ =
      farFieldAmplitude3D k η (totalField k hX hR hXsub η θ) ω := by
  rw [farField_eq, farFieldSystem_totalField_eq_physical k hXfin hR hXsub ω θ η hη]

/-- On the ball `‖η‖ ≤ r` with `2 g r ≤ 1` the Born threshold holds. -/
theorem greenBound_mul_lt_one {k R r : ℝ} (hgr : 2 * (greenBound k R * r) ≤ 1)
    {η : SupportedL2 X hX} (hη : ‖η‖ ≤ r) : greenBound k R * ‖η‖ < 1 := by
  have h := mul_le_mul_of_nonneg_left hη (greenBound_nonneg k R)
  linarith

end Glue

/-! ### Section 2: Stability and uniqueness from physical far fields -/

section Stability

/-- **STABILITY FROM PHYSICAL FAR FIELDS.** In the ball `‖η‖ ≤ r` with `2 g r ≤ 1` and
`16 · ewaldConst k · m · g · r ≤ c`, if `η₁ - η₂` is visible through the Ewald ball with margin
`c` and the physical far fields differ by at most `M` on `S² × S²`, then
`‖η₁ - η₂‖ ≤ (2 ewaldConst k / c) M`. No passivity. -/
theorem norm_sub_le_of_physicalFarField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r)
    (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {η₁ η₂ : SupportedL2 X hX} (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 2 * ewaldConst k / c * M := by
  refine norm_sub_le_of_farField hk hXfin hR hXsub hc hr hgr hsmall h₁ h₂ hvis hM0 ?_
  intro ω θ hω hθ
  rw [farField_eq_physical k hXfin hR hXsub η₁ ω θ (greenBound_mul_lt_one hgr h₁),
    farField_eq_physical k hXfin hR hXsub η₂ ω θ (greenBound_mul_lt_one hgr h₂)]
  exact hM ω θ hω hθ

/-- **UNIQUENESS FROM PHYSICAL FAR FIELDS** on the small ball of a class visible through the
Ewald ball. No passivity. -/
theorem eq_of_physicalFarField_eq {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r)
    (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {η₁ η₂ : SupportedL2 X hX} (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    (heq : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω =
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω) :
    η₁ = η₂ := by
  have h := norm_sub_le_of_physicalFarField hk hXfin hR hXsub hc hr hgr hsmall h₁ h₂ hvis le_rfl
    fun ω θ hω hθ => by rw [heq ω θ hω hθ, sub_self, norm_zero]
  rw [mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- **Non-vacuous form for a visible class:** for every class `V` visible through the Ewald ball
with margin `c > 0` there is `r > 0` such that on `‖η‖ ≤ r` the physical far fields on `S² × S²`
determine the contrast with Lipschitz constant `2 ewaldConst k / c`. -/
theorem exists_physical_stability_radius {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)} {c : ℝ}
    (hc : 0 < c)
    (hvis : ∀ g ∈ V, c * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ V → (η₂ : L2R 3) ∈ V →
      ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
          farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) →
      ‖η₁ - η₂‖ ≤ 2 * ewaldConst k / c * M := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ := exists_small_radius (greenBound_nonneg k R) hA hc
  exact ⟨r, hr0, fun η₁ η₂ hv₁ hv₂ h₁ h₂ M hM0 hM =>
    norm_sub_le_of_physicalFarField hk hXfin hR hXsub hc hr0.le hgr hsmall h₁ h₂
      (hvis _ (coe_sub_mem hv₁ hv₂)) hM0 hM⟩

end Stability

/-! ### Section 3: Voxel and hat classes -/

section Classes

variable {κ : Type*} [Fintype κ]

/-- **VOXEL CONTRASTS FROM PHYSICAL FAR FIELDS.** Mesh of at least `√3/4` wavelengths, ball
`‖η‖ ≤ r` with `2 g r ≤ 1` and `16 ewaldConst · m · g · r ≤ (2/π)³`:
`‖η₁ - η₂‖ ≤ 2 (π/2)³ ewaldConst k · sup_{S²×S²} |A_{η₁} - A_{η₂}|`. -/
theorem voxel_norm_sub_le_of_physicalFarField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ (2 / π) ^ 3)
    {η₁ η₂ : SupportedL2 X hX} (hv₁ : (η₁ : L2R 3) ∈ voxelClass hh n)
    (hv₂ : (η₂ : L2R 3) ∈ voxelClass hh n) (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ 3 * ewaldConst k * M := by
  refine voxel_norm_sub_le_of_farField hk hXfin hR hXsub hh hn hmesh hr hgr hsmall hv₁ hv₂ h₁ h₂
    hM0 ?_
  intro ω θ hω hθ
  rw [farField_eq_physical k hXfin hR hXsub η₁ ω θ (greenBound_mul_lt_one hgr h₁),
    farField_eq_physical k hXfin hR hXsub η₂ ω θ (greenBound_mul_lt_one hgr h₂)]
  exact hM ω θ hω hθ

/-- **Non-vacuous voxel form:** there is `r > 0` such that on `‖η‖ ≤ r` of the voxel class the
physical far fields on `S² × S²` determine the contrast with constant `2 (π/2)³ ewaldConst k`. -/
theorem voxel_exists_physical_stability_radius {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π) :
    ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ voxelClass hh n →
      (η₂ : L2R 3) ∈ voxelClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
          farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) →
      ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ 3 * ewaldConst k * M := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ :=
    exists_small_radius (greenBound_nonneg k R) hA (by positivity : (0 : ℝ) < (2 / π) ^ 3)
  exact ⟨r, hr0, fun η₁ η₂ hv₁ hv₂ h₁ h₂ M hM0 hM =>
    voxel_norm_sub_le_of_physicalFarField hk hXfin hR hXsub hh hn hmesh hr0.le hgr hsmall hv₁ hv₂
      h₁ h₂ hM0 hM⟩

/-- **Non-vacuous hat (Q1) form**, constant `2 (π/2)⁶ ewaldConst k`. -/
theorem hat_exists_physical_stability_radius {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π) :
    ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ hatClass hh n →
      (η₂ : L2R 3) ∈ hatClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
          farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) →
      ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ (2 * 3) * ewaldConst k * M := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ :=
    exists_small_radius (greenBound_nonneg k R) hA (by positivity : (0 : ℝ) < (2 / π) ^ (2 * 3))
  refine ⟨r, hr0, fun η₁ η₂ hv₁ hv₂ h₁ h₂ M hM0 hM => ?_⟩
  refine hat_norm_sub_le_of_farField hk hXfin hR hXsub hh hn hmesh hr0.le hgr hsmall hv₁ hv₂ h₁ h₂
    hM0 ?_
  intro ω θ hω hθ
  rw [farField_eq_physical k hXfin hR hXsub η₁ ω θ (greenBound_mul_lt_one hgr h₁),
    farField_eq_physical k hXfin hR hXsub η₂ ω θ (greenBound_mul_lt_one hgr h₂)]
  exact hM ω θ hω hθ

end Classes

/-! ### Section 4: The capstone with clause 5 restated on physical far fields -/

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D, BORN BRANCH ON REAL FAR FIELDS** (uniqueness and
Lipschitz stability on visible classes; not a reconstruction algorithm from measured data).
The full statement of `physical_diffraction_tomography_3D` (clauses 1-5), and:

5′. for every class `V` visible through the Ewald ball `closedBall 0 (k/π)` with margin `c > 0`
  there is `r > 0` such that any two `L²` contrasts of `V` in the ball `‖η‖ ≤ r` (passive or not)
  whose physical far fields `A_η(ω; θ)` differ by at most `M` on `S² × S²` satisfy
  `‖η₁ - η₂‖ ≤ (2 ewaldConst k / c) M`;
5″. on voxel classes of mesh at least `√3/4` wavelengths the same holds with the explicit
  constant `2 (π/2)³ ewaldConst k`. -/
theorem physical_diffraction_tomography_3D_farField {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) :
    -- clauses 1-5 of the physical capstone, verbatim
    type_of% (physical_diffraction_tomography_3D hk hX hR hXsub hRL) ∧
    -- 5′. Born branch from the physical far fields on S² × S², any visible class
    (∀ {V : Submodule ℂ (L2R 3)} {c : ℝ}, 0 < c →
      (∀ g ∈ V, c * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖) →
      ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ V → (η₂ : L2R 3) ∈ V →
        ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
        (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
            farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) →
        ‖η₁ - η₂‖ ≤ 2 * ewaldConst k / c * M) ∧
    -- 5″. voxel classes, explicit constant
    (∀ {κ : Type} [Fintype κ] {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ},
      Function.Injective n → Real.sqrt 3 / (2 * h) ≤ k / π →
      ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ voxelClass hh n →
        (η₂ : L2R 3) ∈ voxelClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
        (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
            farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) →
        ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ 3 * ewaldConst k * M) := by
  refine ⟨physical_diffraction_tomography_3D hk hX hR hXsub hRL,
    fun hc hvis => exists_physical_stability_radius hk.ne' hXfin hR hXsub hc hvis,
    fun hh _ hn hmesh => ?_⟩
  exact voxel_exists_physical_stability_radius hk.ne' hXfin hR hXsub hh hn
    (by rwa [abs_of_pos hk])

end MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
