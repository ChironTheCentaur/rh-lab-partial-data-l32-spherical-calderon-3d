/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D
public import MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D

/-!
# 2D Lippmann-Schwinger Solvability for Passive Media (DT link 5, rung R5e-4)

For every wavenumber `k > 0`, every measurable `X ⊆ closedBall 0 R` and every bounded contrast
`η ∈ L²(X)` with `Im η ≥ 0` a.e. (a passive medium), the 2D Lippmann-Schwinger operator
`1 - V_k η` on `L²(X)` is invertible: the 2D scattering problem has a unique solution for every
incident field.

This is the glue of two rungs:
* R5e-2 (`HomogeneousFarFieldVanishing2D.lsFarField2D_eq_zero_of_homogeneous`): the energy
  identity `k² ∫ Im η |u|² + k ‖A‖²_{L²(S¹)} = 0` forces a homogeneous solution of a passive
  medium to have zero far field on `S¹`;
* R5e-3 (`HelmholtzGreenUniqueness2D.isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero`): Rellich plus
  unique continuation turn zero far field of every homogeneous solution into invertibility.

NOT proved here: Runge density or far-field uniqueness for the inverse problem (T5b, rung R5f).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D

namespace MathlibExt.Analysis.Scattering.PassiveNonResonance2D

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

/-- **Homogeneous solutions vanish in passive 2D media:** for bounded `η` with `Im η ≥ 0` a.e.,
the only `u ∈ L²(X)` with `V_k η u = u` is `u = 0`. -/
theorem eq_zero_of_lsOp2D_eq_self_of_passive (hR : 0 ≤ R) (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) : u = 0 :=
  HelmholtzGreenUniqueness2D.eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero hk hX hXsub hR hB
    hu (HomogeneousFarFieldVanishing2D.lsFarField2D_eq_zero_of_homogeneous hk hX hXsub η hB
      hpassive hu).2.2

/-- **2D Lippmann-Schwinger solvability for passive media (R5e-4):** for bounded `η` with
`Im η ≥ 0` a.e., `1 - V_k η` is a unit in the bounded operators on `L²(X)`, for every `k > 0`. -/
theorem isUnit_one_sub_lsOp2D_of_passive (hR : 0 ≤ R) (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  HelmholtzGreenUniqueness2D.isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero hk hX hXsub hR hB
    fun _ hu => (HomogeneousFarFieldVanishing2D.lsFarField2D_eq_zero_of_homogeneous hk hX hXsub η
      hB hpassive hu).2.2

/-- **Unique solvability of the 2D Lippmann-Schwinger equation for passive media:** for every
incident field `f ∈ L²(X)` there is exactly one `u ∈ L²(X)` with `u - V_k η u = f`. -/
theorem existsUnique_lippmannSchwinger2D_of_passive (hR : 0 ≤ R) (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) (f : Lp ℂ 2 (volX X)) :
    ∃! u : Lp ℂ 2 (volX X), u - lsOp2D hk hX hXsub η u = f := by
  obtain ⟨U, hU⟩ := isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hR η hB hpassive
  refine ⟨(↑U⁻¹ : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X)) f, ?_, fun v hv => ?_⟩
  · have h := DFunLike.congr_fun U.mul_inv f
    rw [hU] at h
    simpa using h
  · have h := DFunLike.congr_fun U.inv_mul v
    rw [hU] at h
    simp only [mul_apply_eq_comp, one_apply_eq_self, sub_apply, hv] at h
    exact h.symm

end MathlibExt.Analysis.Scattering.PassiveNonResonance2D
