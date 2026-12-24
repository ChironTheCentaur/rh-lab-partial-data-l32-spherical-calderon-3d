/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
public import MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-!
# Forward Field Existence at Real `k` for `L²` Contrasts (link 1 on main's contrast class)

`ForwardFieldExistencePassive3DND` closed link 1 of the diffraction-tomography closure map for
essentially bounded passive contrasts. Main's contrast class is `SupportedL2 X hX` (`L²`). This
file removes the boundedness hypothesis: the only place it was used is unique continuation, and
`SquareIntegrableContrastUniqueContinuation3DND` proves unique continuation for
`Δ + k²(1 + η)` with `η ∈ L²(ℝ³)` for essentially bounded solutions. The homogeneous field is
bounded because main's Lippmann–Schwinger operator acts on `L^∞(X)` and the Green kernel is
locally `L²` in 3D.

## Main results

* `eq_zero_of_homogeneous_of_farField_eq_zero_L2`: `k > 0`, any `η ∈ SupportedL2 X hX` (complex),
  `V_k(η) u = u` and zero far field on `S²` ⇒ `u = 0`.
* `eq_zero_of_homogeneous_of_passive_L2`: adds passivity (`0 ≤ Im η`) ⇒ zero far field (R2).
* **`isUnit_one_sub_helmholtzVolumeBilin_of_passive`**: for EVERY `k > 0` and EVERY contrast
  `η ∈ SupportedL2 X hX` with `0 ≤ Im η` a.e. on `X`, `IsUnit (1 - helmholtzVolumeBilin k hX hR
  hXsub η)`: the non-resonance hypothesis carried by the downstream `Scattering` files, with no
  boundedness or smallness assumption.
* `isUnit_one_sub_helmholtz3DSystem_G_of_passive` (the exact downstream form) and
  `existsUnique_lippmannSchwinger_of_passive` (unique `u = u₀ + V_k(η) u` for every `u₀ ∈ L^∞(X)`).

## Honest scope

Passivity `0 ≤ Im η` is needed (R1: invertibility fails for some complex `η`). `k > 0` only.
The proof is three-dimensional (the lattice sum `Σ ‖σ_n‖⁻²` over `ℤ³` converges; over `ℤ^d` with
`d ≥ 4` it does not).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set Metric InnerProductSpace Laplacian
open scoped ENNReal

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ}

/-- **Uniqueness from zero far field for `L²` contrasts (R3 + `L²` unique continuation):** for
`k > 0` and any contrast `η ∈ SupportedL2 X hX` (complex values, no bound), every homogeneous
solution `V_k(η) u = u` whose far field vanishes on `S²` is zero. -/
theorem eq_zero_of_homogeneous_of_farField_eq_zero_L2 {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) {u : LInfR3 X}
    (hu : helmholtzVolumeBilin k hX hR hXsub η u = u)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) : u = 0 := by
  have hwu := ae_helmholtzVolumeRaw_eq_of_homogeneous hX k hR hXsub η hu
  set w := helmholtzVolumeRaw k η u with hw_def
  have hw1 : Integrable w volume := memLp_one_iff_integrable.mp
    (memLp_helmholtzVolumeRaw_of_farField_eq_zero hk hR hXsub η u hff 1)
  have hout : ∀ x : R3, x ∉ closedBall (0 : R3) R → w x = 0 := fun x hx =>
    helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le hXsub η u hff
      (by simpa [mem_closedBall, dist_zero_right, not_le] using hx)
  set K := k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖
  have hK : 0 ≤ K := by positivity
  have hwK : ∀ᵐ x ∂(volume : Measure R3), ‖w x‖ ≤ K := Eventually.of_forall fun x => by
    by_cases hx : x ∈ closedBall (0 : R3) R
    · exact norm_helmholtzVolumeRaw_le_of_norm_le k hR hXsub η u
        (by simpa [mem_closedBall, dist_zero_right] using hx)
    · rw [hout x hx, norm_zero]; exact hK
  have hη2 : MemLp (X.indicator ((η : L2R 3) : R3 → ℂ)) 2 volume :=
    (Lp.memLp (η : L2R 3)).indicator hX.nullMeasurableSet
  have hw0 : w =ᵐ[volume] 0 :=
    helmholtz_unique_continuation_L2_3D (k := k)
      (aestronglyMeasurable_helmholtzVolumeRaw_volume k η u) hwK (Eventually.of_forall hout) hη2
      (fun φ hφ hφc => helmholtzVolumeRaw_weak_of_homogeneous hX k hR hXsub η hu hw1 hφ hφc)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hwu, ae_restrict_of_ae hw0] with y h1 h2
  rw [← h1, h2, Pi.zero_apply]

/-- **Uniqueness for passive `L²` contrasts (R2 + R3 + `L²` UCP):** for `k > 0` and any
`η ∈ SupportedL2 X hX` with `0 ≤ Im η` a.e. on `X`, the homogeneous Lippmann–Schwinger equation
has only `u = 0`. -/
theorem eq_zero_of_homogeneous_of_passive_L2 {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X} (hu : helmholtzVolumeBilin k hX hR hXsub η u = u) : u = 0 :=
  eq_zero_of_homogeneous_of_farField_eq_zero_L2 hX hk hR hXsub η hu
    (farFieldAmplitude3D_eq_zero_of_homogeneous hX hk hR hXsub η hpassive hu).2.2

/-- **FORWARD FIELD EXISTENCE AT REAL `k`, MAIN'S CONTRAST CLASS:** for EVERY `k > 0` and EVERY
contrast `η ∈ SupportedL2 X hX` with `0 ≤ Im η` a.e. on `X`, the outgoing 3D Helmholtz
Lippmann–Schwinger operator is non-resonant: `IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`.
No boundedness, no smallness: passivity is the only hypothesis on `η`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_passive {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
  (isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_passive_L2 hX hk hR hXsub η hpassive hu

/-- **The downstream hypothesis, discharged on main's contrast class:** for main's concrete 3D
outgoing Helmholtz system (any direction `θ`, any mask `Y`), `IsUnit (1 - S.G η)` for every
`k > 0` and every passive `L²` contrast. -/
theorem isUnit_one_sub_helmholtz3DSystem_G_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {Y : Set R3} (hY : MeasurableSet Y) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (helmholtz3DSystem k θ hX hY hR hXsub).G η) :=
  (isUnit_one_sub_helmholtz3DSystem_G_iff hX k hR hXsub θ hY η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_passive_L2 hX hk hR hXsub η hpassive hu

/-- **Unique forward field for `L²` contrasts:** for every `k > 0`, every passive contrast
`η ∈ SupportedL2 X hX` and every incident field `u₀ ∈ L^∞(X)`, the Lippmann–Schwinger equation
`u = u₀ + V_k(η) u` has exactly one solution in `L^∞(X)`. -/
theorem existsUnique_lippmannSchwinger_of_passive {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (u₀ : LInfR3 X) : ∃! u : LInfR3 X, u = u₀ + helmholtzVolumeBilin k hX hR hXsub η u := by
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR hXsub η hpassive)
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique u₀
  refine ⟨u, ?_, fun v hv => huniq v ?_⟩
  · have h : u - helmholtzVolumeBilin k hX hR hXsub η u = u₀ := by simpa using hu
    exact sub_eq_iff_eq_add.mp h
  · have h : v - helmholtzVolumeBilin k hX hR hXsub η v = u₀ := sub_eq_iff_eq_add.mpr hv
    simpa using h

end MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND
