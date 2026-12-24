/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

/-!
# A Novikov-type volume equation for the CGO data (3D)

`PhysicalDiffractionTomography3D` proves that plane-wave far fields determine the CGO scattering
transform `t_η(ξ, k, s)`, but only through a uniqueness argument (Runge density and Ramm's
Property C). This file gives the first step towards an explicit map: the CGO data are a pairing
of the **physical** scattering operator against the unique solution of a linear equation. That
equation has `η` in its coefficients (`Q_ζ(η U₀ ·)`), so this is a formula **given `η`**, not a
reconstruction from measured data (the data-only version is Novikov's Tier B, open).

Write `G₀` for the physical (outgoing) volume potential `G₀ F (x) = k² ∫_X Φ_k(x - y) η(y) F(y) dy`
and `G_ζ` for the periodic Faddeev (Hähner) potential of the box `L > 2R` (the resolvent that
builds the CGO solutions `w = e^{iζ·x}(1 + e^{iπ⟨b₂,x⟩/L} r)` on `main`). Both are explicit and
`G_ζ` does not involve `η` except through the source. Let `U₀` be the physical forward map: for an
incident field `V ∈ L²(X)`, `U₀ V` is the total field, `U₀ V = V + G₀ (U₀ V)`, computed as
`U₀ V = V + (1 - G₀ η)⁻¹ G₀(η V)`. Put `Q_ζ = G_ζ - G₀`.

## Main results

1. **Novikov volume equation (`novikov_volume_equation`):** for every bounded `η` with
   `1 - G₀ η` invertible and every admissible `ζ` above the Faddeev threshold, the equation
   `V = e^{iζ·x} + Q_ζ (η U₀ V)` on `X` has **exactly one** solution `V ∈ L²(X)` (the incident
   part of the CGO wave), and `U₀ V` is the CGO wave `w` itself.
2. **CGO transform as a physical pairing (`cgoScatteringTransform_eq_novikov`):**
   `t_η(ξ, k, s) = k² ∫_X e^{-iζ₁·x} η(x) (U₀ V)(x) dx` for that solution `V`.
3. **Limit formula given the Novikov solutions
   (`physical_diffraction_tomography_novikovLimit_3D`):** for passive
   bounded `η` and `k > 0`, the Novikov solutions `V_s` exist and are unique, and
   `𝓕(1_X η)(ξ / 2π) = lim_{s → ∞} ∫_X e^{-iζ₁(s)·x} η (U₀ V_s)` with the explicit rate
   `L⁴ k² ‖η‖² / (2π s - L k² ‖η‖)`. Plane-wave far fields determine all of these quantities.

## Route

`w = e^{iζ·x} + G_ζ(η w)` is the CGO equation (from `cgoRemainderG_solves`). Writing
`G_ζ = G₀ + Q_ζ` and `V = w - G₀(η w)` gives `w = V + G₀(η w)`, i.e. `w = U₀ V`, and then
`V = e^{iζ·x} + Q_ζ(η U₀ V)`. Conversely any solution `V` gives a field `W = U₀ V` with
`W = e^{iζ·x} + G_ζ(η W)`; on the torus its remainder solves the Faddeev fixed-point equation, which
is a contraction (`‖G_ζ M_{k²η}‖ < 1`), so `W = w` and `V` is unique. No Fredholm theory, no
spherical harmonics.

## What is still not explicit

`U₀` is the physical forward operator, not yet the far-field data: the plane-wave far field is
the pairing `⟨e^{-ik⟨·,ω⟩}, η U₀ e^{ik⟨·,θ⟩}⟩`. Expressing the two pairings this equation uses
(`Q_ζ(η U₀ ·)` and `⟨e^{-iζ₁·x}, η U₀ ·⟩` on the incident fields it produces) through the
far-field pattern is the next rung (see the handoff in the project files).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

variable {X : Set R3}

/-! ### Section 1: the physical volume potential of an `L²(X)` source -/

section PhysPot

/-- `L²(X)`, the space of incident fields. -/
abbrev L2X (X : Set R3) := Lp ℂ 2 ((volume : Measure R3).restrict X)

theorem isFiniteMeasure_restrict_X {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) :
    IsFiniteMeasure ((volume : Measure R3).restrict X) :=
  isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne

theorem memLp_two_of_lInf {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (u : LInfR3 X) :
    MemLp (u : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := by
  have := isFiniteMeasure_restrict_X hXsub
  exact (Lp.memLp u).mono_exponent (by simp)

/-- The physical (outgoing) volume potential of the induced source `η F`:
`G₀(η F)(x) = k² ∫_X Φ_k(x - y) η(y) F(y) dy`. -/
def physPot (k : ℝ) (η : LInfR3 X) (F : R3 → ℂ) (x : R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) * (η y * F y)

theorem memLp_eta_mul (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (fun y => η y * F y) 2 ((volume : Measure R3).restrict X) :=
  memLp_mul_of_bound hF (Lp.aestronglyMeasurable η) (ae_norm_le_LInfR3_norm η)

theorem memLp_indicator_eta_mul' (hX : MeasurableSet X) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (X.indicator (fun y => η y * F y)) 2 (volume : Measure R3) :=
  (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr (memLp_eta_mul η hF)

/-- The induced source `1_X η F ∈ L²(X)`. -/
def srcOf (hX : MeasurableSet X) (η : LInfR3 X) (F : R3 → ℂ)
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) : SupportedL2 X hX :=
  supportedOf hX _ (memLp_indicator_eta_mul' hX η hF) (indicator_notMem_eq_zero _)

theorem srcOf_ae (hX : MeasurableSet X) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((srcOf hX η F hF : SupportedL2 X hX) : L2R 3) y * oneX X y = η y * F y := by
  filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _ (memLp_indicator_eta_mul' hX η hF)
      (indicator_notMem_eq_zero _)), oneX_coeFn X, ae_restrict_mem hX] with y h1 h2 hyX
  rw [srcOf, h1, h2, Set.indicator_of_mem hyX, mul_one]

theorem physPot_eq_raw (k : ℝ) (hX : MeasurableSet X) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) (x : R3) :
    physPot k η F x = helmholtzVolumeRaw k (srcOf hX η F hF) (oneX X) x := by
  unfold physPot helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [srcOf_ae hX η hF] with y hy
  rw [hy]

theorem physPot_lInf_eq_raw (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η u : LInfR3 X) (x : R3) :
    physPot k η u x = helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x := by
  unfold physPot helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η] with y hy
  rw [hy]

theorem integrable_green_eta_mul (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {x : R3} (hx : x ∈ X) :
    Integrable (fun y => helmholtzGreen3D k (x - y) * (η y * F y))
      ((volume : Measure R3).restrict X) := by
  refine (integrable_helmholtzGreen_mul k hR hXsub (srcOf hX η F hF) (oneX X) hx).1.congr ?_
  filter_upwards [srcOf_ae hX η hF] with y hy
  rw [hy]

theorem physPot_add (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F₁ F₂ : R3 → ℂ}
    (hF₁ : MemLp F₁ 2 ((volume : Measure R3).restrict X))
    (hF₂ : MemLp F₂ 2 ((volume : Measure R3).restrict X)) {x : R3} (hx : x ∈ X) :
    physPot k η (fun y => F₁ y + F₂ y) x = physPot k η F₁ x + physPot k η F₂ x := by
  unfold physPot
  rw [← mul_add, ← integral_add (integrable_green_eta_mul k hX hR hXsub η hF₁ hx)
    (integrable_green_eta_mul k hX hR hXsub η hF₂ hx)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

theorem physPot_sub (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F₁ F₂ : R3 → ℂ}
    (hF₁ : MemLp F₁ 2 ((volume : Measure R3).restrict X))
    (hF₂ : MemLp F₂ 2 ((volume : Measure R3).restrict X)) {x : R3} (hx : x ∈ X) :
    physPot k η (fun y => F₁ y - F₂ y) x = physPot k η F₁ x - physPot k η F₂ x := by
  unfold physPot
  rw [← mul_sub, ← integral_sub (integrable_green_eta_mul k hX hR hXsub η hF₁ hx)
    (integrable_green_eta_mul k hX hR hXsub η hF₂ hx)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

theorem physPot_congr (k : ℝ) (η : LInfR3 X) {F₁ F₂ : R3 → ℂ}
    (h : F₁ =ᵐ[(volume : Measure R3).restrict X] F₂) (x : R3) :
    physPot k η F₁ x = physPot k η F₂ x := by
  unfold physPot
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- `G₀(η F)` as an element of `L^∞(X)`. -/
def physPotLInf (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (F : R3 → ℂ)
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) : LInfR3 X :=
  helmholtzVolumeBilin k hX hR hXsub (srcOf hX η F hF) (oneX X)

theorem physPotLInf_coeFn (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    (physPotLInf k hX hR hXsub η F hF : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      physPot k η F := by
  rw [physPotLInf, helmholtzVolumeBilin_apply]
  filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub (srcOf hX η F hF) (oneX X)] with x hx
  rw [hx, physPot_eq_raw k hX η hF x]

theorem memLp_physPot (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (physPot k η F) 2 ((volume : Measure R3).restrict X) :=
  (memLp_two_of_lInf hXsub _).ae_eq (physPotLInf_coeFn k hX hR hXsub η hF)

end PhysPot

/-! ### Section 2: the physical forward map on `L²(X)` incident fields -/

section PhysTotal

/-- The **physical total field** `U₀ V = V + (1 - G₀ η)⁻¹ G₀(η V)` of an incident field
`V ∈ L²(X)` (for `V` a plane wave this is the physical `totalField`). -/
def physTotal (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (V : L2X X) (x : R3) : ℂ :=
  V x + lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)
    (physPotLInf k hX hR hXsub η V (Lp.memLp V)) x

theorem memLp_physTotal (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (V : L2X X) :
    MemLp (physTotal k hX hR hXsub η V) 2 ((volume : Measure R3).restrict X) :=
  (Lp.memLp V).add (memLp_two_of_lInf hXsub _)

/-- **`U₀ V` solves the Lippmann–Schwinger equation** `U₀ V = V + G₀(η U₀ V)` on `X`. -/
theorem physTotal_ls {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) :
    physTotal k hX hR hXsub η V =ᵐ[(volume : Measure R3).restrict X]
      fun x => V x + physPot k η (physTotal k hX hR hXsub η V) x := by
  set ηs := lInfToSupportedL2 hX hR hXsub η
  set T := helmholtzVolumeBilin k hX hR hXsub ηs
  set P := physPotLInf k hX hR hXsub η V (Lp.memLp V)
  set u := lsResolvent k hX hR hXsub ηs P
  have hspec : u - T u = P := lsResolvent_spec hR hXsub ηs hunit P
  have hTu : (T u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] helmholtzVolumeRaw k ηs u := by
    have h := helmholtzVolumeOp_coeFn k hX hR hXsub ηs u
    rw [← helmholtzVolumeBilin_apply] at h
    exact h
  have hsub := Lp.coeFn_sub u (T u)
  rw [hspec] at hsub
  filter_upwards [ae_restrict_mem hX, hTu, hsub,
    physPotLInf_coeFn k hX hR hXsub η (Lp.memLp V)] with x hx h1 h2 h3
  have hadd := physPot_add k hX hR hXsub η (Lp.memLp V) (memLp_two_of_lInf hXsub u) hx
  change V x + u x = V x + physPot k η (fun y => V y + u y) x
  rw [hadd, physPot_lInf_eq_raw k hX hR hXsub η u x, ← h1, ← h3, h2, Pi.sub_apply]
  ring

/-- **Uniqueness for the Lippmann–Schwinger equation with `L²` incident field:** if
`W = V + G₀(η W)` on `X` then `W = U₀ V`. -/
theorem physTotal_eq_of_ls {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) {W : R3 → ℂ} (hW : MemLp W 2 ((volume : Measure R3).restrict X))
    (hls : W =ᵐ[(volume : Measure R3).restrict X] fun x => V x + physPot k η W x) :
    physTotal k hX hR hXsub η V =ᵐ[(volume : Measure R3).restrict X] W := by
  set ηs := lInfToSupportedL2 hX hR hXsub η
  set T := helmholtzVolumeBilin k hX hR hXsub ηs
  set P := physPotLInf k hX hR hXsub η V (Lp.memLp V)
  set u := lsResolvent k hX hR hXsub ηs P
  set PW := physPotLInf k hX hR hXsub η W hW
  set D : LInfR3 X := u - PW
  have hU := memLp_physTotal k hX hR hXsub η V
  -- `d = U₀ V - W` agrees with `D` and solves `d = G₀(η d)`
  have hdD : (fun x => physTotal k hX hR hXsub η V x - W x) =ᵐ[(volume : Measure R3).restrict X]
      (D : R3 → ℂ) := by
    filter_upwards [hls, Lp.coeFn_sub u PW, physPotLInf_coeFn k hX hR hXsub η hW]
      with x h1 h2 h3
    change V x + u x - W x = _
    rw [h2, Pi.sub_apply, h3, h1]
    ring
  have hfix : ∀ᵐ x ∂((volume : Measure R3).restrict X), D x = T D x := by
    have hTD : (T D : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] helmholtzVolumeRaw k ηs D := by
      have h := helmholtzVolumeOp_coeFn k hX hR hXsub ηs D
      rw [← helmholtzVolumeBilin_apply] at h
      exact h
    filter_upwards [ae_restrict_mem hX, hdD, hTD, physTotal_ls hX hR hXsub η hunit V, hls]
      with x hx h1 h2 h3 h4
    rw [h2, ← physPot_lInf_eq_raw k hX hR hXsub η D x, ← physPot_congr k η hdD x,
      physPot_sub k hX hR hXsub η hU hW hx, ← h1]
    rw [h3] at ⊢
    conv_lhs => rw [h4]
    ring
  have hD : D = T D := Lp.ext (by filter_upwards [hfix] with x hx; exact hx)
  have hinv : lsResolvent k hX hR hXsub ηs * (1 - T) = 1 := Ring.inverse_mul_cancel _ hunit
  have hD0 : D = 0 := by
    have h1 : (1 - T) D = 0 := by rw [sub_apply, one_apply_eq_self, ← hD, sub_self]
    have h2 : (lsResolvent k hX hR hXsub ηs * (1 - T)) D = 0 := by
      change lsResolvent k hX hR hXsub ηs ((1 - T) D) = 0
      rw [h1, map_zero]
    rwa [hinv, one_apply_eq_self] at h2
  filter_upwards [hdD, Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with x h1 h2
  rw [hD0] at h1
  have : physTotal k hX hR hXsub η V x - W x = 0 := by rw [h1, h2]; rfl
  exact sub_eq_zero.mp this

/-- A plane wave `e^{ik⟨·,θ⟩}` as an `L²(X)` incident field. -/
def planeWaveL2 (k : ℝ) (θ : R3) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) : L2X X :=
  (memLp_two_of_lInf hXsub (incidentPlaneWave k θ X)).toLp _

/-- **On plane waves, `U₀` is the physical total field** of `PhysicalDiffractionTomography3D`. -/
theorem physTotal_planeWaveL2 {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (θ : R3) :
    physTotal k hX hR hXsub η (planeWaveL2 k θ hXsub) =ᵐ[(volume : Measure R3).restrict X]
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ := by
  set ηs := lInfToSupportedL2 hX hR hXsub η
  set u := totalField k hX hR hXsub ηs θ
  refine physTotal_eq_of_ls hX hR hXsub η hunit _ (memLp_two_of_lInf hXsub u) ?_
  have hLS := totalField_eq_add_of_isUnit k hX hR hXsub ηs hunit θ
  have hTu := helmholtzVolumeOp_coeFn k hX hR hXsub ηs u
  rw [← helmholtzVolumeBilin_apply] at hTu
  have hadd := Lp.coeFn_add (incidentPlaneWave k θ X) (helmholtzVolumeBilin k hX hR hXsub ηs u)
  rw [← hLS] at hadd
  filter_upwards [hadd, hTu,
    MemLp.coeFn_toLp (memLp_two_of_lInf hXsub (incidentPlaneWave k θ X))] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, ← physPot_lInf_eq_raw k hX hR hXsub η u x, planeWaveL2, h3]

/-- **The plane-wave far field is a pairing of `U₀`:**
`A(ω; θ) = (k² / 4π) ∫_X e^{-ik⟨y,ω⟩} η(y) (U₀ e^{ik⟨·,θ⟩})(y) dy`. -/
theorem farField_eq_physTotal_pairing {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (θ ω : R3) :
    farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (planeWaveL2 k θ hXsub) y) := by
  unfold farFieldAmplitude3D
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η,
    physTotal_planeWaveL2 hX hR hXsub η hunit θ] with y h1 h2
  rw [h1, h2]

end PhysTotal

/-! ### Section 3: the periodic Faddeev potential and the CGO fixed point -/

section FaddeevPot

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c L : ℝ}

theorem cgoPlaneWave_negVec_mul (ζ : ComplexVec3) (x : R3) :
    cgoPlaneWave (negVec ζ) x * cgoPlaneWave ζ x = 1 := by
  unfold cgoPlaneWave
  rw [evalR_negVec, ← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero]

theorem halfPhase_mul_conj (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) :
    halfPhase b L x * conj (halfPhase b L x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; simp

/-- The source `e^{-iπ⟨b₂,x⟩/L} e^{-iζ·x} k² 1_X(x) η(x) F(x)` of the periodic Faddeev
potential, on `ℝ³`. -/
def faddeevSrcFun (k : ℝ) (X : Set R3) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (F : R3 → ℂ) (x : R3) : ℂ :=
  conj (halfPhase b L x) * cgoPlaneWave (negVec ζ) x *
    (((k ^ 2 : ℝ) : ℂ) * X.indicator (fun y => η y * F y) x)

open Classical in
/-- The same source pulled back to the torus by the box chart (`0` if not square integrable). -/
def faddeevSrc (k : ℝ) (X : Set R3) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (F : R3 → ℂ) : L2Torus3 :=
  if h : MemLp (fun τ => faddeevSrcFun k X η ζ b L F (torusToBox b L τ)) 2 torusMeasure3 then
    h.toLp _
  else 0

/-- **The periodic Faddeev (Hähner) volume potential** of the induced source `η F`:
`G_ζ(η F)(x) = e^{iζ·x} e^{iπ⟨b₂,x⟩/L} (G_{ζ,b} source)(Q_L⁻¹ x)`. -/
def faddeevPot (k : ℝ) (X : Set R3) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (F : R3 → ℂ) (x : R3) : ℂ :=
  cgoPlaneWave ζ x * halfPhase b L x *
    faddeevTorusOpG ζ b hadm hL (faddeevSrc k X η ζ b L F) (boxToTorus b L x)

/-- **Novikov's kernel operator** `Q_ζ = G_ζ - G₀`: the periodic Faddeev potential minus the
physical outgoing one. It does not depend on `η` except through the source `η F`. -/
def novikovQ (k : ℝ) (X : Set R3) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (F : R3 → ℂ) (x : R3) : ℂ :=
  faddeevPot k X η ζ b hadm hL F x - physPot k η F x

theorem memLp_faddeevSrcFun (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (faddeevSrcFun k X η ζ b L F) 2 (volume : Measure R3) := by
  have hI := memLp_indicator_eta_mul' hX η hF
  set C : ℝ := Real.exp (‖(negVec ζ).im‖ * R) * k ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable (faddeevSrcFun k X η ζ b L F) volume := by
    unfold faddeevSrcFun
    exact ((Complex.continuous_conj.measurable.comp
      (measurable_halfPhase b L)).aestronglyMeasurable.mul
      (continuous_cgoPlaneWave (negVec ζ)).aestronglyMeasurable).mul
      (aestronglyMeasurable_const.mul hI.aestronglyMeasurable)
  refine (hI.const_mul (C : ℂ)).of_le hmeas (Eventually.of_forall fun x => ?_)
  unfold faddeevSrcFun
  by_cases hx : x ∈ X
  · have he := norm_cgoPlaneWave_le_of_mem hXsub (negVec ζ) hx
    simp only [norm_mul, RCLike.norm_conj, norm_halfPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg hC0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 2), hC]
    calc ‖cgoPlaneWave (negVec ζ) x‖ * (k ^ 2 * ‖X.indicator (fun y => η y * F y) x‖)
        ≤ Real.exp (‖(negVec ζ).im‖ * R) * (k ^ 2 * ‖X.indicator (fun y => η y * F y) x‖) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, norm_zero]; positivity

theorem memLp_faddeevSrcFun_torus (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (fun τ => faddeevSrcFun k X η ζ b L F (torusToBox b L τ)) 2 torusMeasure3 :=
  memLp_comp_torusToBox hL ((memLp_faddeevSrcFun k hX hXsub η ζ b L hF).restrict _)

theorem faddeevSrc_coeFn (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    (faddeevSrc k X η ζ b L F : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => faddeevSrcFun k X η ζ b L F (torusToBox b L τ) := by
  simp only [faddeevSrc, memLp_faddeevSrcFun_torus k hX hXsub η ζ b hL hF, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- The source only depends on `F` a.e. on `X`. -/
theorem faddeevSrc_congr (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) {F₁ F₂ : R3 → ℂ}
    (hF₁ : MemLp F₁ 2 ((volume : Measure R3).restrict X))
    (h : F₁ =ᵐ[(volume : Measure R3).restrict X] F₂) :
    faddeevSrc k X η ζ b L F₁ = faddeevSrc k X η ζ b L F₂ := by
  have hF₂ : MemLp F₂ 2 ((volume : Measure R3).restrict X) := hF₁.ae_eq h
  have hvol : ∀ᵐ x ∂(volume : Measure R3),
      faddeevSrcFun k X η ζ b L F₁ x = faddeevSrcFun k X η ζ b L F₂ x := by
    have h' := (ae_restrict_iff' hX).mp h
    filter_upwards [h'] with x hx
    unfold faddeevSrcFun
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX]
    · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]
  have htor := (quasiMeasurePreserving_torusToBox (b := b) hL).ae hvol
  apply Lp.ext
  filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hF₁,
    faddeevSrc_coeFn k hX hXsub η ζ b hL hF₂, htor] with τ h1 h2 h3
  rw [h1, h2]
  exact h3

/-- **The CGO wave's source is the CGO fixed-point right-hand side:** for every torus function
`r`, the Faddeev source of `η w` with `w = e^{iζ·x}(1 + e^{iπ⟨b₂,x⟩/L} r)` is
`M_{k²η} r + source`. -/
theorem faddeevSrc_cgoWaveR (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hL : 0 < L) (hRL : 2 * R < L) (r : L2Torus3) :
    faddeevSrc k X η ζ b L (cgoWaveR ζ b L r) =
      torusContrastMulCLM k hX η b hL r + torusSource k hX η b hL := by
  have hw := memLp_cgoWaveR hX hXsub ζ (b := b) hL hRL r
  have hsrc_ae : (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := by
    unfold torusSource; exact MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hw,
    Lp.coeFn_add (torusContrastMulCLM k hX η b hL r) (torusSource k hX η b hL),
    torusContrastMulCLM_coeFn k hX η b hL r, hsrc_ae] with τ h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  unfold faddeevSrcFun torusContrastFun
  by_cases hx : torusToBox b L τ ∈ X
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simp only [cgoWaveR, boxToTorus_torusToBox hL]
    have he := cgoPlaneWave_negVec_mul ζ (torusToBox b L τ)
    have hp := halfPhase_mul_conj b L (torusToBox b L τ)
    linear_combination (((k ^ 2 : ℝ) : ℂ) * η (torusToBox b L τ) *
        conj (halfPhase b L (torusToBox b L τ)) *
        (1 + halfPhase b L (torusToBox b L τ) * r τ)) * he +
      (((k ^ 2 : ℝ) : ℂ) * η (torusToBox b L τ) * r τ) * hp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    ring

/-- A fixed point of a strict contraction vanishes. -/
theorem eq_zero_of_eq_apply_of_norm_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} (hT : ‖T‖ < 1) {d : E} (hd : d = T d) : d = 0 := by
  have h1 : ‖d‖ ≤ ‖T‖ * ‖d‖ := by
    conv_lhs => rw [hd]
    exact T.le_opNorm d
  have h3 : ‖d‖ ≤ 0 := by nlinarith [norm_nonneg d, norm_nonneg T]
  exact norm_le_zero_iff.mp h3

/-- **The CGO wave solves its periodic Faddeev equation** `w = e^{iζ·x} + G_ζ(η w)`
(everywhere on `ℝ³`). -/
theorem cgoWaveR_eq_add_faddeevPot (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hadm : FaddeevAdmissible ζ b c)
    (hL : 0 < L) (hRL : 2 * R < L) (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) (x : R3) :
    cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x =
      cgoPlaneWave ζ x + faddeevPot k X η ζ b hadm hL
        (cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL)) x := by
  set r := cgoRemainderG ζ b k hX η hadm hL
  have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hc
  have hfix : faddeevTorusOpG ζ b hadm hL
      (torusContrastMulCLM k hX η b hL r + torusSource k hX η b hL) = r := by
    rw [map_add, ← hsol]; abel
  unfold faddeevPot
  rw [faddeevSrc_cgoWaveR k hX hXsub η ζ b hL hRL r, hfix, cgoWaveR]
  ring

/-- **Uniqueness of the CGO wave:** any `W ∈ L²(X)` with `W = e^{iζ·x} + G_ζ(η W)` on `X` is the
CGO wave of `main`. -/
theorem eq_cgoWaveR_of_faddeev (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hadm : FaddeevAdmissible ζ b c)
    (hL : 0 < L) (hRL : 2 * R < L) (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {W : R3 → ℂ}
    (hW : MemLp W 2 ((volume : Measure R3).restrict X))
    (heq : W =ᵐ[(volume : Measure R3).restrict X]
      fun x => cgoPlaneWave ζ x + faddeevPot k X η ζ b hadm hL W x) :
    W =ᵐ[(volume : Measure R3).restrict X] cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) := by
  set r := cgoRemainderG ζ b k hX η hadm hL
  set r' := faddeevTorusOpG ζ b hadm hL (faddeevSrc k X η ζ b L W)
  have hWr' : W =ᵐ[(volume : Measure R3).restrict X] cgoWaveR ζ b L r' := by
    filter_upwards [heq] with x hx
    rw [hx]
    unfold faddeevPot cgoWaveR
    ring
  have hsrc : faddeevSrc k X η ζ b L W =
      torusContrastMulCLM k hX η b hL r' + torusSource k hX η b hL := by
    rw [faddeevSrc_congr k hX hXsub η ζ b hL hW hWr', faddeevSrc_cgoWaveR k hX hXsub η ζ b hL hRL]
  have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hc
  have hd : r' - r = cgoIterOpG ζ b k hX η hadm hL (r' - r) := by
    have h1 : r' = faddeevTorusOpG ζ b hadm hL (torusContrastMulCLM k hX η b hL r') +
        faddeevTorusOpG ζ b hadm hL (torusSource k hX η b hL) := by
      change faddeevTorusOpG ζ b hadm hL (faddeevSrc k X η ζ b L W) = _
      rw [hsrc, map_add]
    change r' - r = faddeevTorusOpG ζ b hadm hL (torusContrastMulCLM k hX η b hL (r' - r))
    rw [map_sub, map_sub]
    rw [← hsol] at h1
    conv_lhs => rw [h1]
    abel
  have h0 := eq_zero_of_eq_apply_of_norm_lt_one (norm_cgoIterOpG_lt_one ζ b k hX η hadm hL hc) hd
  have hrr : r' = r := sub_eq_zero.mp h0
  rw [hrr] at hWr'
  exact hWr'

end FaddeevPot

/-! ### Section 4: the Novikov volume equation -/

section Novikov

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c L : ℝ}

/-- **Novikov's volume equation** for the incident field `V ∈ L²(X)`:
`V = e^{iζ·x} + Q_ζ(η U₀ V)` a.e. on `X`, with `U₀` the physical forward map and
`Q_ζ = G_ζ - G₀`. -/
def NovikovEq (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (V : L2X X) : Prop :=
  ∀ᵐ x ∂((volume : Measure R3).restrict X),
    V x = cgoPlaneWave ζ x + novikovQ k X η ζ b hadm hL (physTotal k hX hR hXsub η V) x

/-- **NOVIKOV VOLUME EQUATION (3D).** Let `η ∈ L^∞(X)` with `1 - G₀ η` invertible, `ζ`
Faddeev-admissible above the threshold `c > L k² ‖η‖ / 2π`, and `L > 2R`. Then the equation
`V = e^{iζ·x} + Q_ζ(η U₀ V)` has exactly one solution `V ∈ L²(X)`, and the physical total field
`U₀ V` of that incident field is the CGO wave `w = e^{iζ·x}(1 + e^{iπ⟨b₂,x⟩/L} r)` of `main`. -/
theorem novikov_volume_equation {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hadm : FaddeevAdmissible ζ b c) (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    (∃! V : L2X X, NovikovEq k hX hR hXsub η ζ b hadm hL V) ∧
    ∀ V : L2X X, NovikovEq k hX hR hXsub η ζ b hadm hL V →
      physTotal k hX hR hXsub η V =ᵐ[(volume : Measure R3).restrict X]
        cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) := by
  set w := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) with hwdef
  have hw : MemLp w 2 ((volume : Measure R3).restrict X) := memLp_cgoWaveR hX hXsub ζ hL hRL _
  have hwPot := memLp_physPot k hX hR hXsub η hw
  -- any solution has `U₀ V = w`
  have hsol_w : ∀ V : L2X X, NovikovEq k hX hR hXsub η ζ b hadm hL V →
      physTotal k hX hR hXsub η V =ᵐ[(volume : Measure R3).restrict X] w := by
    intro V hV
    have hU := memLp_physTotal k hX hR hXsub η V
    refine eq_cgoWaveR_of_faddeev k hX hXsub η hadm hL hRL hc hU ?_
    filter_upwards [physTotal_ls hX hR hXsub η hunit V, hV] with x h1 h2
    rw [h1, h2, novikovQ]
    ring
  refine ⟨?_, hsol_w⟩
  set V0 : L2X X := (hw.sub hwPot).toLp (fun x => w x - physPot k η w x) with hV0
  have hV0ae : (V0 : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => w x - physPot k η w x := MemLp.coeFn_toLp _
  have hUV0 : physTotal k hX hR hXsub η V0 =ᵐ[(volume : Measure R3).restrict X] w := by
    refine physTotal_eq_of_ls hX hR hXsub η hunit V0 hw ?_
    filter_upwards [hV0ae] with x hx
    rw [hx]
    ring
  refine ⟨V0, ?_, fun V hV => ?_⟩
  · have hsrc := faddeevSrc_congr k hX hXsub η ζ b hL (memLp_physTotal k hX hR hXsub η V0) hUV0
    filter_upwards [hV0ae] with x hx
    rw [hx, novikovQ, physPot_congr k η hUV0 x]
    unfold faddeevPot
    rw [hsrc]
    have hcw := cgoWaveR_eq_add_faddeevPot k hX hXsub η hadm hL hRL hc x
    unfold faddeevPot at hcw
    rw [← hwdef] at hcw
    conv_lhs => rw [hcw]
    ring
  · have hUV := hsol_w V hV
    have hls := physTotal_ls hX hR hXsub η hunit V
    apply Lp.ext
    filter_upwards [hls, hUV, hV0ae] with x h1 h2 h3
    rw [h3, ← h2, physPot_congr k η hUV.symm x]
    rw [h1]
    ring

end Novikov

/-! ### Section 5: the CGO scattering transform as a physical pairing -/

section Transform

theorem cgoPlaneWave_cgoVec1Neg (ξ : R3) (k s : ℝ) (x : R3) :
    cgoPlaneWave (cgoVec1Neg ξ k s) x = Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) x) := by
  unfold cgoPlaneWave cgoVec1Neg
  rw [evalR_negVec]
  ring_nf

/-- **The CGO scattering transform is the pairing of `e^{-iζ₁·x}` with the induced CGO
source:** `t_η(ξ, k, s) = k² ∫_X e^{-iζ₁·x} η w`. -/
theorem cgoScatteringTransform_eq_integral (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L) :
    cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
        (η x * cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η (admissible_cgoVec2 ξ k hs) hL)
            x) := by
  set b := cgoFrame ξ
  set r := cgoRemainderG (cgoVec2 ξ k s) b k hX η (admissible_cgoVec2 ξ k hs) hL with hr
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  obtain ⟨g, hg⟩ : ∃ g : R3 → ℂ, g = fun x => ((k ^ 2 : ℝ) : ℂ) *
      (cgoPlaneWave (cgoVec1Neg ξ k s) x * (η x * cgoWaveR (cgoVec2 ξ k s) b L r x)) :=
    ⟨_, rfl⟩
  have hgmeas : AEStronglyMeasurable g ((volume : Measure R3).restrict X) := by
    rw [hg]
    exact aestronglyMeasurable_const.mul
      ((continuous_cgoPlaneWave _).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable η).mul
        (memLp_cgoWaveR hX hXsub (cgoVec2 ξ k s) hL hRL r).aestronglyMeasurable))
  have hpt : ∀ τ, Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
      torusContrastFun k η b L τ * (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s)
        (torusToBox b L τ)) * (1 + halfPhase b L (torusToBox b L τ) * r τ)) =
      X.indicator g (torusToBox b L τ) := by
    intro τ
    unfold torusContrastFun
    by_cases hx : torusToBox b L τ ∈ X
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hg]
      simp only [cgoWaveR, boxToTorus_torusToBox hL, cgoPlaneWave_cgoVec1Neg]
      unfold cgoPlaneWave
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      ring
  have hcgo : cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, X.indicator g (torusToBox b L τ) ∂torusMeasure3 := by
    unfold cgoScatteringTransform
    simp only [hs, ↓reduceDIte]
    simp_rw [← hpt]
    rfl
  rw [hcgo, integral_torusToBox b hL (aestronglyMeasurable_indicator_box hX hXbox hgmeas),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul, hg, integral_const_mul]

/-- **CGO DATA AS A PAIRING OF THE PHYSICAL SCATTERING OPERATOR.** For the unique solution
`V` of Novikov's volume equation at `ζ₂(ξ, k, s)`,
`t_η(ξ, k, s) = k² ∫_X e^{-iζ₁·x} η(x) (U₀ V)(x) dx`. -/
theorem cgoScatteringTransform_eq_novikov {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
      V) :
    cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
        (η x * physTotal k hX hR hXsub η V x) := by
  have hUV := (novikov_volume_equation hX hR hXsub η hunit (admissible_cgoVec2 ξ k hs) hL hRL
    hsbig).2 V hV
  rw [cgoScatteringTransform_eq_integral hX hR hXsub k η ξ hs hL hRL]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hUV] with x hx
  rw [hx]

end Transform

/-! ### Section 6: the Novikov limit formula (given `η`) -/

/-- **NOVIKOV LIMIT FORMULA FOR PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D.** Not a reconstruction from
measured data: the Novikov solutions `V_s` are defined by an equation whose coefficients contain
`η`, so clause 3 is a limit formula **given `η`** and clause 4 is a uniqueness statement. Passive
bounded `η ∈ L^∞(X)`, `k > 0`, box `L > 2R`. For every frequency `ξ`:

1. for every `s` above the threshold, Novikov's volume equation `V = e^{iζ₂·x} + Q_{ζ₂}(η U₀ V)`
   has exactly one solution `V_s ∈ L²(X)`;
2. `t_η(ξ, k, s) = k² ∫_X e^{-iζ₁·x} η (U₀ V_s)` for that solution;
3. `𝓕(1_X η)(ξ / 2π) = lim_{s → ∞} ∫_X e^{-iζ₁(s)·x} η (U₀ V_s)`, with the explicit error
   `L⁴ k² ‖η‖² / (2π s - L k² ‖η‖)`;
4. two passive contrasts with the same plane-wave far fields at `k` have the same `t_η`;
5. the data themselves are pairings of the same operator `U₀`:
   `A(ω; θ) = (k² / 4π) ∫_X e^{-ik⟨y,ω⟩} η (U₀ e^{ik⟨·,θ⟩})`. -/
theorem physical_diffraction_tomography_novikovLimit_3D {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (η : LInfR3 X) (hp : IsPassive η) (ξ : R3) :
    (∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      ∃! V : L2X X,
        NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL V) ∧
    (∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s → ∀ V : L2X X,
      NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL V →
      cgoScatteringTransform hX hR hXsub k η ξ s hRL =
        ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
          (η x * physTotal k hX hR hXsub η V x)) ∧
    (∀ V : ℝ → L2X X,
      (∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
          (V s)) →
      Tendsto (fun s : ℝ => ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
          (η x * physTotal k hX hR hXsub η (V s) x))
        atTop (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖(∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
            (η x * physTotal k hX hR hXsub η (V s) x)) -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    (∀ η' : LInfR3 X, IsPassive η' → SamePlaneWaveData k hX hR hXsub η η' → ∀ s : ℝ,
      cgoScatteringTransform hX hR hXsub k η ξ s hRL =
        cgoScatteringTransform hX hR hXsub k η' ξ s hRL) ∧
    (∀ θ ω : R3, farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (planeWaveL2 k θ hXsub) y)) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hk 2).ne'
  have hform : ∀ V : ℝ → L2X X,
      (∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
          (V s)) →
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL =
          ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
            (η x * physTotal k hX hR hXsub η (V s) x) := by
    intro V hV s hs hsb
    rw [cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ hs hL hRL hsb (V s)
      (hV s hs hsb), ← mul_assoc, inv_mul_cancel₀ hk2, one_mul]
  refine ⟨fun s hs hsb => (novikov_volume_equation hX hR hXsub η hunit
      (admissible_cgoVec2 ξ k hs) hL hRL hsb).1,
    fun s hs hsb V hV => cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ hs hL hRL hsb V
      hV, fun V hV => ⟨?_, fun s hs hsb => ?_⟩, fun η' hp' hdata s => ?_,
    fun θ ω => farField_eq_physTotal_pairing hX hR hXsub η hunit θ ω⟩
  · refine (tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk.ne' η ξ hRL).congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      eventually_gt_atTop (L * k ^ 2 * ‖η‖ / (2 * Real.pi))] with s hs hsb
    exact hform V hV s hs hsb
  · rw [← hform V hV s hs hsb]
    exact norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ hs hRL hsb
  · exact (planeWave_farField_determines_cgo_data_of_passive hk hX hR hXsub η η' hp hp'
      hdata).1 ξ s hRL

end MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
