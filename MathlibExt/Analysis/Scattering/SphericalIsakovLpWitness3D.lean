/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D
public import MathlibExt.Analysis.Scattering.FlatFaceLpWitness3D

/-!
# An unbounded potential for the spherical partial-data theorem (AH105a, witness)

`Ω = capDomain`, the unit ball cut by the plane `⟪x, e₀⟫ = 1/2`: the spherical part
`{‖x‖ = 1, ⟪x, e₀⟫ < 1/2}` of its boundary is hidden (`hidden_subset_closure`), the flat disc is
accessible, and the centre `0` of the sphere lies in `Ω`. The potential is `qSing`, `‖x‖^{-1/2}` on
`ball 0 (1/2)`, singular exactly at that centre.

`spherical_witness_hyps`: `Ω`, `qSing` satisfy every hypothesis of
`spherical_calderon_uniqueness_L32`, and `qSing ∉ L^∞(Ω)`. `spherical_witness_separates`: the
partial Cauchy data of `qSing` are not contained in those of `0`, so the theorem is not vacuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace

namespace MathlibExt.Analysis.Scattering.SphericalIsakovLpWitness3D

open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D
open MathlibExt.Analysis.Scattering.FlatFaceLpWitness3D
open MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D

/-- The unit ball cut by the plane `⟪x, e₀⟫ = 1/2`. -/
def capDomain : Set R3 := ball 0 1 ∩ {x | ⟪x, e0⟫_ℝ < 1 / 2}

theorem isOpen_cut : IsOpen {x : R3 | ⟪x, e0⟫_ℝ < 1 / 2} :=
  isOpen_lt (continuous_id.inner continuous_const) continuous_const

theorem isOpen_capDomain : IsOpen capDomain := isOpen_ball.inter isOpen_cut

theorem ball_half_subset : ball (0 : R3) (1 / 2) ⊆ capDomain := fun x hx => by
  have h := mem_ball_zero_iff.1 hx
  refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
  have h1 := real_inner_le_norm x e0
  rw [norm_e0, mul_one] at h1
  exact h1.trans_lt h

/-- The centre of the sphere lies in the domain. -/
theorem zero_mem_capDomain : (0 : R3) ∈ capDomain :=
  ball_half_subset (mem_ball_self (by norm_num))

/-- A whole open piece of the sphere is hidden boundary. -/
theorem hidden_subset_closure :
    sphere (0 : R3) 1 ∩ {x | ⟪x, e0⟫_ℝ < 1 / 2} ⊆ closure capDomain := fun x hx => by
  have h1 : x ∈ closure (ball (0 : R3) 1) := by
    rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hx.1
  have := isOpen_cut.inter_closure ⟨hx.2, h1⟩
  rwa [inter_comm] at this

/-- The sphere is not contained in the closure of the domain: `e₀` is not. -/
theorem not_sphere_subset : ¬ sphere (0 : R3) 1 ⊆ closure capDomain := fun h => by
  have h1 : e0 ∈ closure capDomain := h (mem_sphere_zero_iff_norm.2 norm_e0)
  have h2 : closure capDomain ⊆ {x : R3 | ⟪x, e0⟫_ℝ ≤ 1 / 2} :=
    closure_minimal (fun x hx => (show ⟪x, e0⟫_ℝ < 1 / 2 from hx.2).le)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have h3 : ⟪e0, e0⟫_ℝ ≤ 1 / 2 := h2 h1
  rw [inner_e0_e0] at h3
  norm_num at h3

theorem qSing_indicator : capDomain.indicator qSing = qSing :=
  indicator_eq_self.2 fun x hx => ball_half_subset (by
    by_contra h; exact hx (qSing_of_notMem h))

/-- `qSing` is not essentially bounded on the domain. -/
theorem not_memLp_top_restrict : ¬ MemLp qSing ∞ (volume.restrict capDomain) := fun h => by
  have := (memLp_indicator_iff_restrict isOpen_capDomain.measurableSet.nullMeasurableSet).2 h
  rw [qSing_indicator] at this
  exact not_memLp_top_qSing this

/-- **Every hypothesis is met by an unbounded potential**, with the centre of the sphere in `Ω`. -/
theorem spherical_witness_hyps :
    MeasurableSet capDomain ∧ capDomain ⊆ ball 0 1 ∧ ¬ sphere (0 : R3) 1 ⊆ closure capDomain ∧
      (0 : R3) ∈ capDomain ∧ MemLp qSing (3 / 2) (volume.restrict capDomain) ∧
      ¬ MemLp qSing ∞ (volume.restrict capDomain) ∧ DomDataSubset 0 1 capDomain qSing qSing :=
  ⟨isOpen_capDomain.measurableSet, inter_subset_left, not_sphere_subset, zero_mem_capDomain,
    memLp_qSing.restrict _, not_memLp_top_restrict, domDataSubset_self 0 1 _ _⟩

/-- **The partial data separate the unbounded witness from `0`.** -/
theorem spherical_witness_separates : ¬ DomDataSubset 0 1 capDomain qSing 0 := fun h => by
  have hae := spherical_calderon_uniqueness_L32 isOpen_capDomain.measurableSet inter_subset_left
    not_sphere_subset (memLp_qSing.restrict _) MemLp.zero h
  have h0 := indicator_ae_eq_zero_of_restrict_ae_eq_zero isOpen_capDomain.measurableSet hae
  rw [qSing_indicator] at h0
  refine qSingL_ne_zero (Lp.ext ?_)
  filter_upwards [memLp_qSing.coeFn_toLp, h0, Lp.coeFn_zero ℂ (3 / 2 : ℝ≥0∞) (volume : Measure R3)]
    with x h1 h2 h3
  rw [qSingL, h1, h2, h3]

end MathlibExt.Analysis.Scattering.SphericalIsakovLpWitness3D

end
