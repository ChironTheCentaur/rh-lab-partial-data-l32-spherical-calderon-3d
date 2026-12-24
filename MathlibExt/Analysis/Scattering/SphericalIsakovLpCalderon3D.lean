/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D
public import MathlibExt.Analysis.Scattering.HalfSpaceVanishingTest3D
public import MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D

/-!
# Partial-data Calderón uniqueness with a hidden spherical boundary part, `q ∈ L^{3/2}` (AH105a)

**Main theorem** (`spherical_calderon_uniqueness_L32`). Let `Ω ⊆ ball c ρ` be measurable (open in
the application) with `sphere c ρ ⊄ closure Ω`, and `q₁, q₂ ∈ L^{3/2}(Ω)`. The part of `∂Ω` on the
sphere is hidden: solutions vanish there and nothing is measured there. If every very weak `L⁶(Ω)`
solution of `(-Δ + q₁) u = 0` with `u = 0` on `∂Ω ∩ sphere c ρ` has the same Cauchy data on
`∂Ω \ sphere c ρ` as such a solution for `q₂` (`DomDataSubset`), then `q₁ = q₂` a.e. on `Ω`.
The centre `c` may lie in `Ω`. No smallness, no boundedness of `q`, no regularity of `∂Ω`.

The Cauchy data are compared weakly (`SameCauchyData`): the functionals
`φ ↦ ∫_Ω u (-Δφ + q φ)` agree on all tests `φ` vanishing on the sphere. For smooth `u`, `Ω` Green's
formula turns this functional into `∫_{∂Ω \ sphere} (φ ∂_ν u - u ∂_ν φ)`, that is, into the pair
`(u, ∂_ν u)` on the accessible part. This is a Cauchy-data statement for very weak `L⁶` solutions,
**not** one for the `H¹` Dirichlet-to-Neumann map.

This is Isakov's spherical partial-data setting (Isakov 2007, bounded potentials) at `L^{3/2}`.

## Proof

Take `p ∈ sphere c ρ \ closure Ω` and invert at `p`: the ball becomes a half-space, the hidden
part of the sphere a piece of its face, and `Ω` stays bounded. After an affine isometry
(`exists_frame`) this is the flat setting `H (-1/ρ)` of `FlatFaceLpCalderon3D`.

* `ballSol_of_halfSol`, `halfSol_of_ballSol`: solutions correspond under the Kelvin transform. The
  first direction needs half-space solutions tested against all functions vanishing on the face
  (`HalfSpaceVanishingTest3D`), since a test vanishing on the sphere is not odd in any sense.
* `ball_calderon_uniqueness_L32`: the theorem for `Ω = ball c ρ \ ball p δ` in exterior form.
* The general domain follows by gluing the `q₂` solution in `Ω` to the `q₁` solution outside.
* `spherical_calderon_uniqueness_L32_of_cauchyData_eq`: the same with equal sets of data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Laplacian InnerProductSpace
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D
open MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D
open MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D
open MathlibExt.Analysis.Scattering.HalfSpaceVanishingTest3D
open MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D (kelvin kAmp kelvin_sub)

namespace MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D

/-! ### Definitions -/

section Defs

variable (c : R3) (ρ : ℝ)

/-- Smooth compactly supported functions on `ℝ³` vanishing on the sphere. -/
def IsSphTest (φ : R3 → ℂ) : Prop := IsTest φ ∧ ∀ x ∈ Metric.sphere c ρ, φ x = 0

/-- **Very weak solutions in `Ω` vanishing on the hidden part `∂Ω ∩ sphere c ρ`:** `u ∈ L⁶(Ω)` and
`∫_Ω u (-Δφ + q φ) = 0` for every test `φ` vanishing on the sphere whose support inside the closed
ball stays in `Ω ∪ sphere c ρ`, i.e. `φ = 0` near the accessible part of `∂Ω`. -/
def IsDomSol (Ω : Set R3) (q u : R3 → ℂ) : Prop :=
  MemLp u 6 (volume.restrict Ω) ∧
    ∀ φ, IsSphTest c ρ φ → tsupport φ ∩ Metric.closedBall c ρ ⊆ Ω ∪ Metric.sphere c ρ →
      ∫ x in Ω, u x * (-Δ φ x + q x * φ x) = 0

/-- **Equal Cauchy data on the accessible part `∂Ω \ sphere c ρ`**, in weak form: the boundary
functionals `φ ↦ ∫_Ω u (-Δφ + q φ)` agree on all tests vanishing on the sphere. -/
def SameCauchyData (Ω : Set R3) (q₁ u₁ q₂ u₂ : R3 → ℂ) : Prop :=
  ∀ φ, IsSphTest c ρ φ →
    ∫ x in Ω, u₁ x * (-Δ φ x + q₁ x * φ x) = ∫ x in Ω, u₂ x * (-Δ φ x + q₂ x * φ x)

/-- The partial Cauchy data of `q₁` are contained in those of `q₂`. -/
def DomDataSubset (Ω : Set R3) (q₁ q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsDomSol c ρ Ω q₁ u₁ →
    ∃ u₂, IsDomSol c ρ Ω q₂ u₂ ∧ SameCauchyData c ρ Ω q₁ u₁ q₂ u₂

theorem domDataSubset_self (Ω : Set R3) (q : R3 → ℂ) : DomDataSubset c ρ Ω q q :=
  fun u hu => ⟨u, hu, fun _ _ => rfl⟩

variable (p : R3)

/-- Very weak solutions in the whole ball, vanishing on the sphere away from the point `p`, with no
control at `p`: `u ∈ L⁶(ball c ρ \ ball p ε)` for every `ε > 0`, tests vanish near `p`. -/
def IsBallSol (q u : R3 → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → MemLp u 6 (volume.restrict (Metric.ball c ρ \ Metric.ball p ε))) ∧
    ∀ φ, IsSphTest c ρ φ → (∀ᶠ x in 𝓝 p, φ x = 0) →
      ∫ x in Metric.ball c ρ, u x * (-Δ φ x + q x * φ x) = 0

/-- Exterior form of the data: solutions in the ball agree near `p`. -/
def BallDataSubset (δ : ℝ) (q₁ q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsBallSol c ρ p q₁ u₁ → ∃ u₂, IsBallSol c ρ p q₂ u₂ ∧
    ∀ᵐ x ∂volume, x ∈ Metric.ball c ρ → x ∈ Metric.ball p δ → u₂ x = u₁ x

end Defs

/-! ### Cutting a test off near a point -/

section Cutoff

/-- A smooth function, `0` near `a` and `1` near every point at distance `> r` from `a`. -/
theorem exists_cutoff (a : R3) {r : ℝ} (hr : 0 < r) :
    ∃ χ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ᶠ x in 𝓝 a, χ x = 0) ∧
      ∀ x, r < dist x a → ∀ᶠ y in 𝓝 x, χ y = 1 := by
  let f : ContDiffBump a := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨fun x => 1 - ((f x : ℝ) : ℂ),
    contDiff_const.sub (Complex.ofRealCLM.contDiff.comp f.contDiff), ?_, fun x hx => ?_⟩
  · filter_upwards [f.eventuallyEq_one] with x hx
    rw [hx]; simp
  · filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    have h0 : f y = 0 := f.zero_of_le_dist (le_of_lt hy)
    rw [h0]; simp

theorem isTest_cutoff {χ φ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hφ : IsTest φ) :
    IsTest (fun x => χ x * φ x) := ⟨hχ.mul hφ.1, hφ.2.mul_left⟩

end Cutoff

/-! ### The frame: ball to half-space -/

section Frame

variable {c p : R3} {ρ : ℝ} (A : R3 ≃ₗᵢ[ℝ] R3)

/-- An isometry taking `e₀` to the inner unit normal of the ball at `p`. -/
theorem exists_frame (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ) :
    ∃ A : R3 ≃ₗᵢ[ℝ] R3, A e0 = ρ⁻¹ • (c - p) := by
  have hn : ‖ρ⁻¹ • (c - p)‖ = ‖e0‖ := by
    rw [Metric.mem_sphere, dist_eq_norm] at hp
    rw [norm_smul, norm_sub_rev, hp, norm_e0, norm_inv, Real.norm_eq_abs, abs_of_pos hρ,
      inv_mul_cancel₀ hρ.ne']
  exact ⟨(ℝ ∙ (e0 - ρ⁻¹ • (c - p)))ᗮ.reflection, Submodule.reflection_sub hn.symm⟩

variable (p)

/-- `Φ z = p + A z / ‖z‖²`, the chart from the half-space to the ball. -/
def chart (z : R3) : R3 := kelvin p 1 (rigHomeo A p z)

/-- The inverse chart. -/
def chartInv (x : R3) : R3 := (rigHomeo A p).symm (kelvin p 1 x)

/-- Pull-back of solutions and tests: `‖z‖⁻¹ f(Φ z)`. -/
def pull (f : R3 → ℂ) (z : R3) : ℂ := kel p f (rigHomeo A p z)

/-- Pull-back of potentials: `‖z‖⁻⁴ q(Φ z)`. -/
def pullPot (q : R3 → ℂ) (z : R3) : ℂ := kelPot p q (rigHomeo A p z)

/-- Push-forward of solutions and tests, inverse to `pull` off the pole. -/
def push (g : R3 → ℂ) : R3 → ℂ := kel p fun y => g ((rigHomeo A p).symm y)

theorem chart_chartInv (x : R3) : chart p A (chartInv p A x) = x := by
  rw [chart, chartInv, Homeomorph.apply_symm_apply, kelvin_one_kelvin_one]

theorem norm_rig_sub (z : R3) : ‖rigHomeo A p z - p‖ = ‖z‖ := by
  rw [rigHomeo_apply, add_sub_cancel_right, LinearIsometryEquiv.norm_map]

theorem norm_chart_sub (z : R3) : ‖chart p A z - p‖ = ‖z‖⁻¹ := by
  rw [chart, norm_kelvin_one, norm_rig_sub]

theorem norm_chartInv (x : R3) : ‖chartInv p A x‖ = ‖x - p‖⁻¹ := by
  rw [← norm_rig_sub p A, chartInv, Homeomorph.apply_symm_apply, norm_kelvin_one]

theorem rig_ne_iff {z : R3} : rigHomeo A p z ≠ p ↔ z ≠ 0 := by
  rw [← sub_ne_zero, ← norm_ne_zero_iff, norm_rig_sub, norm_ne_zero_iff]

theorem pull_push (g : R3 → ℂ) {z : R3} (hz : z ≠ 0) : pull p A (push p A g) z = g z := by
  rw [pull, push, kel, kel, kelW_kelW p 1 _ ((rig_ne_iff p A).2 hz), Homeomorph.symm_apply_apply]

variable {p A}

/-- The defining function of the ball is, up to a positive factor, minus the signed distance to the
face of `H (-1/ρ)`. -/
theorem norm_chart_sub_center (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) (z : R3) :
    ‖chart p A z - c‖ ^ 2 - ρ ^ 2 = -(2 * ρ * (‖z‖ ^ 2)⁻¹ * sdist (-1 / ρ) z) := by
  have hcp : ‖c - p‖ = ρ := by rw [norm_sub_rev, ← dist_eq_norm]; exact hp
  have hin : ⟪A z, c - p⟫_ℝ = ρ * ⟪z, e0⟫_ℝ := by
    rw [← A.inner_map_map z e0, hA, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρ.ne',
      one_mul]
  have h1 : chart p A z - p = (‖z‖ ^ 2)⁻¹ • A z := by
    rw [chart, kelvin_sub, norm_rig_sub, rigHomeo_apply, add_sub_cancel_right, one_pow, one_div]
  have h2 : chart p A z - c = (chart p A z - p) - (c - p) := by abel
  rw [h2, norm_sub_sq_real, norm_chart_sub, h1, real_inner_smul_left, hin, hcp, sdist, inv_pow]
  field_simp
  ring

theorem chart_mem_ball_iff (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) {z : R3} :
    chart p A z ∈ Metric.ball c ρ ↔ z ∈ H (-1 / ρ) := by
  have h := norm_chart_sub_center hρ hp hA z
  rw [Metric.mem_ball, dist_eq_norm, mem_H_iff_sdist, ← sq_lt_sq₀ (norm_nonneg _) hρ.le]
  by_cases hz : z = 0
  · subst hz
    have h0 : sdist (-1 / ρ) (0 : R3) < 0 := by
      rw [sdist, inner_zero_left, zero_add]
      have : 0 < 1 / ρ := by positivity
      rw [neg_div]; linarith
    simp only [norm_zero] at h
    constructor
    · intro h'; norm_num at h; linarith
    · intro h'; linarith
  · have hpos : 0 < 2 * ρ * (‖z‖ ^ 2)⁻¹ := by
      have := norm_pos_iff.2 hz; positivity
    constructor
    · intro h'
      have : 0 < 2 * ρ * (‖z‖ ^ 2)⁻¹ * sdist (-1 / ρ) z := by linarith
      exact (mul_pos_iff_of_pos_left hpos).1 this
    · intro h'
      have := mul_pos hpos h'
      linarith

theorem chart_mem_sphere (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) {z : R3} (hz : sdist (-1 / ρ) z = 0) :
    chart p A z ∈ Metric.sphere c ρ := by
  have h := norm_chart_sub_center hρ hp hA z
  rw [hz, mul_zero, neg_zero, sub_eq_zero] at h
  rw [Metric.mem_sphere, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 h

theorem sdist_chartInv (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) {x : R3} (hx : x ∈ Metric.sphere c ρ) (hxp : x ≠ p) :
    sdist (-1 / ρ) (chartInv p A x) = 0 := by
  have h := norm_chart_sub_center hρ hp hA (chartInv p A x)
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  rw [chart_chartInv, hx, sub_self, eq_comm, neg_eq_zero, norm_chartInv] at h
  have h0 : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxp)
  refine (mul_eq_zero.1 h).resolve_left ?_
  positivity

theorem half_lt_norm_of_mem_H (hρ : 0 < ρ) {z : R3} (hz : z ∈ H (-1 / ρ)) :
    1 / (2 * ρ) < ‖z‖ := by
  have h1 : -(-1 / ρ) / 2 < ⟪z, e0⟫_ℝ := hz
  have h2 := real_inner_le_norm z e0
  rw [norm_e0, mul_one] at h2
  have h3 : -(-1 / ρ) / 2 = 1 / (2 * ρ) := by field_simp
  linarith

theorem ne_zero_of_mem_H (hρ : 0 < ρ) {z : R3} (hz : z ∈ H (-1 / ρ)) : z ≠ 0 := by
  have h := half_lt_norm_of_mem_H hρ hz
  have : 0 < 1 / (2 * ρ) := by positivity
  exact norm_pos_iff.1 (this.trans h)

theorem quasiMeasurePreserving_chart : QuasiMeasurePreserving (chart p A) volume volume :=
  (quasiMeasurePreserving_kelvin p).comp (measurePreserving_rig A p).quasiMeasurePreserving

theorem quasiMeasurePreserving_chartInv : QuasiMeasurePreserving (chartInv p A) volume volume :=
  (measurePreserving_rig_symm A p).quasiMeasurePreserving.comp (quasiMeasurePreserving_kelvin p)

theorem memLp_pull {f : R3 → ℂ} (hf : MemLp f 6 volume) : MemLp (pull p A f) 6 volume :=
  (memLp_kel p hf).comp_measurePreserving (measurePreserving_rig A p)

theorem memLp_push {g : R3 → ℂ} (hg : MemLp g 6 volume) : MemLp (push p A g) 6 volume :=
  memLp_kel p (hg.comp_measurePreserving (measurePreserving_rig_symm A p))

theorem memLp_pullPot {q : R3 → ℂ} (hq : MemLp q (3 / 2) volume) :
    MemLp (pullPot p A q) (3 / 2) volume :=
  (memLp_kelPot p hq).comp_measurePreserving (measurePreserving_rig A p)

/-- **The very weak pairing is preserved by the chart.** -/
theorem setIntegral_pull (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) (u q : R3 → ℂ) {φ : R3 → ℂ} (hφ : IsTest φ)
    (h0 : ∀ᶠ x in 𝓝 p, φ x = 0) :
    ∫ x in Metric.ball c ρ, u x * (-Δ φ x + q x * φ x) =
      ∫ z in H (-1 / ρ), pull p A u z * (-Δ (pull p A φ) z + pullPot p A q z * pull p A φ z) := by
  have hset : rigHomeo A p ⁻¹' (kelvin p 1 ⁻¹' Metric.ball c ρ) = H (-1 / ρ) :=
    Set.ext fun z => chart_mem_ball_iff hρ hp hA
  rw [setIntegral_kel p measurableSet_ball u q (hφ.1.of_le (WithTop.coe_le_coe.2 le_top)),
    setIntegral_rig A p (measurable_kelvin p measurableSet_ball) (kel p u) (kelPot p q)
      ((isTest_kel p hφ h0).1.of_le (WithTop.coe_le_coe.2 le_top)), hset]
  rfl

end Frame

/-! ### Solutions correspond -/

section Correspondence

variable {c p : R3} {ρ : ℝ} {A : R3 ≃ₗᵢ[ℝ] R3}

/-- Pull-back of a ball solution is a half-space solution. -/
theorem halfSol_of_ballSol (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) {q u : R3 → ℂ} (hu : IsBallSol c ρ p q u) :
    IsHalfSol (-1 / ρ) (pullPot p A q) (pull p A u) := by
  constructor
  · intro r
    set ε := (|r| + 1)⁻¹
    have hε : 0 < ε := by positivity
    set S := Metric.ball c ρ \ Metric.ball p ε
    have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
    have h1 : MemLp (pull p A (S.indicator u)) 6 volume :=
      memLp_pull ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hu.1 ε hε))
    refine (memLp_congr_ae ?_).1 (h1.restrict (H (-1 / ρ) ∩ Metric.closedBall (0 : R3) r))
    filter_upwards [ae_restrict_mem
      ((measurableSet_H _).inter Metric.isClosed_closedBall.measurableSet)] with z hz
    have hmem : chart p A z ∈ S := by
      refine ⟨(chart_mem_ball_iff hρ hp hA).2 hz.1, fun h => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, norm_chart_sub] at h
      have hz0 := norm_pos_iff.2 (ne_zero_of_mem_H hρ hz.1)
      have h2 := (inv_lt_inv₀ hz0 (by positivity)).1 h
      have h3 := mem_closedBall_zero_iff.1 hz.2
      linarith [le_abs_self r]
    change _ * S.indicator u (chart p A z) = _ * u (chart p A z)
    rw [indicator_of_mem hmem]
  · intro φ hφ
    have hplane : ∀ z, sdist (-1 / ρ) z = 0 → φ z = 0 := fun z hz => by
      have h := hφ.2 z
      rw [refl_eq_sub, hz, mul_zero, zero_smul, sub_zero] at h
      linear_combination h / 2
    obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_cutoff (0 : R3) (r := 1 / (2 * ρ)) (by positivity)
    set φ' : R3 → ℂ := fun x => χ x * φ x with hφ'
    have hT' : IsTest φ' := isTest_cutoff hχ hφ.1
    have h0' : ∀ᶠ z in 𝓝 (0 : R3), φ' z = 0 := by
      filter_upwards [hχ0] with z hz; rw [hφ']; simp only [hz, zero_mul]
    -- the sphere-side test
    have hTs : IsTest (fun y => φ' ((rigHomeo A p).symm y)) := isTest_rig_symm A p hT'
    have hnear : ∀ᶠ y in 𝓝 p, φ' ((rigHomeo A p).symm y) = 0 := by
      have hs : (rigHomeo A p).symm p = 0 := by rw [rigHomeo_symm_apply, sub_self, map_zero]
      have := (rigHomeo A p).symm.continuous.continuousAt (x := p)
      rw [ContinuousAt, hs] at this
      exact this.eventually h0'
    have hΨ : IsTest (push p A φ') := isTest_kel p hTs hnear
    have hΨ0 : ∀ᶠ x in 𝓝 p, push p A φ' x = 0 := kel_zero_near p hTs
    have hΨs : ∀ x ∈ Metric.sphere c ρ, push p A φ' x = 0 := fun x hx => by
      change ((kAmp p x ^ 1 : ℝ) : ℂ) * φ' (chartInv p A x) = 0
      by_cases hxp : x = p
      · subst hxp; simp [kAmp]
      · rw [hφ']; simp only [hplane _ (sdist_chartInv hρ hp hA hx hxp), mul_zero]
    have hback : pull p A (push p A φ') = φ' := funext fun z => by
      by_cases hz : z = 0
      · subst hz
        rw [h0'.self_of_nhds]
        change ((kAmp p (rigHomeo A p 0) ^ 1 : ℝ) : ℂ) * _ = 0
        rw [kAmp, norm_rig_sub]; simp
      · exact pull_push p A φ' hz
    have key := hu.2 _ ⟨hΨ, hΨs⟩ hΨ0
    rw [setIntegral_pull hρ hp hA u q hΨ hΨ0, hback] at key
    rw [← key]
    refine setIntegral_congr_fun (measurableSet_H _) fun z hz => ?_
    have hloc : φ' =ᶠ[𝓝 z] φ := by
      filter_upwards [hχ1 z (by rw [dist_zero_right]; exact half_lt_norm_of_mem_H hρ hz)] with y hy
      rw [hφ']; simp only [hy, one_mul]
    simp only [(InnerProductSpace.laplacian_congr_nhds hloc).self_of_nhds, hloc.self_of_nhds]

/-- Push-forward of a half-space solution is a ball solution. -/
theorem ballSol_of_halfSol (hρ : 0 < ρ) (hp : p ∈ Metric.sphere c ρ)
    (hA : A e0 = ρ⁻¹ • (c - p)) {q v : R3 → ℂ} (hq : MemLp q (3 / 2) volume)
    (hv : IsHalfSol (-1 / ρ) (pullPot p A q) v) : IsBallSol c ρ p q (push p A v) := by
  constructor
  · intro ε hε
    set S := H (-1 / ρ) ∩ Metric.closedBall (0 : R3) ε⁻¹
    have hS : MeasurableSet S :=
      (measurableSet_H _).inter Metric.isClosed_closedBall.measurableSet
    have h1 : MemLp (push p A (S.indicator v)) 6 volume :=
      memLp_push ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hv.1 ε⁻¹))
    refine (memLp_congr_ae ?_).1 (h1.restrict (Metric.ball c ρ \ Metric.ball p ε))
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx
    have hmem : chartInv p A x ∈ S := by
      refine ⟨(chart_mem_ball_iff hρ hp hA).1 (by rw [chart_chartInv]; exact hx.1), ?_⟩
      rw [mem_closedBall_zero_iff, norm_chartInv]
      have h2 := hx.2
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at h2
      exact inv_anti₀ hε h2
    change _ * S.indicator v (chartInv p A x) = _ * v (chartInv p A x)
    rw [indicator_of_mem hmem]
  · intro φ hφ h0
    rw [setIntegral_pull hρ hp hA _ q hφ.1 h0]
    have hT : IsTest (pull p A φ) := isTest_rig A p (isTest_kel p hφ.1 h0)
    have hz := IsHalfSol.integral_eq_zero (-1 / ρ) (memLp_pullPot hq) hv hT fun z hz => by
      change _ * φ (chart p A z) = 0
      rw [hφ.2 _ (chart_mem_sphere hρ hp hA hz), mul_zero]
    rw [← hz]
    refine setIntegral_congr_fun (measurableSet_H _) fun z hz => ?_
    simp only [pull_push p A v (ne_zero_of_mem_H hρ hz)]

end Correspondence

/-! ### Uniqueness in the ball, exterior form -/

section Ball

variable {c p : R3} {ρ : ℝ}

theorem IsHalfSol.congr_pot {L : ℝ} {q q' u : R3 → ℂ} (h : IsHalfSol L q u)
    (hq : q =ᵐ[volume] q') : IsHalfSol L q' u := by
  refine ⟨h.1, fun φ hφ => ?_⟩
  rw [← h.2 φ hφ]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hq] with x hx
  rw [hx]

/-- **Uniqueness for potentials in `ball c ρ \ ball p δ`, `p` on the sphere, exterior form.** Only
the agreement of solutions near `p` is used. -/
theorem ball_calderon_uniqueness_L32 {δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hp : p ∈ Metric.sphere c ρ) {q₁ q₂ : R3 → ℂ}
    (hq₁ : MemLp q₁ (3 / 2) volume) (hq₂ : MemLp q₂ (3 / 2) volume)
    (hs₁ : ∀ᵐ x ∂volume, x ∉ Metric.ball c ρ \ Metric.ball p δ → q₁ x = 0)
    (hs₂ : ∀ᵐ x ∂volume, x ∉ Metric.ball c ρ \ Metric.ball p δ → q₂ x = 0)
    (h : BallDataSubset c ρ p δ q₁ q₂) : q₁ =ᵐ[volume] q₂ := by
  obtain ⟨A, hA⟩ := exists_frame hρ hp
  have hQ₁ := memLp_pullPot (p := p) (A := A) hq₁
  have hQ₂ := memLp_pullPot (p := p) (A := A) hq₂
  have hvan : ∀ {q : R3 → ℂ} (hq : MemLp (pullPot p A q) (3 / 2) volume),
      (∀ᵐ x ∂volume, x ∉ Metric.ball c ρ \ Metric.ball p δ → q x = 0) →
      ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : R3) δ⁻¹ ∩ H (-1 / ρ) →
        (hq.toLp _ : R3 → ℂ) z = 0 := fun {q} hq hs => by
    filter_upwards [quasiMeasurePreserving_chart (p := p) (A := A) |>.ae hs, hq.coeFn_toLp]
      with z hz he hzn
    rw [he]
    change _ * q (chart p A z) = 0
    rw [hz fun hm => hzn ⟨?_, (chart_mem_ball_iff hρ hp hA).1 hm.1⟩, mul_zero]
    have h2 := hm.2
    rw [Metric.mem_ball, dist_eq_norm, norm_chart_sub, not_lt] at h2
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_H hρ ((chart_mem_ball_iff hρ hp hA).1 hm.1))
    rw [mem_closedBall_zero_iff]
    exact (le_inv_comm₀ hδ hz0).1 h2
  have hdata : HalfDataSubset (-1 / ρ) δ⁻¹ (hQ₁.toLp _ : R3 → ℂ) (hQ₂.toLp _ : R3 → ℂ) := by
    intro v₁ hv₁
    have hu₁ := ballSol_of_halfSol hρ hp hA hq₁ (IsHalfSol.congr_pot hv₁ hQ₁.coeFn_toLp)
    obtain ⟨u₂, hu₂, hag⟩ := h _ hu₁
    refine ⟨pull p A u₂,
      IsHalfSol.congr_pot (halfSol_of_ballSol hρ hp hA hu₂) hQ₂.coeFn_toLp.symm, ?_⟩
    filter_upwards [quasiMeasurePreserving_chart (p := p) (A := A) |>.ae hag] with z hz hzH hzR
    have hz0 := ne_zero_of_mem_H hρ hzH
    have hzp := norm_pos_iff.2 hz0
    have hnear : chart p A z ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_chart_sub]
      rw [mem_closedBall_zero_iff, not_le] at hzR
      exact inv_lt_of_inv_lt₀ hδ hzR
    rw [← pull_push p A v₁ hz0]
    change _ * u₂ (chart p A z) = _ * push p A v₁ (chart p A z)
    rw [hz ((chart_mem_ball_iff hρ hp hA).2 hzH) hnear]
  have heq := flatFace_calderon_uniqueness_L32 _ _ (hvan hQ₁ hs₁) (hvan hQ₂ hs₂) hdata
  have hae : pullPot p A q₁ =ᵐ[volume] pullPot p A q₂ :=
    hQ₁.coeFn_toLp.symm.trans (heq ▸ hQ₂.coeFn_toLp)
  filter_upwards [quasiMeasurePreserving_chartInv (p := p) (A := A) |>.ae hae, ae_ne p]
    with x hx hxp
  change _ * q₁ (chart p A (chartInv p A x)) = _ * q₂ (chart p A (chartInv p A x)) at hx
  rw [chart_chartInv] at hx
  refine mul_left_cancel₀ ?_ hx
  have h0 : rigHomeo A p (chartInv p A x) ≠ p := by
    rw [rig_ne_iff, ← norm_ne_zero_iff, norm_chartInv]
    exact inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hxp))
  exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (kAmp_pos p h0).ne')

end Ball

/-! ### General domains in the ball -/

section Domain

variable {c p : R3} {ρ : ℝ}

theorem laplacian_eq_zero_of_eventually {φ : R3 → ℂ} {x : R3} (h : ∀ᶠ y in 𝓝 x, φ y = 0) :
    Δ φ x = 0 := by
  have h' : φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := h
  rw [(InnerProductSpace.laplacian_congr_nhds h').self_of_nhds,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) two_ne_zero (0 : ℂ)]

/-- The pairing in the ball is integrable for tests vanishing near `p`. -/
theorem integrableOn_ball {u q φ : R3 → ℂ} (hq : MemLp q (3 / 2) volume)
    (hu : ∀ ε : ℝ, 0 < ε → MemLp u 6 (volume.restrict (Metric.ball c ρ \ Metric.ball p ε)))
    (hφ : IsTest φ) (h0 : ∀ᶠ x in 𝓝 p, φ x = 0) :
    IntegrableOn (fun x => u x * (-Δ φ x + q x * φ x)) (Metric.ball c ρ) volume := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h0
  set S := Metric.ball c ρ \ Metric.ball p ε
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hI : LocL6 (S.indicator u) :=
    locL6_of_memLp ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hu ε hε))
  refine (IsTest.integrable_sol hq hI hφ).integrableOn.congr_fun (fun x hx => ?_)
    measurableSet_ball
  by_cases hxp : x ∈ Metric.ball p ε
  · have h1 : ∀ᶠ y in 𝓝 x, φ y = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxp] with y hy using hb y hy
    simp only [laplacian_eq_zero_of_eventually h1, hb x hxp]
    simp
  · simp only [indicator_of_mem (show x ∈ S from ⟨hx, hxp⟩)]

variable {Ω : Set R3}

/-- Domain data give exterior data in the ball: restrict, then glue. -/
theorem ballDataSubset_of_domDataSubset {δ : ℝ} (hδ : 0 < δ) (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ Metric.ball c ρ) (hdisj : ∀ x ∈ Ω, δ ≤ dist x p) {q₁ q₂ : R3 → ℂ}
    (hq₁ : MemLp q₁ (3 / 2) (volume.restrict Ω)) (hq₂ : MemLp q₂ (3 / 2) (volume.restrict Ω))
    (h : DomDataSubset c ρ Ω q₁ q₂) :
    BallDataSubset c ρ p δ (Ω.indicator q₁) (Ω.indicator q₂) := by
  classical
  intro U₁ hU₁
  have hQ₁ := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hq₁
  have hQ₂ := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hq₂
  have hΩδ : Ω ⊆ Metric.ball c ρ \ Metric.ball p δ := fun x hx =>
    ⟨hΩB hx, fun hb => absurd (Metric.mem_ball.1 hb) (not_lt.2 (hdisj x hx))⟩
  -- restriction to `Ω`
  have hdom : IsDomSol c ρ Ω q₁ U₁ := by
    refine ⟨(hU₁.1 δ hδ).mono_measure (Measure.restrict_mono hΩδ le_rfl), fun φ hφ hsupp => ?_⟩
    obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_cutoff p (r := δ / 2) (by positivity)
    have key := hU₁.2 (fun x => χ x * φ x)
      ⟨isTest_cutoff hχ hφ.1, fun x hx => by simp only [hφ.2 x hx, mul_zero]⟩
      (by filter_upwards [hχ0] with x hx; rw [hx, zero_mul])
    rw [← key, ← integral_indicator hΩ, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxΩ : x ∈ Ω
    · have hloc : (fun x => χ x * φ x) =ᶠ[𝓝 x] φ := by
        filter_upwards [hχ1 x (by linarith [hdisj x hxΩ])] with y hy
        rw [hy, one_mul]
      simp only [indicator_of_mem hxΩ, indicator_of_mem (hΩB hxΩ),
        (InnerProductSpace.laplacian_congr_nhds hloc).self_of_nhds]
      rw [show χ x * φ x = φ x from hloc.self_of_nhds]
    · by_cases hxB : x ∈ Metric.ball c ρ
      · have hns : x ∉ tsupport φ := fun ht => by
          rcases hsupp ⟨ht, Metric.ball_subset_closedBall hxB⟩ with h1 | h1
          · exact hxΩ h1
          · exact absurd (Metric.mem_sphere.1 h1) (Metric.mem_ball.1 hxB).ne
        have h1 : ∀ᶠ y in 𝓝 x, χ y * φ y = 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hns] with y hy
          rw [hy, Pi.zero_apply, mul_zero]
        simp only [indicator_of_notMem hxΩ, indicator_of_mem hxB,
          laplacian_eq_zero_of_eventually h1]
        simp
      · simp only [indicator_of_notMem hxΩ, indicator_of_notMem hxB]
  obtain ⟨u₂, hu₂, hC⟩ := h U₁ hdom
  -- gluing
  have hL : ∀ ε : ℝ, 0 < ε →
      MemLp (Ω.piecewise u₂ U₁) 6 (volume.restrict (Metric.ball c ρ \ Metric.ball p ε)) := by
    intro ε hε
    refine MemLp.piecewise hΩ.nullMeasurableSet ?_ ((hU₁.1 ε hε).restrict _)
    exact hu₂.1.mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self Ω)
  refine ⟨Ω.piecewise u₂ U₁, ⟨hL, fun φ hφ h0 => ?_⟩, Eventually.of_forall fun x _ hxp => ?_⟩
  · have i1 := integrableOn_ball hQ₁ hU₁.1 hφ.1 h0
    have i2 := integrableOn_ball hQ₂ hL hφ.1 h0
    have e1 := hU₁.2 φ hφ h0
    have hd := integral_sub i2 i1
    rw [e1, sub_zero] at hd
    rw [← hd]
    have j1 := i1.mono_set hΩB
    have j2 := i2.mono_set hΩB
    have hzero : ∫ x in Ω, (Ω.piecewise u₂ U₁ x * (-Δ φ x + Ω.indicator q₂ x * φ x) -
        U₁ x * (-Δ φ x + Ω.indicator q₁ x * φ x)) = 0 := by
      rw [integral_sub j2 j1, sub_eq_zero]
      have c1 : ∫ x in Ω, Ω.piecewise u₂ U₁ x * (-Δ φ x + Ω.indicator q₂ x * φ x) =
          ∫ x in Ω, u₂ x * (-Δ φ x + q₂ x * φ x) :=
        setIntegral_congr_fun hΩ fun x hx => by
          simp only [piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx]
      have c2 : ∫ x in Ω, U₁ x * (-Δ φ x + Ω.indicator q₁ x * φ x) =
          ∫ x in Ω, U₁ x * (-Δ φ x + q₁ x * φ x) :=
        setIntegral_congr_fun hΩ fun x hx => by simp only [indicator_of_mem hx]
      rw [c1, c2]; exact (hC φ hφ).symm
    rw [← hzero]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hΩB
      fun x hx => ?_
    rw [piecewise_eq_of_notMem _ _ _ hx.2, indicator_of_notMem hx.2, indicator_of_notMem hx.2,
      sub_self]
  · exact piecewise_eq_of_notMem _ _ _ fun hxΩ => (hΩδ hxΩ).2 hxp

/-- **Partial-data Calderón uniqueness for `L^{3/2}` potentials with a hidden spherical boundary
part.** `Ω ⊆ ball c ρ`, the sphere is not contained in `closure Ω`, `q₁, q₂ ∈ L^{3/2}(Ω)`. If the
Cauchy data on `∂Ω \ sphere c ρ` of the very weak solutions for `q₁` vanishing on
`∂Ω ∩ sphere c ρ` are contained in those for `q₂`, then `q₁ = q₂` a.e. on `Ω`. The centre `c` may
lie in `Ω`. -/
theorem spherical_calderon_uniqueness_L32 (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ Metric.ball c ρ)
    (hS : ¬ Metric.sphere c ρ ⊆ closure Ω) {q₁ q₂ : R3 → ℂ}
    (hq₁ : MemLp q₁ (3 / 2) (volume.restrict Ω)) (hq₂ : MemLp q₂ (3 / 2) (volume.restrict Ω))
    (h : DomDataSubset c ρ Ω q₁ q₂) : q₁ =ᵐ[volume.restrict Ω] q₂ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [Metric.ball_eq_empty.2 hρ, subset_empty_iff] at hΩB
    subst hΩB
    rw [Measure.restrict_empty]; exact ae_zero.symm ▸ Filter.eventually_bot
  obtain ⟨p, hp, hpΩ⟩ := not_subset.1 hS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hpΩ)
  have hdisj : ∀ x ∈ Ω, δ ≤ dist x p := fun x hx => not_lt.1 fun hlt =>
    hball (Metric.mem_ball.2 hlt) (subset_closure hx)
  have hvan : ∀ q : R3 → ℂ, ∀ᵐ x ∂volume,
      x ∉ Metric.ball c ρ \ Metric.ball p δ → Ω.indicator q x = 0 := fun q =>
    Eventually.of_forall fun x hx => indicator_of_notMem (fun hxΩ => hx
      ⟨hΩB hxΩ, fun hb => absurd (Metric.mem_ball.1 hb) (not_lt.2 (hdisj x hxΩ))⟩) _
  have hae := ball_calderon_uniqueness_L32 hρ hδ hp
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hq₁)
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hq₂) (hvan q₁) (hvan q₂)
    (ballDataSubset_of_domDataSubset hδ hΩ hΩB hdisj hq₁ hq₂ h)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ] with x hx hxΩ
  rwa [indicator_of_mem hxΩ, indicator_of_mem hxΩ] at hx

variable (c ρ Ω) in
/-- The **partial Cauchy data** of `q`: the boundary functionals `φ ↦ ∫_Ω u (-Δφ + q φ)`, on tests
vanishing on the sphere, of all very weak solutions `u` vanishing on `∂Ω ∩ sphere c ρ`. -/
def domCauchyData (q : R3 → ℂ) : Set ({φ : R3 → ℂ // IsSphTest c ρ φ} → ℂ) :=
  {F | ∃ u, IsDomSol c ρ Ω q u ∧
    ∀ φ, F φ = ∫ x in Ω, u x * (-Δ (φ : R3 → ℂ) x + q x * (φ : R3 → ℂ) x)}

theorem domDataSubset_of_subset {q₁ q₂ : R3 → ℂ}
    (h : domCauchyData c ρ Ω q₁ ⊆ domCauchyData c ρ Ω q₂) : DomDataSubset c ρ Ω q₁ q₂ := by
  intro u₁ hu₁
  obtain ⟨u₂, hu₂, he⟩ := h ⟨u₁, hu₁, fun _ => rfl⟩
  exact ⟨u₂, hu₂, fun φ hφ => he ⟨φ, hφ⟩⟩

/-- **Equal partial Cauchy data determine the potential** (sets-of-data form). -/
theorem spherical_calderon_uniqueness_L32_of_cauchyData_eq (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ Metric.ball c ρ) (hS : ¬ Metric.sphere c ρ ⊆ closure Ω) {q₁ q₂ : R3 → ℂ}
    (hq₁ : MemLp q₁ (3 / 2) (volume.restrict Ω)) (hq₂ : MemLp q₂ (3 / 2) (volume.restrict Ω))
    (h : domCauchyData c ρ Ω q₁ = domCauchyData c ρ Ω q₂) : q₁ =ᵐ[volume.restrict Ω] q₂ :=
  spherical_calderon_uniqueness_L32 hΩ hΩB hS hq₁ hq₂ (domDataSubset_of_subset h.subset)

end Domain

end MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D

end
